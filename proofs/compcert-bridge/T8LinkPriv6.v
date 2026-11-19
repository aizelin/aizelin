(** * T8 (point (c) d'EcallLink) : un segment d'instructions entières sur la machine privilégiée [XS] est déterministe

    Récurrence sur la liste [l] d'instructions de [T8Link.steps] à partir de [T8LinkPriv4.det_run1_priv].
    - [runN n] : [n] cycles [run1] à la suite (monade à métriques) ; [XS] est [sat_step run1] (KHwInv.v).
    - [CodeAtP cs md mp i] : le mot au [pc] de [mp] est l'encodage d'une instruction entière décodée en [i], son adresse est
      exécutable et la PMP laisse passer la lecture de fetch.
    - [segP Dom cs md l s mp P] : obligations de chaque pas, par continuation (la machine intermédiaire est l'UNIQUE résultat
      du [run1] précédent) : [CodeAtP], [LeakOKP] (T8LinkPrivG*.v) et [stepGP] (idem), dont la postcondition est la suite.
    - [Inv : MPrivMachine -> Prop] : invariant ABSTRAIT de la récurrence, conservé par chaque pas ([Hcons], hypothèse) ;
      la conservation du code (xaddrs, octets du code, stores disjoints du code) est à fournir par t8-kernel-link
      (T8StoreOther.store_bytes_other, CodeX/CB).

    DÉMONTRÉ : [xs_runN_unique] : sous [Rpm Dom cs md (start s) mp], [Inv mp] et [segP], [runN (length l)] est déterministe
    sur la machine privilégiée ([det_run] pour [interp_action_priv]), son unique résultat [mp'] vérifie [Inv] et est en
    relation [Rpm] avec un état réduit [s'] qui vérifie [P s' mp'] ; [xs_runN_interpret] : pour toute postcondition,
    l'interprétation de [runN] équivaut à [post mp']. *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Map.Memory.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Spec.LeakageOfInstr riscv.Platform.MetricLogging riscv.Platform.Run.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import processor.PrivPlatform processor.PmpSpec riscv.Spec.CSRField.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Link t8.T8Real t8.T8LinkDet t8.T8LinkDetM t8.T8LinkDetR
  t8.T8LinkPriv t8.T8LinkPriv2 t8.T8LinkPriv3 t8.T8LinkPriv4 t8.T8LinkPrivG.
Import ListNotations.
Local Open Scope Z_scope.

Local Arguments det_run : simpl never.

Section DetP6.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  Fixpoint runN (n: nat) : Mt unit :=
    match n with
    | O => free.ret tt
    | S k => free.bind (riscv.Platform.Run.run1 RV32IM : Mt unit) (fun _ => runN k)
    end.

  Definition CodeAtP (cs: PrivRegs) (md: PrivMode) (mp: MPrivMachine) (i: InstructionI) : Prop :=
    exists w: W, decode RV32IM (Zmod.unsigned w) = IInstruction i /\
      coqutil.Map.Memory.load_Z (getMem (getMachine (mpbase mp))) (getPc (getMachine (mpbase mp))) 4 = Some (Zmod.unsigned w) /\
      isXAddr4 (getPc (getMachine (mpbase mp))) (getXAddrs (getMachine (mpbase mp))) /\
      pmp_gate Fetch cs md (ld_access Fetch) (regToZ_unsigned (getPc (getMachine (mpbase mp)))) 4 = true.

  Fixpoint segP (Dom: W -> Prop) cs md (l: list Instruction) (s: st) (mp: MPrivMachine)
    (P: st -> MPrivMachine -> Prop) {struct l} : Prop :=
    match l with
    | [] => P s mp
    | IInstruction i :: r =>
        CodeAtP cs md mp i /\ LeakOKP Dom cs md i (start s) /\
        stepGP Dom cs md i s
          (fun s1 => forall mp1, det_run interp_action_priv (riscv.Platform.Run.run1 RV32IM : Mt unit) mp tt mp1 ->
                       Rpm Dom cs md (start s1) mp1 -> segP Dom cs md r s1 mp1 P)
    | _ :: _ => False
    end.

  Theorem xs_runN_unique Dom cs md (Inv: MPrivMachine -> Prop)
    (Hcons: forall i mp mp1, Inv mp -> CodeAtP cs md mp i ->
       det_run interp_action_priv (riscv.Platform.Run.run1 RV32IM : Mt unit) mp tt mp1 -> Inv mp1) l :
    forall s mp P, Rpm Dom cs md (start s) mp -> Inv mp -> segP Dom cs md l s mp P ->
    exists mp', det_run interp_action_priv (runN (length l)) mp tt mp' /\ Inv mp' /\
      exists s', Rpm Dom cs md (start s') mp' /\ P s' mp'.
  Proof.
    induction l as [|ins r IH]; intros s mp P R HI H.
    - exists mp. split; [|split; [exact HI | exists s; split; [exact R | exact H]]].
      cbn [length runN]. unfold det_run. cbn. split; reflexivity.
    - destruct ins; try (cbn [segP] in H; contradiction).
      match goal with x : InstructionI |- _ => rename x into i end.
      cbn [segP] in H. destruct H as (HC & Hleak & Hstep).
      destruct HC as (w & Hdec & HL & HX & Hg).
      destruct (det_run1_priv Dom cs md i w s mp _ R Hdec HL HX Hg Hleak Hstep) as (mp1 & Hd & s1 & R1 & Hnext).
      assert (HCP : CodeAtP cs md mp i) by (exact (ex_intro _ w (conj Hdec (conj HL (conj HX Hg))))).
      destruct (IH s1 mp1 P R1 (Hcons i mp mp1 HI HCP Hd) (Hnext mp1 Hd R1)) as (mp' & Hd' & HI' & s' & R' & HP).
      exists mp'. split; [|split; [exact HI' | exists s'; split; assumption]].
      cbn [length runN]. apply det_run_bind. exists tt, mp1. split; assumption.
  Qed.

  Corollary xs_runN_interpret Dom cs md (Inv: MPrivMachine -> Prop)
    (Hcons: forall i mp mp1, Inv mp -> CodeAtP cs md mp i ->
       det_run interp_action_priv (riscv.Platform.Run.run1 RV32IM : Mt unit) mp tt mp1 -> Inv mp1) l s mp P :
    Rpm Dom cs md (start s) mp -> Inv mp -> segP Dom cs md l s mp P ->
    exists mp', (forall post, free.interpret interp_action_priv (runN (length l)) mp (fun _ => post) post <-> post mp') /\
      Inv mp' /\ exists s', Rpm Dom cs md (start s') mp' /\ P s' mp'.
  Proof.
    intros R HI H. destruct (xs_runN_unique Dom cs md Inv Hcons l s mp P R HI H) as (mp' & Hd & HI' & Hs).
    exists mp'. split; [|split; assumption].
    intros post. exact (det_interpret interp_action_priv _ mp tt mp' Hd (fun _ => post) post).
  Qed.
End DetP6.

Print Assumptions xs_runN_unique.
Print Assumptions xs_runN_interpret.
