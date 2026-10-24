(** * A5 (ii) : sans écriture de [mie], les bits d'activation des interruptions ne changent pas.

    Les champs [MTIE] et [MSIE] de la plateforme privilégiée ne changent que par [SetCSRField MTIE]/[SetCSRField MSIE]
    (les traps, fautes PMP et entrées d'interruption les recopient).  [NoF m] : le terme [m] de la monade libre ne
    contient aucune de ces deux actions ; [sat_irq] : si [NoF m], toute issue de [m] a les mêmes [mtie]/[msie] que
    l'état de départ.  Le préfixe de [run1] (lecture du pc, événement de fuite, lecture de l'instruction) est traité
    par [Good]/[sat_irq_good] : il suffit que le mot lu ne décode pas en une écriture de [mie]. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Map.Properties.
Require Import coqutil.Tactics.Tactics.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine riscv.Spec.Execute riscv.Spec.CSR riscv.Spec.LeakageOfInstr.
Require riscv.Spec.CSRSpec riscv.Spec.CSRGetSet.
Require Import riscv.Utility.Monads.
Require Import riscv.Spec.CSRField.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Spec.Primitives.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import processor.PrivPlatform processor.CsrSpec.
Import ListNotations.

Local Open Scope Z_scope.

Section Irq.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Local Notation M := (free action result).

  (** Les actions permises : tout sauf l'écriture de [MTIE] ou de [MSIE]. *)
  Definition okP (p: riscv_primitive) : Prop :=
    match p with
    | SetCSRField MTIE _ | SetCSRField MSIE _ => False
    | _ => True
    end.

  Fixpoint NoF {A} (m: M A) : Prop :=
    match m with
    | free.act a k => okP (snd a) /\ forall r, NoF (k r)
    | free.ret _ => True
    end.

  Lemma NoF_bind {A B} (m: M A) (f: A -> M B) : NoF m -> (forall x, NoF (f x)) -> NoF (free.bind m f).
  Proof.
    induction m as [a k IH | x]; intros Hm Hf; cbn [free.bind NoF] in *.
    - destruct Hm as [Ha Hk]. split; [exact Ha|]. intros r. exact (IH r (Hk r) Hf).
    - exact (Hf x).
  Qed.

  Definition PSame (s s': PrivMachine) : Prop :=
    r_mtie (pcsrs s') = r_mtie (pcsrs s) /\ r_msie (pcsrs s') = r_msie (pcsrs s).

  Definition Same (s s': MPrivMachine) : Prop :=
    r_mtie (mpcsrs s') = r_mtie (mpcsrs s) /\ r_msie (mpcsrs s') = r_msie (mpcsrs s).

  Lemma regs_set_irq (r r': PrivRegs) (f: CSRField) v :
    okP (SetCSRField f v) -> regs_set r f v = Some r' -> r_mtie r' = r_mtie r /\ r_msie r' = r_msie r.
  Proof.
    intros Hok H. destruct f; cbn [okP regs_set] in *; try contradiction;
      try (injection H as <-; split; reflexivity);
      try (destruct (frozen_field _); [injection H as <-; split; reflexivity | discriminate]);
      try (injection H as <-; cbv [set_mscratch set_mepc set_mtval set_mtvb set_mtvm set_mcc set_mci set_mie set_mpie set_mpp
             set_meie set_msip set_pmpcfg0 set_pmpaddr0 set_pmpaddr1 set_pmpaddr2 set_pmpaddr3];
           repeat destruct_one_match; split; reflexivity).
  Qed.

  Lemma interpret_priv_irq a (s: PrivMachine) postF postA :
    okP a -> interpret_priv a s postF postA ->
    interpret_priv a s (fun r s' => postF r s' /\ PSame s s') (fun s' => postA s' /\ PSame s s').
  Proof.
    intros Hok H. destruct s as [b cs md].
    destruct a; cbn [interpret_priv pcsrs pmode pbase okP] in H, Hok |- *;
      try first
        [ (destruct (regs_get cs _); [ exact (conj H (conj eq_refl eq_refl)) | contradiction ])
        | (destruct (regs_set cs _ _) as [r|] eqn:E; [ | contradiction ];
           refine (conj H _); exact (regs_set_irq cs r _ _ Hok E))
        | (destruct H as [Hok' H]; exact (conj Hok' (conj H (conj eq_refl eq_refl))))
        | (destruct (pmp_gate _ cs md _ _ _);
           [ (eapply interpret_action_weaken_post; [ | | exact H ];
              [ intros r b' Hp; exact (conj Hp (conj eq_refl eq_refl))
              | intros b' Hp; exact (conj Hp (conj eq_refl eq_refl)) ])
           | exact (conj H (conj eq_refl eq_refl)) ])
        | exact (conj H (conj eq_refl eq_refl))
        | (eapply interpret_action_weaken_post; [ | | exact H ];
           [ intros r b' Hp; exact (conj Hp (conj eq_refl eq_refl))
           | intros b' Hp; exact (conj Hp (conj eq_refl eq_refl)) ]) ].
  Qed.

  Lemma Same_trans s1 s2 s3 : Same s1 s2 -> Same s2 s3 -> Same s1 s3.
  Proof. intros [A1 B1] [A2 B2]. split; congruence. Qed.

  Lemma sat_irq {A} (m: M A) :
    forall (s: MPrivMachine) (PF: A -> MPrivMachine -> Prop) PA,
    NoF m -> mcomp_sat_priv m s PF PA ->
    mcomp_sat_priv m s (fun r s' => PF r s' /\ Same s s') (fun s' => PA s' /\ Same s s').
  Proof.
    induction m as [a k IH | x]; intros s PF PA Hn H.
    - cbv [mcomp_sat_priv free.interpret] in H |- *.
      cbn [free.interpret_fix free.interpret_body] in H |- *.
      cbv [interp_action_priv] in H |- *.
      cbn [NoF] in Hn. destruct Hn as [Ha Hk].
      eapply (interpret_priv_weaken_post _ _ _ _ _); [ | | exact (interpret_priv_irq _ _ _ _ Ha H) ].
      + intros r p (Hp & S1 & S2).
        pose proof (IH r (rewrap a s p) PF PA (Hk r) Hp) as Hk'.
        eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [ | | exact Hk' ].
        * intros v s' (A1 & B1). refine (conj A1 (Same_trans _ _ _ _ B1)). exact (conj S1 S2).
        * intros s' (A1 & B1). refine (conj A1 (Same_trans _ _ _ _ B1)). exact (conj S1 S2).
      + intros p (Hp & S1 & S2). exact (conj Hp (conj S1 S2)).
    - exact (conj H (conj eq_refl eq_refl)).
  Qed.

  (** ** Les instructions qui n'écrivent pas [mie] *)
  Lemma NoF_if {A} (b: bool) (x y: M A) : NoF x -> NoF y -> NoF (if b then x else y).
  Proof. destruct b; auto. Qed.
  Ltac noF := repeat (first [ exact I | progress cbn [NoF okP fst snd free.bind] | progress cbv [Return Bind free.Monad_free]
                            | split | intro | apply NoF_if | destruct_one_match ]).
  Ltac unfold_prims := cbv [Bind Return free.Monad_free when raiseException raiseExceptionWithInfo translate DefaultRiscvState
      getRegister setRegister loadByte loadHalf loadWord loadDouble storeByte storeHalf storeWord storeDouble getPC setPC
      getCSRField setCSRField getPrivMode setPrivMode endCycleEarly endCycleNormal makeReservation clearReservation
      checkReservation MetricMaterialize fence getXLEN]; cbn [free.bind].

  Lemma NoF_Bind {A B} (m: M A) (f: A -> M B) : NoF m -> (forall x, NoF (f x)) -> NoF (Bind m f).
  Proof. exact (NoF_bind m f). Qed.

  Definition MieW (i: Instruction) : Prop :=
    match i with
    | CSRInstruction (Csrrw _ _ c) | CSRInstruction (Csrrs _ _ c) | CSRInstruction (Csrrc _ _ c)
    | CSRInstruction (Csrrwi _ _ c) | CSRInstruction (Csrrsi _ _ c) | CSRInstruction (Csrrci _ _ c) => lookupCSR c = riscv.Spec.CSR.MIE
    | _ => False
    end.

  Lemma lookupCSR_MIE (x: Z) : lookupCSR x = riscv.Spec.CSR.MIE -> x = 772.
  Proof.
    intros H. unfold lookupCSR in H.
    repeat match type of H with
           | context [Z.eqb x ?k] => destruct (Z.eqb_spec x k); [ subst; first [ reflexivity | discriminate H ] | ]
           end.
    discriminate H.
  Qed.

  Lemma NoF_getCSR (c: CSR) : NoF (CSRSpec.getCSR c : M word).
  Proof. destruct c; cbv [CSRSpec.getCSR CSRGetSet.getCSR CSRGetSet.getCSR_SStatus]; unfold_prims; noF. Qed.

  Lemma NoF_getCSR2 (c: CSR) : NoF (CSRGetSet.getCSR c : M Z).
  Proof. destruct c; cbv [CSRGetSet.getCSR CSRGetSet.getCSR_SStatus]; unfold_prims; noF. Qed.

  Lemma NoF_setF (f: CSRField) (v: Z) : okP (SetCSRField f v) -> NoF (setCSRField f v : M unit).
  Proof. intros H. cbv [setCSRField MetricMaterialize]. cbn [NoF fst snd]. split; [exact H | intros; exact I]. Qed.
  Lemma NoF_getF (f: CSRField) : NoF (getCSRField f : M Z).
  Proof. cbv [getCSRField MetricMaterialize]. cbn [NoF fst snd okP]. split; [exact I | intros; exact I]. Qed.
  Lemma NoF_getPriv : NoF (getPrivMode : M PrivMode).
  Proof. cbv [getPrivMode MetricMaterialize]. cbn [NoF fst snd okP]. split; [exact I | intros; exact I]. Qed.
  Lemma NoF_ret {A} (x: A) : NoF (Return x : M A).
  Proof. exact I. Qed.
  Lemma NoF_when (b: bool) (m: M unit) : NoF m -> NoF (when b m).
  Proof. intros H. destruct b; [exact H | exact I]. Qed.
  Lemma NoF_raise {A} (x y: word) : NoF (raiseException x y : M A).
  Proof. unfold_prims; noF. Qed.
  Lemma NoF_getPC : NoF (getPC : M word).
  Proof. cbv [getPC MetricMaterialize]. cbn [NoF fst snd okP]. split; [exact I | intros; exact I]. Qed.
  Lemma NoF_setPC (a: word) : NoF (setPC a : M unit).
  Proof. cbv [setPC MetricMaterialize]. cbn [NoF fst snd okP]. split; [exact I | intros; exact I]. Qed.
  Lemma NoF_endEarly {A} : NoF (endCycleEarly A : M A).
  Proof. cbv [endCycleEarly MetricMaterialize]. cbn [NoF fst snd okP]. split; [exact I | intros; exact I]. Qed.
  Lemma NoF_getXLEN : NoF (getXLEN : M Z).
  Proof. unfold_prims; noF. Qed.

  Ltac structF :=
    repeat first
      [ exact I
      | apply NoF_Bind; [ | intros ]
      | apply NoF_when
      | apply NoF_if
      | apply NoF_ret
      | apply NoF_getF | apply NoF_getPriv | apply NoF_getXLEN | apply NoF_raise
      | apply NoF_getPC | apply NoF_setPC | apply NoF_endEarly
      | (apply NoF_setF; exact I)
      | progress cbv zeta
      | progress cbv [CSRGetSet.setCSR_SStatus CSRGetSet.getCSR_SStatus] ].

  Lemma NoF_setCSR (c: CSR) (v: word) : c <> riscv.Spec.CSR.MIE -> NoF (CSRSpec.setCSR c v : M unit).
  Proof.
    intros Hc. destruct c; try (exfalso; apply Hc; reflexivity); cbv [CSRSpec.setCSR CSRGetSet.setCSR]; structF.
  Qed.

  Lemma NoF_getReg (r: Register) : NoF (getRegister r : M word).
  Proof. cbv [getRegister MetricMaterialize]. cbn [NoF fst snd okP]. split; [exact I | intros; exact I]. Qed.
  Lemma NoF_setReg (r: Register) (x: word) : NoF (setRegister r x : M unit).
  Proof. cbv [setRegister MetricMaterialize]. cbn [NoF fst snd okP]. split; [exact I | intros; exact I]. Qed.
  Lemma NoF_setPriv (md: PrivMode) : NoF (setPrivMode md : M unit).
  Proof. cbv [setPrivMode MetricMaterialize]. cbn [NoF fst snd okP]. split; [exact I | intros; exact I]. Qed.

  Lemma NoF_execute (i: Instruction) : ~ MieW i -> NoF (Execute.execute i : M unit).
  Proof.
    intros Hm. destruct i as [i|i|i|i|i|i|i|i|ci|i]; cbn [Execute.execute].
    all: try solve [ destruct i; cbn [ExecuteI.execute ExecuteM.execute ExecuteI64.execute ExecuteM64.execute]; unfold_prims; noF ].
    all: try solve [ apply NoF_raise ].
    all: try solve [ unfold_prims; noF ].
    destruct ci; cbn [MieW] in Hm; cbn [ExecuteCSR.execute]; cbv [ExecuteCSR.checkPermissions];
      repeat first
        [ exact I
        | apply NoF_Bind; [ | intros ]
        | apply NoF_getCSR | apply NoF_getCSR2
        | (apply NoF_setCSR; exact Hm)
        | apply NoF_when | apply NoF_if | apply NoF_ret
        | apply NoF_getPriv | apply NoF_setPriv | apply NoF_raise | apply NoF_getF | (apply NoF_setF; exact I)
        | apply NoF_getPC | apply NoF_setPC | apply NoF_getReg | apply NoF_setReg | apply NoF_endEarly
        | progress cbv zeta
        | (destruct_one_match) ].
  Qed.

  Lemma NoF_leakage (i: Instruction) : NoF (leakage_of_instr getRegister i : M _).
  Proof.
    cbv [leakage_of_instr instr_leakage]. apply NoF_Bind; [ | intros; exact I ].
    destruct i as [i|i|i|i|i|i|i|i|ci|i]; try exact I; apply NoF_Bind; try (intros; exact I);
      destruct i; cbv [leakage_of_instr_I leakage_of_instr_M leakage_of_instr_I64 leakage_of_instr_M64];
      unfold_prims; noF.
  Qed.
End Irq.
