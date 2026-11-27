(** * Interruptions, palier 3 : le mode M garde [MIE = 0].

    [MieInv s] : en mode M, [MIE = 0], et [MPP = M] force [MPIE = 0] (un [mret] vers le mode M y laisse [MIE = 0]).
    Un pas sans trap ([RTstep] : [postA = False]) depuis un état qui vérifie [MieInv] le conserve, pourvu que
    l'instruction lue ne soit pas une instruction CSR sur [mstatus] autre que [csrrw _, mstatus, x0] ([MstW]) :
    - [NoFm m] : [m] n'appelle ni [SetCSRField] sur [MIE], [MPIE], [MPP], ni [SetPrivMode], sauf dans un sous-terme
      qui ne peut pas finir sans trap ([Aborts], par exemple [raiseException]) ; [sat_mie] : alors [MieInv] est
      conservé ;
    - [mret] et [csrrw _, mstatus, x0] : par calcul ([pres_mret], [pres_csrw0]).
    Avec [MIE = 0] en mode M, aucune interruption n'est prise en mode M ([irq_takenR]). *)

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

Section Mie.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Local Notation M := (free action result).

  Definition MieR (r: PrivRegs) (md: PrivMode) : Prop :=
    md = Machine -> r.(r_mie) = 0 /\ (r.(r_mpp) = 3 -> r.(r_mpie) = 0).
  Definition MieInv (s: MPrivMachine) : Prop := MieR s.(mpcsrs) s.(mpmode).

  (** Les actions permises : tout sauf le changement de mode et l'écriture d'une valeur non nulle dans [MIE], [MPIE], [MPP]. *)
  Definition okM (p: riscv_primitive) : Prop :=
    match p with
    | SetCSRField CSRField.MIE v | SetCSRField MPIE v | SetCSRField MPP v => v = 0
    | SetPrivMode _ => False
    | _ => True
    end.

  (** Un calcul qui ne peut pas finir sans trap. *)
  Definition Aborts {A} (m: M A) : Prop :=
    forall s (PF: A -> MPrivMachine -> Prop), ~ mcomp_sat_priv m s PF (fun _ => False).

  Fixpoint NoFm {A} (m: M A) : Prop :=
    match m with
    | free.act a k => (okM (snd a) /\ forall r, NoFm (k r)) \/ Aborts (free.act a k)
    | free.ret _ => True
    end.

  Lemma regs_set_mieR (r r': PrivRegs) (f: CSRField) v md :
    okM (SetCSRField f v) -> regs_set r f v = Some r' -> MieR r md -> MieR r' md.
  Proof.
    intros Hok H HM. unfold MieR in *. intros Hmd. specialize (HM Hmd). destruct HM as [HM1 HM2].
    destruct f; cbn [okM regs_set] in Hok, H; try contradiction.
    all: try (destruct (frozen_field _); [injection H as <-; exact (conj HM1 HM2) | discriminate]).
    all: injection H as <-; try subst v.
    all: cbv [set_mscratch set_mepc set_mtval set_mtvb set_mtvm set_mcc set_mci set_mtie set_msie set_mie set_mpie set_mpp
           set_meie set_msip set_pmpcfg0 set_pmpaddr0 set_pmpaddr1 set_pmpaddr2 set_pmpaddr3 set_tw set_mprv].
    all: repeat destruct_one_match; cbn [r_mie r_mpie r_mpp orb Z.eqb] in *.
    all: first [ exact (conj HM1 HM2) | (split; [ first [reflexivity | exact HM1] | intros; first [reflexivity | discriminate | exact (HM2 ltac:(assumption))] ]) ].
  Qed.

  Definition PMie (s: PrivMachine) : Prop := MieR s.(pcsrs) s.(pmode).

  Lemma interpret_priv_mie a (s: PrivMachine) postF postA :
    okM a -> PMie s -> interpret_priv a s postF postA ->
    interpret_priv a s (fun r s' => postF r s' /\ PMie s') postA.
  Proof.
    intros Hok HI H. destruct s as [b cs md].
    destruct a; cbn [interpret_priv pcsrs pmode pbase okM PMie] in H, Hok, HI |- *;
      try first
        [ contradiction
        | (destruct (regs_get cs _); [ exact (conj H HI) | contradiction ])
        | (destruct (regs_set cs _ _) as [r|] eqn:E; [ | contradiction ];
           refine (conj H _); exact (regs_set_mieR cs r _ _ md Hok E HI))
        | exact H
        | (destruct (pmp_gate _ cs md _ _ _);
           [ (eapply interpret_action_weaken_post; [ | | exact H ];
              [ intros r b' Hp; exact (conj Hp HI) | intros b' Hp; exact Hp ])
           | exact H ])
        | exact (conj H HI)
        | (eapply interpret_action_weaken_post; [ | | exact H ];
           [ intros r b' Hp; exact (conj Hp HI) | intros b' Hp; exact Hp ]) ].
  Qed.

  Lemma sat_mie {A} (m: M A) :
    forall (s: MPrivMachine) (PF: A -> MPrivMachine -> Prop),
    NoFm m -> MieInv s -> mcomp_sat_priv m s PF (fun _ => False) ->
    mcomp_sat_priv m s (fun r s' => PF r s' /\ MieInv s') (fun _ => False).
  Proof.
    induction m as [a k IH | x]; intros s PF Hn HI H.
    - cbn [NoFm] in Hn. destruct Hn as [[Ha Hk] | Hab]; [ | exfalso; exact (Hab s PF H) ].
      cbv [mcomp_sat_priv free.interpret] in H |- *.
      cbn [free.interpret_fix free.interpret_body] in H |- *.
      cbv [interp_action_priv] in H |- *.
      pose proof (interpret_priv_mie (snd a) (mkPrivMachine (getMachine (mpbase s)) (mpcsrs s) (mpmode s)) _ _ Ha HI H) as H2.
      eapply (interpret_priv_weaken_post _ _ _ _ _); [ | | exact H2 ].
      + intros r p (Hp & Hp2).
        exact (IH r (rewrap a s p) PF (Hk r) Hp2 Hp).
      + intros p Hp. exact Hp.
    - exact (conj H HI).
  Qed.

  (** ** Combinateurs *)
  Lemma sat_bindM {A B} (m: M A) (f: A -> M B) s PF PA :
    mcomp_sat_priv (free.bind m f) s PF PA <-> mcomp_sat_priv m s (fun x s' => mcomp_sat_priv (f x) s' PF PA) PA.
  Proof. exact (free.interpret_bind interp_action_priv interp_action_priv_weaken_post s PF PA m f). Qed.

  Lemma sat_weakenM {A} (m: M A) s (PF1 PF2: A -> MPrivMachine -> Prop) PA :
    (forall r s', PF1 r s' -> PF2 r s') -> mcomp_sat_priv m s PF1 PA -> mcomp_sat_priv m s PF2 PA.
  Proof.
    intros H. apply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [exact H | intros; assumption].
  Qed.

  Lemma Aborts_bind {A B} (m: M A) (f: A -> M B) : Aborts m -> Aborts (free.bind m f).
  Proof. intros H s PF Hs. apply sat_bindM in Hs. exact (H s _ Hs). Qed.

  Lemma NoFm_bind {A B} (m: M A) (f: A -> M B) : NoFm m -> (forall x, NoFm (f x)) -> NoFm (free.bind m f).
  Proof.
    induction m as [a k IH | x]; intros Hm Hf; cbn [free.bind NoFm] in *.
    - destruct Hm as [[Ha Hk] | Hab].
      + left. split; [exact Ha|]. intros r. exact (IH r (Hk r) Hf).
      + right. exact (Aborts_bind (free.act a k) f Hab).
    - exact (Hf x).
  Qed.

  Lemma NoFm_Bind {A B} (m: M A) (f: A -> M B) : NoFm m -> (forall x, NoFm (f x)) -> NoFm (Bind m f).
  Proof. exact (NoFm_bind m f). Qed.
  Lemma NoFm_if {A} (b: bool) (x y: M A) : NoFm x -> NoFm y -> NoFm (if b then x else y).
  Proof. destruct b; auto. Qed.
  Lemma NoFm_ret {A} (x: A) : NoFm (Return x : M A).
  Proof. exact I. Qed.
  Lemma NoFm_when (b: bool) (m: M unit) : NoFm m -> NoFm (when b m).
  Proof. intros H. destruct b; [exact H | exact I]. Qed.

  (** [raiseExceptionWithInfo] finit toujours par [EndCycleEarly] : il ne peut pas finir sans trap. *)
  Lemma Aborts_raiseI {A} (x y z: word) : Aborts (raiseExceptionWithInfo x y z : M A).
  Proof.
    intros s PF H. destruct s as [ [b mc] cs md].
    cbv [raiseExceptionWithInfo Bind Return free.Monad_free getPC getCSRField setCSRField setPC endCycleEarly
         MetricMaterialize] in H.
    cbn [free.bind] in H.
    cbv [mcomp_sat_priv free.interpret] in H.
    cbn [free.interpret_fix free.interpret_body] in H.
    repeat (cbv [interp_action_priv] in H; cbn [interpret_priv interpret_action snd fst pcsrs pmode pbase rewrap
              mpcsrs mpmode mpbase getMachine regs_get regs_set free.interpret_fix free.interpret_body] in H).
    repeat (destruct_one_match_hyp; try contradiction).
    all: try tauto.
    all: cbv [interp_action_priv] in H; cbn in H; tauto.
  Qed.

  Lemma NoFm_raise {A} (x y: word) : NoFm (raiseException x y : M A).
  Proof.
    cbv [raiseException]. pose proof (Aborts_raiseI (A := A) x y (ZToReg 0)) as H.
    cbv [raiseExceptionWithInfo Bind free.Monad_free getPC MetricMaterialize] in H |- *. cbn [free.bind NoFm] in H |- *.
    right. exact H.
  Qed.


  Lemma NoFm_bind_raise {A B} (x y: word) (k: A -> M B) : NoFm (free.bind (raiseException x y : M A) k).
  Proof.
    pose proof (Aborts_bind _ k (Aborts_raiseI (A := A) x y (ZToReg 0))) as H.
    cbv [raiseException raiseExceptionWithInfo Bind free.Monad_free getPC MetricMaterialize] in H |- *.
    cbn [free.bind NoFm] in H |- *. right. exact H.
  Qed.

  Lemma Aborts_tail {A} (e c: Z) (p: word) :
    Aborts (free.bind (setCSRField MPP (encodePrivMode Machine)) (fun _ => free.bind (setCSRField MPIE 0)
      (fun _ => free.bind (setCSRField MEPC e) (fun _ => free.bind (setCSRField MCauseCode c)
      (fun _ => free.bind (setPC p) (fun _ => endCycleEarly A))))) : M A).
  Proof.
    intros s PF H. destruct s as [ [b mc] cs md].
    cbv [getPC getCSRField setCSRField setPC endCycleEarly MetricMaterialize] in H.
    cbn [free.bind] in H.
    cbv [mcomp_sat_priv free.interpret] in H.
    cbn [free.interpret_fix free.interpret_body] in H.
    repeat (cbv [interp_action_priv] in H; cbn [interpret_priv interpret_action snd fst pcsrs pmode pbase rewrap
              mpcsrs mpmode mpbase getMachine regs_get regs_set free.interpret_fix free.interpret_body] in H).
    repeat (destruct_one_match_hyp; try contradiction).
    all: try tauto.
    all: cbv [interp_action_priv] in H; cbn in H; tauto.
  Qed.

  Lemma NoFm_of_Aborts {A} (m: M A) : Aborts m -> NoFm m.
  Proof. destruct m; cbn [NoFm]; [intros H; right; exact H | intros; exact I]. Qed.

  Ltac leftmost_raise X := lazymatch X with
    | free.bind ?m _ => leftmost_raise m
    | Bind ?m _ => leftmost_raise m
    | raiseException _ _ => idtac
    | raiseExceptionWithInfo _ _ _ => idtac
    | setCSRField MPP (encodePrivMode Machine) => idtac
    end.
  Ltac abortsM := lazymatch goal with
    | |- Aborts (free.bind (setCSRField MPP (encodePrivMode Machine)) _) => exact (Aborts_tail _ _ _)
    | |- Aborts (free.bind _ _) => apply Aborts_bind; abortsM
    | |- Aborts (Bind _ _) => apply Aborts_bind; abortsM
    | |- Aborts (raiseException _ _) => exact (Aborts_raiseI _ _ _)
    | |- Aborts (raiseExceptionWithInfo _ _ _) => exact (Aborts_raiseI _ _ _)
    end.
  Ltac raiseM := lazymatch goal with
    | |- NoFm ?X => leftmost_raise X; apply NoFm_of_Aborts; abortsM
    end.
  Ltac noFm := repeat (first [ exact I | raiseM
                            | progress cbn [NoFm okM fst snd free.bind] | progress cbv [Return Bind free.Monad_free]
                            | (left; split; [first [exact I | reflexivity]|]) | intro | apply NoFm_if | destruct_one_match ]).
  Ltac unfold_primsM := cbv [Bind Return free.Monad_free when translate DefaultRiscvState
      getRegister setRegister loadByte loadHalf loadWord loadDouble storeByte storeHalf storeWord storeDouble getPC setPC
      getCSRField setCSRField getPrivMode setPrivMode endCycleEarly endCycleNormal makeReservation clearReservation
      checkReservation MetricMaterialize fence getXLEN]; cbn [free.bind].

  Lemma NoFm_getCSR (c: CSR) : NoFm (CSRSpec.getCSR c : M word).
  Proof. destruct c; cbv [CSRSpec.getCSR CSRGetSet.getCSR CSRGetSet.getCSR_SStatus]; unfold_primsM; noFm.
 Qed.
  Lemma NoFm_getCSR2 (c: CSR) : NoFm (CSRGetSet.getCSR c : M Z).
  Proof. destruct c; cbv [CSRGetSet.getCSR CSRGetSet.getCSR_SStatus]; unfold_primsM; noFm. Qed.
  Lemma NoFm_setF (f: CSRField) (v: Z) : okM (SetCSRField f v) -> NoFm (setCSRField f v : M unit).
  Proof. intros H. cbv [setCSRField MetricMaterialize]. cbn [NoFm fst snd]. left. split; [exact H | intros; exact I]. Qed.
  Lemma NoFm_getF (f: CSRField) : NoFm (getCSRField f : M Z).
  Proof. cbv [getCSRField MetricMaterialize]. cbn [NoFm fst snd okM]. left. split; [exact I | intros; exact I]. Qed.
  Lemma NoFm_getPriv : NoFm (getPrivMode : M PrivMode).
  Proof. cbv [getPrivMode MetricMaterialize]. cbn [NoFm fst snd okM]. left. split; [exact I | intros; exact I]. Qed.
  Lemma NoFm_getPC : NoFm (getPC : M word).
  Proof. cbv [getPC MetricMaterialize]. cbn [NoFm fst snd okM]. left. split; [exact I | intros; exact I]. Qed.
  Lemma NoFm_setPC (a: word) : NoFm (setPC a : M unit).
  Proof. cbv [setPC MetricMaterialize]. cbn [NoFm fst snd okM]. left. split; [exact I | intros; exact I]. Qed.
  Lemma NoFm_endEarly {A} : NoFm (endCycleEarly A : M A).
  Proof. cbv [endCycleEarly MetricMaterialize]. cbn [NoFm fst snd okM]. left. split; [exact I | intros; exact I]. Qed.
  Lemma NoFm_getXLEN : NoFm (getXLEN : M Z).
  Proof. unfold_primsM; noFm. Qed.
  Lemma NoFm_getReg (r: Register) : NoFm (getRegister r : M word).
  Proof. cbv [getRegister MetricMaterialize]. cbn [NoFm fst snd okM]. left. split; [exact I | intros; exact I]. Qed.
  Lemma NoFm_setReg (r: Register) (x: word) : NoFm (setRegister r x : M unit).
  Proof. cbv [setRegister MetricMaterialize]. cbn [NoFm fst snd okM]. left. split; [exact I | intros; exact I]. Qed.

  Ltac structFm :=
    repeat first
      [ exact I
      | raiseM
      | apply NoFm_Bind; [ | intros ]
      | apply NoFm_when
      | apply NoFm_if
      | apply NoFm_ret
      | apply NoFm_getF | apply NoFm_getPriv | apply NoFm_getXLEN | raiseM
      | apply NoFm_getPC | apply NoFm_setPC | apply NoFm_endEarly
      | (apply NoFm_setF; first [exact I | reflexivity])
      | progress cbv zeta
      | progress cbv [CSRGetSet.setCSR_SStatus CSRGetSet.getCSR_SStatus] ].

  Lemma NoFm_setCSR (c: CSR) (v: Z) : c <> riscv.Spec.CSR.MStatus -> NoFm (CSRGetSet.setCSR c v : M unit).
  Proof.
    intros Hc. destruct c; try (exfalso; apply Hc; reflexivity); cbv [CSRGetSet.setCSR]; structFm.
  Qed.
  Lemma NoFm_setCSRw (c: CSR) (v: word) : c <> riscv.Spec.CSR.MStatus -> NoFm (CSRSpec.setCSR c v : M unit).
  Proof. intros Hc. cbv [CSRSpec.setCSR]. exact (NoFm_setCSR c _ Hc). Qed.

  (** Les instructions CSR sur [mstatus] et [mret] sont traitées à part. *)
  Definition MstA (i: Instruction) : Prop :=
    match i with
    | CSRInstruction (Csrrw _ _ c) | CSRInstruction (Csrrs _ _ c) | CSRInstruction (Csrrc _ _ c)
    | CSRInstruction (Csrrwi _ _ c) | CSRInstruction (Csrrsi _ _ c) | CSRInstruction (Csrrci _ _ c) =>
        lookupCSR c = riscv.Spec.CSR.MStatus
    | CSRInstruction Mret => True
    | _ => False
    end.

  Lemma NoFm_execute (i: Instruction) : ~ MstA i -> NoFm (Execute.execute i : M unit).
  Proof.
    intros Hm. destruct i as [i|i|i|i|i|i|i|i|ci|i]; cbn [Execute.execute].
    all: try solve [ destruct i; cbn [ExecuteI.execute ExecuteM.execute ExecuteI64.execute ExecuteM64.execute]; unfold_primsM; noFm ].
    all: try solve [ raiseM ].
    all: try solve [ unfold_primsM; noFm ].
    destruct ci; cbn [MstA] in Hm; cbn [ExecuteCSR.execute]; cbv [ExecuteCSR.checkPermissions];
      try (exfalso; apply Hm; exact I);
      repeat first
        [ exact I
        | raiseM
        | apply NoFm_Bind; [ | intros ]
        | apply NoFm_getCSR | apply NoFm_getCSR2
        | (apply NoFm_setCSRw; exact Hm)
        | apply NoFm_when | apply NoFm_if | apply NoFm_ret
        | apply NoFm_getPriv | raiseM | apply NoFm_getF
        | apply NoFm_getPC | apply NoFm_setPC | apply NoFm_getReg | apply NoFm_setReg | apply NoFm_endEarly
        | progress cbv zeta
        | (destruct_one_match) ].
  Qed.

  Lemma regToZ0 : regToZ_unsigned (ZToReg 0 : word) = 0.
  Proof. apply regToZ_ZToReg_small. destruct width_cases as [E|E]; rewrite E; split; [lia | reflexivity | lia | reflexivity]. Qed.

  Lemma bitSlice0 i j : bitSlice 0 i j = 0.
  Proof. cbv [bitSlice]. rewrite Z.shiftr_0_l. apply Z.land_0_l. Qed.

  (** [setCSR mstatus 0] : chaque champ reçoit 0. *)
  Lemma NoFm_set0 : NoFm (CSRSpec.setCSR riscv.Spec.CSR.MStatus (ZToReg 0) : M unit).
  Proof.
    cbv [CSRSpec.setCSR CSRGetSet.setCSR]. rewrite regToZ0, ?bitSlice0. structFm.
  Qed.

  Lemma NoFm_leakage (i: Instruction) : NoFm (leakage_of_instr getRegister i : M _).
  Proof.
    cbv [leakage_of_instr instr_leakage]. apply NoFm_Bind; [ | intros; exact I ].
    destruct i as [i|i|i|i|i|i|i|i|ci|i]; try exact I; apply NoFm_Bind; try (intros; exact I);
      destruct i; cbv [leakage_of_instr_I leakage_of_instr_M leakage_of_instr_I64 leakage_of_instr_M64];
      unfold_primsM; noFm.
  Qed.


End Mie.
