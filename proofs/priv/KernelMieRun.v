(** * Interruptions, palier 3 : [mret], [csrrw _, mstatus, x0] et un pas complet ([run1]) gardent [MieInv]
    (suite de [KernelMie]). *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Map.Properties.
Require Import coqutil.Tactics.Tactics.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine riscv.Spec.Execute riscv.Spec.CSR riscv.Spec.LeakageOfInstr.
Require riscv.Spec.CSRSpec riscv.Spec.CSRGetSet.
Require Import riscv.Utility.Monads. Import MonadNotations.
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
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelMie processor.KernelUT.
Import ListNotations.

Local Open Scope Z_scope.

Section MieRun.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).

  (** ** Conservation par un calcul quelconque *)
  Definition Pres {A} (m: M A) : Prop :=
    forall s (PF: A -> MPrivMachine -> Prop), MieInv s -> mcomp_sat_priv m s PF (fun _ => False) ->
      mcomp_sat_priv m s (fun r s' => PF r s' /\ MieInv s') (fun _ => False).

  Lemma Pres_NoFm {A} (m: M A) : NoFm m -> Pres m.
  Proof. intros Hn s PF HI H. exact (sat_mie m s PF Hn HI H). Qed.

  Lemma Pres_bind {A B} (m: M A) (f: A -> M B) : Pres m -> (forall x, Pres (f x)) -> Pres (free.bind m f).
  Proof.
    intros Hm Hf s PF HI H. apply sat_bindM in H. apply sat_bindM.
    pose proof (Hm s _ HI H) as H1.
    eapply sat_weakenM; [| exact H1]. intros x s' [Hx HI']. exact (Hf x s' PF HI' Hx).
  Qed.

  Lemma Pres_Bind {A B} (m: M A) (f: A -> M B) : Pres m -> (forall x, Pres (f x)) -> Pres (Bind m f).
  Proof. exact (Pres_bind m f). Qed.

  Lemma decode_machine x : decodePrivMode x = Machine -> x = 3.
  Proof. cbv [decodePrivMode]. destruct x as [|p|p]; try discriminate. repeat (destruct p as [p|p|]; try discriminate). reflexivity. Qed.

  Ltac close_if := repeat (first
    [ match goal with |- context [if ?b then _ else _] =>
        lazymatch b with true => fail | false => fail | _ => idtac end;
        let b' := eval vm_compute in b in
        lazymatch b' with true => change b with true | false => change b with false end end
    | match goal with H: context [if ?b then _ else _] |- _ =>
        lazymatch b with true => fail | false => fail | _ => idtac end;
        let b' := eval vm_compute in b in
        lazymatch b' with true => change b with true in H | false => change b with false in H end end ]).

  Ltac evs := repeat (first
    [ progress close_if
    | progress cbn [free.interpret_fix free.interpret_body free.bind] in *
    | progress cbv [interp_action_priv] in *
    | progress cbn [interpret_priv interpret_action snd fst pcsrs pmode pbase rewrap mpcsrs mpmode mpbase getMachine
                    regs_get regs_set] in * ]).

  Ltac stepH H := first
    [ rewrite sat_bind in H | rewrite sat_ret in H | rewrite sat_getPrivMode in H
    | rewrite sat_getCSRField in H | rewrite sat_setCSRField in H | rewrite sat_setPrivMode in H
    | rewrite sat_setPC in H | rewrite sat_getRegister in H | rewrite sat_setRegister in H
    | rewrite sat_getPC in H | progress cbv [getXLEN when] in H | progress close_if ];
    cbn [mpcsrs mpmode mpbase regs_get regs_set frozen_field] in H.
  Ltac stepG := first
    [ rewrite sat_bind | rewrite sat_ret | rewrite sat_getPrivMode
    | rewrite sat_getCSRField | rewrite sat_setCSRField | rewrite sat_setPrivMode
    | rewrite sat_setPC | rewrite sat_getRegister | rewrite sat_setRegister
    | rewrite sat_getPC | progress cbv [getXLEN when] | progress close_if ];
    cbn [mpcsrs mpmode mpbase regs_get regs_set frozen_field].
  Ltac walk H := repeat (stepH H).
  Ltac walk_goal := repeat stepG.

  (** [mret] : vers le mode U, rien à vérifier ; vers le mode M ([MPP = 3]), [MIE] reçoit [MPIE = 0]. *)
  Lemma pres_mret : Pres (Execute.execute (CSRInstruction Mret) : M unit).
  Proof.
    intros [ [b mc] cs md] PF HI H.
    cbv [Execute.execute ExecuteCSR.execute] in H |- *.
    walk H. walk_goal.
    destruct md; cbn [PrivMode_ltb encodePrivMode Z.ltb Z.compare Pos.compare Pos.compare_cont when] in H |- *.
    - cbv [raiseException] in H. apply elim_raise_regs in H. destruct H as [_ []].
    - cbv [raiseException] in H. apply elim_raise_regs in H. destruct H as [_ []].
    - cbv [MieInv MieR] in HI. cbn [mpmode mpcsrs] in HI. destruct (HI eq_refl) as [Hmie Hmpie].
      walk H. walk_goal.
      destruct (Z.eqb (r_mpp cs) 3) eqn:E3; cbn [negb when] in H |- *; walk H; walk_goal.
      all: split; [exact H|].
      all: cbv [MieInv MieR]; cbn [mpmode mpcsrs]; cbv [set_mpp set_mprv set_mpie set_mie]; cbn [orb Z.eqb r_mie r_mpp r_mpie]; intros Hmd.
      + apply Z.eqb_eq in E3. rewrite E3 in Hmd. split; [exact (Hmpie E3) | discriminate].
      + apply decode_machine in Hmd. apply Z.eqb_neq in E3. contradiction.
  Qed.

  Lemma lookupCSR_MStatus (x: Z) : lookupCSR x = riscv.Spec.CSR.MStatus -> x = 768.
  Proof.
    intros H. unfold lookupCSR in H.
    repeat match type of H with
           | context [Z.eqb x ?k] => destruct (Z.eqb_spec x k); [ subst; first [ reflexivity | discriminate H ] | ]
           end.
    discriminate H.
  Qed.

  Lemma getReg0 (regs: Registers) : getReg regs 0 = ZToReg 0.
  Proof. cbv [getReg]. reflexivity. Qed.

  (** [csrrw rd, mstatus, x0] : [mstatus] reçoit 0 ([MIE = MPIE = 0], [MPP = U]). *)
  Lemma mieinv_zero B X md : MieInv (mkMPrivMachine B (set_mie (set_mpie (set_mpp X 0) 0) 0) md).
  Proof. cbv [MieInv MieR set_mie set_mpie set_mpp]. cbn. intros _. split; [reflexivity | intros; reflexivity]. Qed.

  Lemma Pres_getReg0 {A} (g: word -> M A) : Pres (g (ZToReg 0)) -> Pres (Bind (getRegister 0) g).
  Proof.
    intros Hg [ [b mc] cs md] PF HI H.
    rewrite sat_bind, sat_getRegister, getReg0 in H |- *. exact (Hg _ PF HI H).
  Qed.

  Lemma NoFm_checkPerm w c : NoFm (ExecuteCSR.checkPermissions w c : M unit).
  Proof.
    cbv [ExecuteCSR.checkPermissions]. cbv zeta. apply NoFm_Bind; [apply NoFm_getPriv | intros md].
    apply NoFm_when. apply NoFm_raise.
  Qed.

  (** [setCSR mstatus 0] : tous les champs reçoivent 0. *)
  Lemma pres_set0 : Pres (CSRSpec.setCSR riscv.Spec.CSR.MStatus (ZToReg 0) : M unit).
  Proof. exact (Pres_NoFm _ NoFm_set0). Qed.

  Lemma pres_csrw0 rd c : lookupCSR c = riscv.Spec.CSR.MStatus ->
    Pres (Execute.execute (CSRInstruction (Csrrw rd 0 c)) : M unit).
  Proof.
    intros Hc. apply lookupCSR_MStatus in Hc. subst c.
    cbv [Execute.execute ExecuteCSR.execute].
    change (lookupCSR 768) with riscv.Spec.CSR.MStatus.
    apply Pres_Bind; [apply Pres_NoFm, NoFm_checkPerm | intros _].
    apply Pres_getReg0.
    apply Pres_Bind; [apply Pres_NoFm, NoFm_getCSR | intros y].
    apply Pres_Bind; [exact pres_set0 | intros _].
    apply Pres_NoFm. apply NoFm_when. apply NoFm_setReg.
  Qed.


  (** ** Un pas complet *)
  Definition MstOK (i: Instruction) : Prop :=
    ~ MstA i \/ i = CSRInstruction Mret \/
    exists rd c, i = CSRInstruction (Csrrw rd 0 c) /\ lookupCSR c = riscv.Spec.CSR.MStatus.

  Lemma Pres_exec i : MstOK i -> Pres (Execute.execute i : M unit).
  Proof.
    intros [H | [-> | (rd & c & -> & Hc)]].
    - exact (Pres_NoFm _ (NoFm_execute i H)).
    - exact pres_mret.
    - exact (pres_csrw0 rd c Hc).
  Qed.

  Lemma Pres_rest (v: bits (8 * Z.of_nat 4)) :
    MstOK (decode RV32IM (Zmod.unsigned v)) ->
    Pres (leakage_event <- leakage_of_instr getRegister (decode RV32IM (Zmod.unsigned v));
          leakEvent leakage_event;; execute (decode RV32IM (Zmod.unsigned v));; endCycleNormal : M unit).
  Proof.
    intros Hm. apply Pres_Bind; [apply Pres_NoFm, NoFm_leakage | intros le].
    apply Pres_Bind; [ | intros _ ].
    { apply Pres_NoFm. cbv [leakEvent MetricMaterializeWithLeakage]. cbn [NoFm fst snd okM]. left. split; [exact I | intros; exact I]. }
    apply Pres_Bind; [ exact (Pres_exec _ Hm) | intros _ ].
    apply Pres_NoFm. cbv [endCycleNormal MetricMaterialize]. cbn [NoFm fst snd okM]. left. split; [exact I | intros; exact I].
  Qed.

  Lemma sat_actM {A} a (k: _ -> M A) s PF PA :
    mcomp_sat_priv (free.act a k) s PF PA = interp_action_priv a s (fun r s' => mcomp_sat_priv (k r) s' PF PA) PA.
  Proof. reflexivity. Qed.

  (** [FetchOKm s] : si le pc est exécutable, le mot lu n'est pas une instruction CSR sur [mstatus] (sauf
      [csrrw _, mstatus, x0]). *)
  Definition FetchOKm (s: MPrivMachine) : Prop :=
    let m := getMachine (mpbase s) in
    isXAddr4 (RiscvMachine.getPc m) (RiscvMachine.getXAddrs m) ->
    exists v, Memory.load_bytes 4 (RiscvMachine.getMem m) (RiscvMachine.getPc m) = Some v /\
              MstOK (decode RV32IM (Zmod.unsigned v)).

  Theorem run1_mie (s: MPrivMachine) (P: MPrivMachine -> Prop) :
    FetchOKm s -> MieInv s ->
    mcomp_sat_priv (run1 RV32IM : M unit) s (fun _ => P) (fun _ => False) ->
    mcomp_sat_priv (run1 RV32IM : M unit) s (fun _ s' => P s' /\ MieInv s') (fun _ => False).
  Proof.
    intros Hf HI H. destruct s as [ [ [regs pc npc mem xa lg tr] mc] cs md].
    cbv [FetchOKm] in Hf. cbn [mpbase getMachine RiscvMachine.getPc RiscvMachine.getXAddrs RiscvMachine.getMem] in Hf.
    cbv [run1] in H |- *.
    cbv [Bind free.Monad_free getPC leakEvent loadWord MetricMaterialize MetricMaterializeWithLeakage RVP] in H |- *.
    cbn [free.bind] in H |- *.
    rewrite sat_actM in H |- *. cbv [interp_action_priv] in H |- *. cbn [interpret_priv interpret_action snd pbase] in H |- *.
    rewrite sat_actM in H |- *. cbv [interp_action_priv] in H |- *. cbn [interpret_priv interpret_action snd pbase] in H |- *.
    cbv [Machine.loadWord MetricMaterialize] in H |- *. cbn [free.bind getPc getMachine mpbase] in H |- *.
    rewrite sat_actM in H |- *. cbv [interp_action_priv] in H |- *. cbn [interpret_priv snd pbase pcsrs pmode] in H |- *.
    destruct (pmp_gate _ _ _ _ _ _).
    - cbn [interpret_action] in H |- *. destruct H as [Hx Hl].
      cbn [rewrap mpbase getMachine getMetrics withBase pbase RiscvMachine.withLeakageEvent
           RiscvMachine.getXAddrs RiscvMachine.getMem RiscvMachine.getPc] in Hx, Hl |- *.
      split; [exact Hx|].
      destruct (Hf (Hx eq_refl)) as (v & Hv & Hm).
      rewrite Hv in Hl |- *.
      apply (Pres_rest v Hm); [exact HI | exact Hl].
    - contradiction.
  Qed.

End MieRun.
