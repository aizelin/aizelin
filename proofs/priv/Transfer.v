(** * Transfert : plateforme privilégiée -> MetricMinimalMMIO pour les instructions ordinaires.

    J3b/A2.1.  Pour une instruction RV32I/M qui n'est pas privilégiée, la sûreté de [run1] sur la
    plateforme privilégiée entraîne celle de [run1] sur [MetricMinimalMMIO] (avec les mêmes
    postconditions, à registres privilégiés et mode près, qui ne changent pas).  Cela permet de
    réutiliser telle quelle la preuve de pont de T-user pour tout ce qui n'est pas privilégié.

    Les seules primitives privilégiées qui apparaissent dans ces instructions sont dans
    [raiseExceptionWithInfo] (sauts et branches à cible désalignée, cause 0), que la plateforme
    refuse ([trap_ok]) : ces branches sont fausses des deux côtés. *)

From Coq Require Import ZArith List.
Require Import coqutil.Map.Interface.
Require Import coqutil.Z.Lia.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.Monads.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.Execute.
Require Import riscv.Spec.ExecuteI.
Require Import riscv.Spec.ExecuteM.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import processor.PrivPlatform.
Require Import processor.CsrSpec.
Import ListNotations.

Local Open Scope Z_scope.

Section Transfer.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).
  Local Notation mkM := mkMetricRiscvMachine.

  (** [NAP m] : aucune primitive privilégiée de [m] n'est atteignable avec succès, sauf sous un
      [raiseExceptionWithInfo] dont la cause est refusée par la plateforme. *)
  Inductive NAP {A: Type} : M A -> Prop :=
  | NAP_ret x : NAP (free.ret x)
  | NAP_act f p (k: primitive_result p -> M A) :
      nonpriv p -> (forall r, NAP (k r)) -> NAP (free.act (f, p) k)
  | NAP_raise B isInt code info (k: B -> M A) :
      ~ (regToZ_unsigned code = 2 \/ regToZ_unsigned code = 3 \/ regToZ_unsigned code = 8
         \/ regToZ_unsigned code = 11) ->
      NAP (Bind (raiseExceptionWithInfo isInt code info : M B) k).

  Lemma NAP_bind {A B} (m: M A) (k: A -> M B) :
    NAP m -> (forall x, NAP (k x)) -> NAP (Bind m k).
  Proof.
    intros Hm Hk. induction Hm.
    - exact (Hk x).
    - cbn [Bind free.Monad_free]. cbv [free.bind]. cbn.
      apply NAP_act; [assumption |]. intros r. apply H1.
    - match goal with |- NAP (Bind (Bind ?r ?k0) ?k) => assert (E: Bind (Bind r k0) k = Bind r (fun x => Bind (k0 x) k)) by exact (free.bind_assoc _ _ _); rewrite E end.
      apply NAP_raise. assumption.
  Qed.

  Lemma NAP_if {A} (c: bool) (t e: M A) : NAP t -> NAP e -> NAP (if c then t else e).
  Proof. destruct c; auto. Qed.

  Lemma NAP_raise_plain {A} (isInt code info: word) :
    ~ (regToZ_unsigned code = 2 \/ regToZ_unsigned code = 3 \/ regToZ_unsigned code = 8
       \/ regToZ_unsigned code = 11) ->
    NAP (raiseExceptionWithInfo isInt code info : M A).
  Proof.
    intros H. rewrite <- (free.bind_ret_r (raiseExceptionWithInfo isInt code info : M A)).
    apply NAP_raise. exact H.
  Qed.

  Lemma NAP_raise_cause0 {A} (info: word) :
    NAP (raiseExceptionWithInfo (ZToReg 0) (ZToReg 0) info : M A).
  Proof.
    apply NAP_raise_plain. rewrite (regToZ_ZToReg_small 0) by (rewrite Hw; lia). lia.
  Qed.

  (** Le transfert. *)
  Lemma transfer {A} (m: M A) : NAP m ->
    forall b cs md (postF: A -> MPrivMachine -> Prop) postA,
      mcomp_sat_priv m (mkMPrivMachine b cs md) postF postA ->
      free.interp interp_action m b (fun r b' => postF r (mkMPrivMachine b' cs md)).
  Proof.
    intros Hm. induction Hm as [x | f p k Hp Hk IH | B isInt code info k Hn]; intros b cs md postF postA H.
    - exact H.
    - rewrite priv_step_nonpriv in H by exact Hp.
      cbv [free.interp]. cbn [free.interp_fix free.interp_body].
      eapply interp_action_weaken_post; [| exact H].
      intros r b' Hb'. eapply IH. exact Hb'.
    - destruct b as [m0 mc0]. rewrite sat_bind in H.
      apply elim_raise_regs in H. destruct H as [Htrap _].
      cbv [trap_ok raise_regs set_mcc set_mepc set_mpie set_mpp set_mtval] in Htrap.
      cbn in Htrap. destruct Htrap as [_ Hc]. exfalso. apply Hn.
      exact Hc.
  Qed.

  Ltac nap :=
    first
      [ apply NAP_ret
      | apply NAP_raise_cause0
      | (apply NAP_if; nap)
      | (apply NAP_bind; [nap | let x := fresh "x" in intro x; nap])
      | (eapply NAP_act; [exact I | let r := fresh "r" in intro r; nap])
      | (cbv [when]; apply NAP_if; nap) ].

  Lemma NAP_exec_end i :
    NAP (Bind (Execute.execute (IInstruction i)) (fun _ => endCycleNormal) : M unit).
  Proof.
    apply NAP_bind.
    - cbv [Execute.execute]. destruct i; cbv [ExecuteI.execute]; nap.
    - intros _. nap.
  Qed.

  Lemma NAP_exec_end_M i :
    NAP (Bind (Execute.execute (MInstruction i)) (fun _ => endCycleNormal) : M unit).
  Proof.
    apply NAP_bind.
    - cbv [Execute.execute]. destruct i; cbv [ExecuteM.execute]; nap.
    - intros _. nap.
  Qed.

  (** Queue de [run1] après le décodage : fuite, événement de fuite, exécution, fin de cycle. *)
  Definition tail_of (ins: Instruction) : M unit :=
    Bind (LeakageOfInstr.leakage_of_instr getRegister ins) (fun le =>
      Bind (leakEvent le) (fun _ =>
        Bind (Execute.execute ins) (fun _ => endCycleNormal))).

  Lemma NAP_tail_I i : NAP (tail_of (IInstruction i)).
  Proof.
    unfold tail_of. apply NAP_bind.
    - cbv [LeakageOfInstr.leakage_of_instr]. destruct i; cbv [LeakageOfInstr.leakage_of_instr_I]; nap.
    - intros le. apply NAP_bind; [nap | intros _; apply NAP_exec_end].
  Qed.

  Lemma NAP_tail_M i : NAP (tail_of (MInstruction i)).
  Proof.
    unfold tail_of. apply NAP_bind.
    - cbv [LeakageOfInstr.leakage_of_instr]. destruct i; cbv [LeakageOfInstr.leakage_of_instr_M]; nap.
    - intros le. apply NAP_bind; [nap | intros _; apply NAP_exec_end_M].
  Qed.

  Lemma NAP_tail_uret : NAP (tail_of (CSRInstruction Uret)).
  Proof.
    unfold tail_of. cbv [LeakageOfInstr.leakage_of_instr Execute.execute ExecuteCSR.execute]. nap.
  Qed.

  (** ** Côté base ([MetricMinimalMMIO]) : introduction des primitives du début de [run1] *)

  Lemma base_bind {A B} (m: M A) (k: A -> M B) b post :
    free.interp interp_action (Bind m k) b post <->
    free.interp interp_action m b (fun a b' => free.interp interp_action (k a) b' post).
  Proof. exact (free.interp_bind interp_action interp_action_weaken_post b post m k). Qed.

  Lemma base_getPC m mc post :
    post m.(RiscvMachine.getPc) (mkM m mc) ->
    free.interp interp_action (getPC : M word) (mkM m mc) post.
  Proof. destruct m; intros H; exact H. Qed.

  Lemma base_leak e m mc post :
    post tt (mkM (RiscvMachine.withLeakageEvent e m) mc) ->
    free.interp interp_action (leakEvent e : M unit) (mkM m mc) post.
  Proof. destruct m; intros H; exact H. Qed.

  Lemma base_loadWord_fetch a z m mc post :
    isXAddr4 a m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) a 4 = Some z ->
    post (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z) (mkM m (addMetricLoads 1 mc)) ->
    free.interp interp_action (Machine.loadWord Fetch a : M _) (mkM m mc) post.
  Proof.
    intros Hx Hl H. destruct m. cbn [RiscvMachine.getMem RiscvMachine.getXAddrs] in Hx, Hl.
    cbv [free.interp]. cbn [free.interp_fix free.interp_body].
    cbv [interp_action MinimalMMIO.interpret_action]. cbn. split.
    - intros _. exact Hx.
    - cbn. rewrite Hl. exact H.
  Qed.

  Lemma run1_transfer iset m mc cs md z ins postF postA :
    NAP (tail_of ins) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode iset (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = ins ->
    mcomp_sat_priv (run1 iset : M unit) (sP m mc cs md) postF postA ->
    free.interp interp_action (run1 iset : M unit) (mkM m mc)
                (fun r b' => postF r (mkMPrivMachine b' cs md)).
  Proof.
    intros Hnap Hl Hd H.
    destruct m as [regs pc npc mem xaddrs log trace].
    cbv [run1] in H |- *.
    rewrite sat_bind in H. apply elim_getPC in H. cbn beta in H.
    rewrite sat_bind in H. apply elim_leakEvent in H.
    rewrite sat_bind in H.
    pose proof (elim_loadWord_fetch_pre _ _ _ _ _ _ _ H) as Hx.
    eapply (elim_loadWord_fetch _ z) in H; [| exact Hx | exact Hl]. cbn beta in H.
    match type of H with context [decode iset ?x] =>
      assert (Hd': decode iset x = ins) by exact Hd; rewrite Hd' in H end.
    pose proof (transfer _ Hnap _ _ _ _ _ H) as Htail.
    rewrite base_bind. apply base_getPC. cbn beta.
    rewrite base_bind. apply base_leak. cbn beta.
    rewrite base_bind. eapply base_loadWord_fetch; [exact Hx | exact Hl |]. cbn beta.
    rewrite Hd'. exact Htail.
  Qed.

End Transfer.
