(** * Transfert : plateforme privilégiée -> MetricMinimalMMIO pour les instructions ordinaires.

    J3b/A2.1 et A2.2.  Pour une instruction RV32I/M qui n'est pas privilégiée, la sûreté de [run1]
    sur la plateforme privilégiée entraîne celle de [run1] sur [MetricMinimalMMIO] (avec les mêmes
    postconditions, à registres privilégiés et mode près, qui ne changent pas).  Cela permet de
    réutiliser telle quelle la preuve de pont de T-user pour tout ce qui n'est pas privilégié.

    Deux mécanismes :
    - [NAP] (« no allowed priv ») : un prédicat syntaxique sur le programme monadique, pour les
      instructions dont le calcul n'atteint jamais de primitive privilégiée ;
    - [Safe] + [safe_transfer] : un prédicat sémantique (le calcul est sûr sur la plateforme de base
      avec une postcondition triviale), pour les sauts et branches dont le comportement dépend de
      l'état (alignement de la cible : A2.2).  Une cible désalignée lève une exception de cause 0,
      que la plateforme privilégiée accepte ([trap_ok]) et que la plateforme de base refuse. *)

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

  (** [NAP m] : aucune primitive privilégiée de [m] n'est atteignable. *)
  Inductive NAP {A: Type} : M A -> Prop :=
  | NAP_ret x : NAP (free.ret x)
  | NAP_act f p (k: primitive_result p -> M A) :
      nonpriv p -> (forall r, NAP (k r)) -> NAP (free.act (f, p) k).

  Lemma NAP_bind {A B} (m: M A) (k: A -> M B) :
    NAP m -> (forall x, NAP (k x)) -> NAP (Bind m k).
  Proof.
    intros Hm Hk. induction Hm.
    - exact (Hk x).
    - cbn [Bind free.Monad_free]. cbv [free.bind]. cbn.
      apply NAP_act; [assumption |]. intros r. apply H1.
  Qed.

  Lemma NAP_if {A} (c: bool) (t e: M A) : NAP t -> NAP e -> NAP (if c then t else e).
  Proof. destruct c; auto. Qed.

  (** Le transfert. *)
  Lemma transfer {A} (m: M A) : NAP m ->
    forall b cs md (postF: A -> MPrivMachine -> Prop) postA,
      mcomp_sat_priv m (mkMPrivMachine b cs md) postF postA ->
      free.interp interp_action m b (fun r b' => postF r (mkMPrivMachine b' cs md)).
  Proof.
    intros Hm. induction Hm as [x | f p k Hp Hk IH]; intros b cs md postF postA H.
    - exact H.
    - rewrite priv_step_nonpriv in H by exact Hp.
      cbv [free.interp]. cbn [free.interp_fix free.interp_body].
      eapply interp_action_weaken_post; [| exact H].
      intros r b' Hb'. eapply IH. exact Hb'.
  Qed.

  Ltac nap :=
    first
      [ apply NAP_ret
      | (apply NAP_if; nap)
      | (apply NAP_bind; [nap | let x := fresh "x" in intro x; nap])
      | (eapply NAP_act; [exact I | let r := fresh "r" in intro r; nap])
      | (cbv [when]; apply NAP_if; nap) ].

  (** Les sauts et branches : le calcul teste l'alignement de la cible (A2.2). *)
  Definition nonjump (i: InstructionI) : Prop :=
    match i with
    | Jal _ _ | Jalr _ _ _ | Beq _ _ _ | Bne _ _ _ | Blt _ _ _ | Bge _ _ _ | Bltu _ _ _ | Bgeu _ _ _ => False
    | _ => True
    end.

  (** Les chargements et rangements : leur accès aux données passe par la PMP (A4.2). *)
  Definition nonmem (i: InstructionI) : Prop :=
    match i with
    | Lb _ _ _ | Lh _ _ _ | Lw _ _ _ | Lbu _ _ _ | Lhu _ _ _ | Sb _ _ _ | Sh _ _ _ | Sw _ _ _ => False
    | _ => True
    end.

  Lemma NAP_exec_end i :
    nonjump i -> nonmem i ->
    NAP (Bind (Execute.execute (IInstruction i)) (fun _ => endCycleNormal) : M unit).
  Proof.
    intros Hnj Hnm.
    apply NAP_bind.
    - cbv [Execute.execute]. destruct i; cbv [ExecuteI.execute]; try (exfalso; exact Hnj); try (exfalso; exact Hnm); nap.
    - intros _. nap.
  Qed.

  Lemma NAP_exec_end_M i :
    NAP (Bind (Execute.execute (MInstruction i)) (fun _ => endCycleNormal) : M unit).
  Proof.
    apply NAP_bind.
    - cbv [Execute.execute]. destruct i; cbv [ExecuteM.execute]; nap.
    - intros _. nap.
  Qed.

  Lemma NAP_tail_I i : nonjump i -> nonmem i -> NAP (tail_of (IInstruction i)).
  Proof.
    intros Hnj Hnm. unfold tail_of. apply NAP_bind.
    - cbv [LeakageOfInstr.leakage_of_instr]. destruct i; cbv [LeakageOfInstr.leakage_of_instr_I]; nap.
    - intros le. apply NAP_bind; [nap | intros _; apply NAP_exec_end; [exact Hnj | exact Hnm]].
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
    pmp_fetchR cs md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    mcomp_sat_priv (run1 iset : M unit) (sP m mc cs md) postF postA ->
    free.interp interp_action (run1 iset : M unit) (mkM m mc)
                (fun r b' => postF r (mkMPrivMachine b' cs md)).
  Proof.
    intros Hnap Hl Hd Hf H.
    destruct m as [regs pc npc mem xaddrs log trace].
    cbv [run1] in H |- *.
    rewrite sat_bind in H. apply elim_getPC in H. cbn beta in H.
    rewrite sat_bind in H. apply elim_leakEvent in H.
    rewrite sat_bind in H.
    pose proof (elim_loadWord_fetch_pre _ _ _ _ _ _ _ Hf H) as Hx.
    eapply (elim_loadWord_fetch _ z) in H; [| exact Hf | exact Hx | exact Hl]. cbn beta in H.
    match type of H with context [decode iset ?x] =>
      assert (Hd': decode iset x = ins) by exact Hd; rewrite Hd' in H end.
    pose proof (transfer _ Hnap _ _ _ _ _ H) as Htail.
    rewrite base_bind. apply base_getPC. cbn beta.
    rewrite base_bind. apply base_leak. cbn beta.
    rewrite base_bind. eapply base_loadWord_fetch; [exact Hx | exact Hl |]. cbn beta.
    rewrite Hd'. exact Htail.
  Qed.

  (** ** Transfert sémantique : [Safe] (A2.2) *)

  (** Le calcul [m] est sûr sur la plateforme de base, avec une postcondition triviale : il
      n'atteint aucune primitive refusée par elle (CSR, mode, fin anticipée). *)
  Definition Safe {A} (m: M A) (b: MetricRiscvMachine) : Prop :=
    free.interp interp_action m b (fun _ _ => True).

  Lemma nonmem_load_and n s a (mach: RiscvMachine) (P1 P2: bits (8 * Z.of_nat n) -> RiscvMachine -> Prop) :
    MinimalMMIO.nonmem_load n s a mach P1 -> MinimalMMIO.nonmem_load n s a mach P2 ->
    MinimalMMIO.nonmem_load n s a mach (fun v m => P1 v m /\ P2 v m).
  Proof.
    intros (A & B & C & D) (A' & B' & C' & D').
    refine (conj A (conj B (conj C _))). intros v Hv. exact (conj (D v Hv) (D' v Hv)).
  Qed.

  Lemma load_and n s a (mach: RiscvMachine) (P1 P2: bits (8 * Z.of_nat n) -> RiscvMachine -> Prop) :
    ((s = Fetch -> isXAddr4 a mach.(getXAddrs)) /\ match Memory.load_bytes n mach.(getMem) a with
     | Some v => P1 v mach | None => MinimalMMIO.nonmem_load n s a mach P1 end) ->
    ((s = Fetch -> isXAddr4 a mach.(getXAddrs)) /\ match Memory.load_bytes n mach.(getMem) a with
     | Some v => P2 v mach | None => MinimalMMIO.nonmem_load n s a mach P2 end) ->
    ((s = Fetch -> isXAddr4 a mach.(getXAddrs)) /\ match Memory.load_bytes n mach.(getMem) a with
     | Some v => P1 v mach /\ P2 v mach | None => MinimalMMIO.nonmem_load n s a mach (fun v m => P1 v m /\ P2 v m) end).
  Proof.
    intros [F1 M1] [F2 M2]. split; [exact F1 |].
    destruct (Memory.load_bytes n mach.(getMem) a); [exact (conj M1 M2) | exact (nonmem_load_and _ _ _ _ _ _ M1 M2)].
  Qed.

  Lemma store_and n s a v (mach: RiscvMachine) (Q1 Q2: RiscvMachine -> Prop) :
    MinimalMMIO.store n s a v mach Q1 -> MinimalMMIO.store n s a v mach Q2 ->
    MinimalMMIO.store n s a v mach (fun m => Q1 m /\ Q2 m).
  Proof.
    unfold MinimalMMIO.store. destruct (Memory.store_bytes n mach.(getMem) a v); [intros H1 H2; exact (conj H1 H2) |].
    unfold MinimalMMIO.nonmem_store. intros (A & B & C) (A' & B' & C'). exact (conj A (conj B (conj C C'))).
  Qed.

  Lemma interpret_action_and a (mach: RiscvMachine) (P1 P2: _ -> RiscvMachine -> Prop) :
    MinimalMMIO.interpret_action a mach P1 (fun _ => False) ->
    MinimalMMIO.interpret_action a mach P2 (fun _ => False) ->
    MinimalMMIO.interpret_action a mach (fun r m => P1 r m /\ P2 r m) (fun _ => False).
  Proof.
    intros H1 H2.
    destruct a; cbn [MinimalMMIO.interpret_action] in *;
      first [ exact (conj H1 H2)
            | exact (load_and _ _ _ _ _ _ H1 H2)
            | exact (store_and _ _ _ _ _ _ _ H1 H2)
            | contradiction ].
  Qed.

  (** A4.2 : accès aux données (vérifiés par la PMP de la plateforme privilégiée) ; C4b : le fetch aussi. *)
  Definition datap (p: riscv_primitive) : Prop :=
    match p with
    | LoadByte Execute _ | LoadHalf Execute _ | LoadWord Execute _
    | LoadByte Fetch _ | LoadHalf Fetch _ | LoadWord Fetch _
    | StoreByte Execute _ _ | StoreHalf Execute _ _ | StoreWord Execute _ _
    | StoreByte Fetch _ _ | StoreHalf Fetch _ _ | StoreWord Fetch _ _ => True
    | _ => False
    end.

  (** [NoData m] : aucun accès aux données n'est atteignable dans [m]. *)
  Inductive NoData {A: Type} : M A -> Prop :=
  | ND_ret x : NoData (free.ret x)
  | ND_act f p (k: primitive_result p -> M A) :
      ~ datap p -> (forall r, NoData (k r)) -> NoData (free.act (f, p) k).

  Lemma ND_bind {A B} (m: M A) (k: A -> M B) :
    NoData m -> (forall x, NoData (k x)) -> NoData (Bind m k).
  Proof.
    intros Hm Hk. induction Hm.
    - exact (Hk x).
    - cbn [Bind free.Monad_free]. cbv [free.bind]. cbn.
      apply ND_act; [assumption |]. intros r. apply H1.
  Qed.

  Lemma ND_if {A} (c: bool) (t e: M A) : NoData t -> NoData e -> NoData (if c then t else e).
  Proof. destruct c; auto. Qed.

  Lemma safe_transfer {A} (m: M A) : NoData m -> forall b cs md (postF: A -> MPrivMachine -> Prop) postA,
    Safe m b ->
    mcomp_sat_priv m (mkMPrivMachine b cs md) postF postA ->
    free.interp interp_action m b (fun r b' => postF r (mkMPrivMachine b' cs md)).
  Proof.
    intros Hnd. induction Hnd as [x | f p k Hdp Hk IH]; intros b cs md postF postA Hs H; [exact H |].
    - assert (Hnp: nonpriv p).
      { destruct p; try match goal with s: SourceType |- _ => destruct s end;
          first [exact I | exact (Hdp I) | (exfalso; exact Hs)]. }
      rewrite priv_step_nonpriv in H by exact Hnp.
      cbv [Safe free.interp] in Hs |- *. cbn [free.interp_fix free.interp_body] in Hs |- *.
      cbv [interp_action] in Hs, H |- *.
      pose proof (interpret_action_and _ _ _ _ Hs H) as Hc.
      eapply MinimalMMIO.interpret_action_weaken_post; [| |exact Hc].
      + intros r mach [H1 H2]. exact (IH r _ cs md postF postA H1 H2).
      + intros s Hf. exact Hf.
  Qed.

  Lemma run1_transfer_safe iset m mc cs md z ins postF postA :
    NoData (tail_of ins) ->
    Safe (tail_of ins) (mkM (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m)
                            (addMetricLoads 1 mc)) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode iset (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = ins ->
    pmp_fetchR cs md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    mcomp_sat_priv (run1 iset : M unit) (sP m mc cs md) postF postA ->
    free.interp interp_action (run1 iset : M unit) (mkM m mc)
                (fun r b' => postF r (mkMPrivMachine b' cs md)).
  Proof.
    intros Hnd Hsafe Hl Hd Hf H.
    destruct m as [regs pc npc mem xaddrs log trace].
    cbv [run1] in H |- *.
    rewrite sat_bind in H. apply elim_getPC in H. cbn beta in H.
    rewrite sat_bind in H. apply elim_leakEvent in H.
    rewrite sat_bind in H.
    pose proof (elim_loadWord_fetch_pre _ _ _ _ _ _ _ Hf H) as Hx.
    eapply (elim_loadWord_fetch _ z) in H; [| exact Hf | exact Hx | exact Hl]. cbn beta in H.
    match type of H with context [decode iset ?x] =>
      assert (Hd': decode iset x = ins) by exact Hd; rewrite Hd' in H end.
    pose proof (safe_transfer _ Hnd _ _ _ _ _ Hsafe H) as Htail.
    rewrite base_bind. apply base_getPC. cbn beta.
    rewrite base_bind. apply base_leak. cbn beta.
    rewrite base_bind. eapply base_loadWord_fetch; [exact Hx | exact Hl |]. cbn beta.
    rewrite Hd'. exact Htail.
  Qed.


  (** ** Sauts alignés : [Safe] (A2.2) *)

  Lemma bb_assoc {A B C} (m: M A) (f: A -> M B) (g: B -> M C) b post :
    free.interp interp_action (Bind m (fun x => Bind (f x) g)) b post ->
    free.interp interp_action (Bind (Bind m f) g) b post.
  Proof. intros H. replace (Bind (Bind m f) g) with (Bind m (fun x => Bind (f x) g)) by exact (eq_sym (free.bind_assoc m f g)). exact H. Qed.
  Lemma bb_ret {A B} (x: A) (k: A -> M B) b post :
    free.interp interp_action (k x) b post -> free.interp interp_action (Bind (Return x) k) b post.
  Proof. intros H. exact H. Qed.
  Lemma bb_getPC {A} (k: word -> M A) m mc post :
    free.interp interp_action (k m.(RiscvMachine.getPc)) (mkM m mc) post ->
    free.interp interp_action (Bind getPC k) (mkM m mc) post.
  Proof. destruct m; intros H; exact H. Qed.
  Lemma bb_getRegister {A} x (k: word -> M A) m mc post :
    free.interp interp_action (k (getReg m.(RiscvMachine.getRegs) x)) (mkM m mc) post ->
    free.interp interp_action (Bind (getRegister x) k) (mkM m mc) post.
  Proof. destruct m; intros H; exact H. Qed.
  Lemma bb_leak {A} e (k: unit -> M A) m mc post :
    free.interp interp_action (k tt) (mkM (RiscvMachine.withLeakageEvent e m) mc) post ->
    free.interp interp_action (Bind (leakEvent e) k) (mkM m mc) post.
  Proof. destruct m; intros H; exact H. Qed.
  Lemma bb_setRegister {A} x v (k: unit -> M A) m mc post :
    free.interp interp_action (k tt) (mkM (RiscvMachine.withRegs (setReg x v m.(RiscvMachine.getRegs)) m) mc) post ->
    free.interp interp_action (Bind (setRegister x v) k) (mkM m mc) post.
  Proof. destruct m; intros H; exact H. Qed.
  Lemma bb_setPC {A} v (k: unit -> M A) m mc post :
    free.interp interp_action (k tt) (mkM (RiscvMachine.withNextPc v m) (addMetricJumps 1 mc)) post ->
    free.interp interp_action (Bind (setPC v) k) (mkM m mc) post.
  Proof. destruct m; intros H; exact H. Qed.
  Lemma bb_end {A} (k: unit -> M A) m mc post :
    free.interp interp_action (k tt) (mkM (updatePc m) (addMetricInstructions 1 mc)) post ->
    free.interp interp_action (Bind endCycleNormal k) (mkM m mc) post.
  Proof. destruct m; intros H; exact H. Qed.

  Lemma base_endCycleNormal m mc post :
    post tt (mkM (updatePc m) (addMetricInstructions 1 mc)) ->
    free.interp interp_action (endCycleNormal : M unit) (mkM m mc) post.
  Proof. destruct m; intros H; exact H. Qed.

  Ltac bs1 :=
    lazymatch goal with
    | |- free.interp _ (Bind (Bind _ _) _) _ _ => apply bb_assoc
    | |- free.interp _ (Bind (Return _) _) _ _ => apply bb_ret
    | |- free.interp _ (Bind getPC _) _ _ => apply bb_getPC
    | |- free.interp _ (Bind (getRegister _) _) _ _ => apply bb_getRegister
    | |- free.interp _ (Bind (leakEvent _) _) _ _ => apply bb_leak
    | |- free.interp _ (Bind (setRegister _ _) _) _ _ => apply bb_setRegister
    | |- free.interp _ (Bind (setPC _) _) _ _ => apply bb_setPC
    | |- free.interp _ (Bind endCycleNormal _) _ _ => apply bb_end
    | |- free.interp _ endCycleNormal _ _ => apply base_endCycleNormal
    | |- True => exact I
    | |- (fun _ _ => True) _ _ => exact I
    end.
  Ltac bsnorm :=
    cbv beta;
    cbn [RiscvMachine.getPc RiscvMachine.getRegs RiscvMachine.withLeakageEvent RiscvMachine.withRegs
         RiscvMachine.withNextPc] in *.
  Ltac bsif :=
    lazymatch goal with
    | |- free.interp _ (Bind (if ?c then _ else _) _) _ _ =>
        let E := fresh "E" in
        destruct c eqn:E;
        [ first [ (exfalso; congruence)
                | (exfalso; match goal with Hk: ?p -> ?q, Hp: ?p |- _ => specialize (Hk Hp); congruence end)
                | (exfalso; match goal with Hk: true = true -> _ |- _ => specialize (Hk eq_refl); congruence end)
                | cbv iota ]
        | cbv iota ]
    end.
  Ltac bs := repeat (first [bs1 | bsif]; bsnorm).

  Lemma Safe_tail_jump ins m mc :
    isjump ins -> jump_ok ins m.(RiscvMachine.getRegs) m.(RiscvMachine.getPc) ->
    Safe (tail_of ins) (mkM m mc).
  Proof.
    destruct m as [regs pc npc mem xa log trace]. cbn [RiscvMachine.getRegs RiscvMachine.getPc].
    intros Hj Hok. unfold Safe, tail_of.
    destruct ins as [i | | | | | | | | | ]; try contradiction Hj. destruct i; try contradiction Hj;
      cbv [jump_ok] in Hok; unfold misal in Hok;
      cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_I Execute.execute ExecuteI.execute when];
      bs.
  Qed.

  Ltac nd :=
    first
      [ apply ND_ret
      | (apply ND_if; nd)
      | (apply ND_bind; [nd | let x := fresh "x" in intro x; nd])
      | (eapply ND_act; [exact (fun x => x) | let r := fresh "r" in intro r; nd])
      | (cbv [when]; apply ND_if; nd) ].

  (** Les sauts et branches ne font aucun accès aux données (A4.2). *)
  Lemma ND_tail_jump ins : isjump ins -> NoData (tail_of ins).
  Proof.
    intros Hj. unfold tail_of.
    destruct ins as [i | | | | | | | | | ]; try contradiction Hj. destruct i; try contradiction Hj;
      cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_I
           Execute.execute ExecuteI.execute when raiseExceptionWithInfo raiseException];
      nd.
  Qed.

  (** ** A4.2 : chargements et rangements (accès aux données vérifiés par la PMP de la plateforme) *)

  (** Avant l'accès : lectures de registres et événements de fuite seulement ; l'accès est permis ; ensuite NAP. *)
  Inductive NAPR (cs: PrivRegs) (md: PrivMode) (regs: Registers) {A: Type} : M A -> Prop :=
  | NR_ret x : NAPR cs md regs (free.ret x)
  | NR_get f x (k: word -> M A) : NAPR cs md regs (k (getReg regs x)) -> NAPR cs md regs (free.act (f, GetRegister x) k)
  | NR_leak f e (k: unit -> M A) : NAPR cs md regs (k tt) -> NAPR cs md regs (free.act (f, LeakEvent e) k)
  | NR_data f p (k: primitive_result p -> M A) :
      data_gate cs md p = Some true -> (forall r, NAP (k r)) -> NAPR cs md regs (free.act (f, p) k).

  Lemma transfer_napr {A} cs md regs (m: M A) : NAPR cs md regs m ->
    forall mach mc postF postA, mach.(RiscvMachine.getRegs) = regs ->
      mcomp_sat_priv m (sP mach mc cs md) postF postA ->
      free.interp interp_action m (mkM mach mc) (fun r b' => postF r (mkMPrivMachine b' cs md)).
  Proof.
    induction 1 as [x | f x k Hk IH | f e k Hk IH | f p k Hg Hk]; intros mach mc postF postA Hr H.
    - exact H.
    - rewrite priv_step_nonpriv in H by exact I.
      destruct mach. cbn in Hr. subst regs.
      cbv [free.interp]. cbn [free.interp_fix free.interp_body].
      cbv [interp_action MinimalMMIO.interpret_action] in H |- *. cbn in H |- *.
      refine (IH _ _ _ _ _ H); reflexivity.
    - rewrite priv_step_nonpriv in H by exact I.
      destruct mach. cbn in Hr. subst regs.
      cbv [free.interp]. cbn [free.interp_fix free.interp_body].
      cbv [interp_action MinimalMMIO.interpret_action] in H |- *. cbn in H |- *.
      refine (IH _ _ _ _ _ H); reflexivity.
    - rewrite priv_step_gate_ok in H by exact Hg.
      cbv [free.interp]. cbn [free.interp_fix free.interp_body].
      eapply interp_action_weaken_post; [| exact H].
      intros r b' Hb'. destruct b' as [m' mc'].
      exact (transfer _ (Hk r) _ _ _ _ _ Hb').
  Qed.

  Lemma NR_assoc cs md regs {A B C} (m: M A) (f: A -> M B) (g: B -> M C) :
    NAPR cs md regs (Bind m (fun x => Bind (f x) g)) -> NAPR cs md regs (Bind (Bind m f) g).
  Proof. intros H. replace (Bind (Bind m f) g) with (Bind m (fun x => Bind (f x) g)) by exact (eq_sym (free.bind_assoc m f g)). exact H. Qed.
  Lemma NR_ret' cs md regs {A B} (v: A) (k: A -> M B) : NAPR cs md regs (k v) -> NAPR cs md regs (Bind (Return v) k).
  Proof. intros H. exact H. Qed.
  Lemma NR_get' cs md regs {B} x (k: word -> M B) : NAPR cs md regs (k (getReg regs x)) -> NAPR cs md regs (Bind (getRegister x) k).
  Proof. intros H. apply NR_get. exact H. Qed.
  Lemma NR_leak' cs md regs {B} e (k: unit -> M B) : NAPR cs md regs (k tt) -> NAPR cs md regs (Bind (leakEvent e) k).
  Proof. intros H. apply NR_leak. exact H. Qed.

  Lemma NR_data' cs md regs {B} f p (k: primitive_result p -> M B) :
    data_gate cs md p = Some true -> (forall r, NAP (k r)) -> NAPR cs md regs (Bind (free.act (f, p) free.ret) k).
  Proof. intros Hg Hk. apply NR_data; [exact Hg|]. intros r. exact (Hk r). Qed.

  Ltac nr1 :=
    lazymatch goal with
    | |- NAPR _ _ _ (Bind (Bind _ _) _) => apply NR_assoc
    | |- NAPR _ _ _ (Bind (Return _) _) => apply NR_ret'
    | |- NAPR _ _ _ (Bind (getRegister _) _) => apply NR_get'
    | |- NAPR _ _ _ (Bind (leakEvent _) _) => apply NR_leak'
    end.

  Ltac nap2 :=
    first
      [ apply NAP_ret
      | (apply NAP_if; nap2)
      | (apply NAP_bind; [nap2 | let x := fresh "x" in intro x; nap2])
      | (eapply NAP_act; [exact I | let r := fresh "r" in intro r; nap2])
      | (cbv [when]; apply NAP_if; nap2) ].

  (** L'accès aux données d'une instruction de chargement ou de rangement est permis par la PMP. *)
  Definition mem_gate (cs: PrivRegs) (md: PrivMode) (regs: Registers) (i: InstructionI) : bool :=
    match i with
    | Lb _ rs1 imm | Lbu _ rs1 imm => pmp_okR cs md Load (regToZ_unsigned (add (getReg regs rs1) (ZToReg imm))) 1
    | Lh _ rs1 imm | Lhu _ rs1 imm => pmp_okR cs md Load (regToZ_unsigned (add (getReg regs rs1) (ZToReg imm))) 2
    | Lw _ rs1 imm => pmp_okR cs md Load (regToZ_unsigned (add (getReg regs rs1) (ZToReg imm))) 4
    | Sb rs1 _ imm => pmp_okR cs md Store (regToZ_unsigned (add (getReg regs rs1) (ZToReg imm))) 1
    | Sh rs1 _ imm => pmp_okR cs md Store (regToZ_unsigned (add (getReg regs rs1) (ZToReg imm))) 2
    | Sw rs1 _ imm => pmp_okR cs md Store (regToZ_unsigned (add (getReg regs rs1) (ZToReg imm))) 4
    | _ => true
    end.

  Lemma napr_tail cs md regs i :
    ~ nonmem i -> mem_gate cs md regs i = true -> NAPR cs md regs (tail_of (IInstruction i) : M unit).
  Proof.
    intros Hm Hg. destruct i; try (exfalso; exact (Hm I)); unfold tail_of;
      cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_I
           Execute.execute ExecuteI.execute translate DefaultRiscvState
           Machine.loadByte Machine.loadHalf Machine.loadWord Machine.storeByte Machine.storeHalf Machine.storeWord
           MetricMaterialize];
      repeat (nr1; cbv beta);
      (apply NR_data'; [ cbv [mem_gate] in Hg; cbv [data_gate pmp_gate ld_access]; rewrite Hg; reflexivity
                       | let r := fresh "r" in intros r; nap2 ]).
  Qed.

  Lemma tail_mem_transfer i mach mc cs md postF postA :
    ~ nonmem i -> mem_gate cs md mach.(RiscvMachine.getRegs) i = true ->
    mcomp_sat_priv (tail_of (IInstruction i)) (sP mach mc cs md) postF postA ->
    free.interp interp_action (tail_of (IInstruction i)) (mkM mach mc) (fun r b' => postF r (mkMPrivMachine b' cs md)).
  Proof.
    intros Hm Hg H. exact (transfer_napr _ _ _ _ (napr_tail _ _ _ _ Hm Hg) mach mc postF postA eq_refl H).
  Qed.
  (** Accès refusé : même préfixe, l'accès [(at0, a0)] lève la faute. *)
  Inductive NAPRF (cs: PrivRegs) (md: PrivMode) (regs: Registers) (at0: AccessType) (a0: word) {A: Type} : M A -> Prop :=
  | NF_get f x (k: word -> M A) :
      NAPRF cs md regs at0 a0 (k (getReg regs x)) -> NAPRF cs md regs at0 a0 (free.act (f, GetRegister x) k)
  | NF_leak f e (k: unit -> M A) :
      NAPRF cs md regs at0 a0 (k tt) -> NAPRF cs md regs at0 a0 (free.act (f, LeakEvent e) k)
  | NF_data f p (k: primitive_result p -> M A) :
      data_gate cs md p = Some false -> data_access p = Some (at0, a0) -> NAPRF cs md regs at0 a0 (free.act (f, p) k).

  Definition same_but_trace (m1 m2: RiscvMachine) : Prop :=
    m1.(RiscvMachine.getRegs) = m2.(RiscvMachine.getRegs) /\ m1.(RiscvMachine.getPc) = m2.(RiscvMachine.getPc) /\
    m1.(RiscvMachine.getNextPc) = m2.(RiscvMachine.getNextPc) /\ m1.(RiscvMachine.getMem) = m2.(RiscvMachine.getMem) /\
    m1.(RiscvMachine.getXAddrs) = m2.(RiscvMachine.getXAddrs) /\ m1.(RiscvMachine.getLog) = m2.(RiscvMachine.getLog).

  Lemma fault_naprf {A} cs md regs at0 a0 (m: M A) : NAPRF cs md regs at0 a0 m ->
    forall mach mc postF postA,
      mcomp_sat_priv m (sP mach mc cs md) postF postA -> mach.(RiscvMachine.getRegs) = regs ->
      exists mach' mc', same_but_trace mach' mach /\
        postA (mkMPrivMachine
                 (mkM (MinimalMMIO.updatePc (RiscvMachine.withNextPc (ZToReg (cs.(r_mtvb) * 4)) mach')) mc')
                 (pmp_fault_final md (regToZ_unsigned mach'.(RiscvMachine.getPc)) (regToZ_unsigned a0)
                                  (pmp_cause at0) cs) Machine).
  Proof.
    induction 1 as [f x k Hk IH | f e k Hk IH | f p k Hg Ha0]; intros mach mc postF postA H Hr.
    - rewrite priv_step_nonpriv in H by exact I.
      destruct mach. cbn in Hr. subst regs.
      cbv [interp_action MinimalMMIO.interpret_action] in H. cbn in H.
      destruct (IH _ _ _ _ H eq_refl) as (mach' & mc' & Hs & Hp).
      exists mach', mc'. exact (conj Hs Hp).
    - rewrite priv_step_nonpriv in H by exact I.
      destruct mach. cbn in Hr. subst regs.
      cbv [interp_action MinimalMMIO.interpret_action] in H. cbn in H.
      destruct (IH _ _ _ _ H eq_refl) as (mach' & mc' & Hs & Hp).
      exists mach', mc'. refine (conj _ Hp).
      destruct Hs as (H1 & H2 & H3 & H4 & H5 & H6). cbn in *. repeat split; assumption.
    - destruct (priv_step_gate_fault _ _ _ _ _ _ _ _ Hg H) as (at_ & a & Ha & Hp).
      rewrite Ha0 in Ha. injection Ha as <- <-.
      exists mach, (f mc). split; [repeat split | exact Hp].
  Qed.

  Lemma NF_assoc cs md regs at0 a0 {A B C} (m: M A) (f: A -> M B) (g: B -> M C) :
    NAPRF cs md regs at0 a0 (Bind m (fun x => Bind (f x) g)) -> NAPRF cs md regs at0 a0 (Bind (Bind m f) g).
  Proof. intros H. replace (Bind (Bind m f) g) with (Bind m (fun x => Bind (f x) g)) by exact (eq_sym (free.bind_assoc m f g)). exact H. Qed.
  Lemma NF_ret' cs md regs at0 a0 {A B} (v: A) (k: A -> M B) :
    NAPRF cs md regs at0 a0 (k v) -> NAPRF cs md regs at0 a0 (Bind (Return v) k).
  Proof. intros H. exact H. Qed.
  Lemma NF_get' cs md regs at0 a0 {B} x (k: word -> M B) :
    NAPRF cs md regs at0 a0 (k (getReg regs x)) -> NAPRF cs md regs at0 a0 (Bind (getRegister x) k).
  Proof. intros H. apply NF_get. exact H. Qed.
  Lemma NF_leak' cs md regs at0 a0 {B} e (k: unit -> M B) :
    NAPRF cs md regs at0 a0 (k tt) -> NAPRF cs md regs at0 a0 (Bind (leakEvent e) k).
  Proof. intros H. apply NF_leak. exact H. Qed.
  Lemma NF_data' cs md regs at0 a0 {B} f p (k: primitive_result p -> M B) :
    data_gate cs md p = Some false -> data_access p = Some (at0, a0) ->
    NAPRF cs md regs at0 a0 (Bind (free.act (f, p) free.ret) k).
  Proof. intros Hg Ha. apply NF_data; assumption. Qed.

  Ltac nf1 :=
    lazymatch goal with
    | |- NAPRF _ _ _ _ _ (Bind (Bind _ _) _) => apply NF_assoc
    | |- NAPRF _ _ _ _ _ (Bind (Return _) _) => apply NF_ret'
    | |- NAPRF _ _ _ _ _ (Bind (getRegister _) _) => apply NF_get'
    | |- NAPRF _ _ _ _ _ (Bind (leakEvent _) _) => apply NF_leak'
    end.

  Definition mem_at (i: InstructionI) : AccessType :=
    match i with Sb _ _ _ | Sh _ _ _ | Sw _ _ _ => Store | _ => Load end.
  Definition mem_addr (regs: Registers) (i: InstructionI) : word :=
    match i with
    | Lb _ rs1 imm | Lbu _ rs1 imm | Lh _ rs1 imm | Lhu _ rs1 imm | Lw _ rs1 imm
    | Sb rs1 _ imm | Sh rs1 _ imm | Sw rs1 _ imm => add (getReg regs rs1) (ZToReg imm)
    | _ => ZToReg 0
    end.

  Lemma naprf_tail cs md regs i :
    ~ nonmem i -> mem_gate cs md regs i = false ->
    NAPRF cs md regs (mem_at i) (mem_addr regs i) (tail_of (IInstruction i) : M unit).
  Proof.
    intros Hm Hg. destruct i; try (exfalso; exact (Hm I)); unfold tail_of;
      cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_I
           Execute.execute ExecuteI.execute translate DefaultRiscvState
           Machine.loadByte Machine.loadHalf Machine.loadWord Machine.storeByte Machine.storeHalf Machine.storeWord
           MetricMaterialize];
      repeat (nf1; cbv beta);
      (apply NF_data'; [ cbv [mem_gate] in Hg; cbv [data_gate pmp_gate ld_access]; rewrite Hg; reflexivity | reflexivity ]).
  Qed.
  Lemma run1_mem_transfer iset m mc cs md z i postF postA :
    ~ nonmem i -> mem_gate cs md m.(RiscvMachine.getRegs) i = true ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode iset (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = IInstruction i ->
    pmp_fetchR cs md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    mcomp_sat_priv (run1 iset : M unit) (sP m mc cs md) postF postA ->
    free.interp interp_action (run1 iset : M unit) (mkM m mc)
                (fun r b' => postF r (mkMPrivMachine b' cs md)).
  Proof.
    intros Hm Hg Hl Hd Hf H.
    destruct m as [regs pc npc mem xaddrs log trace].
    cbv [run1] in H |- *.
    rewrite sat_bind in H. apply elim_getPC in H. cbn beta in H.
    rewrite sat_bind in H. apply elim_leakEvent in H.
    rewrite sat_bind in H.
    pose proof (elim_loadWord_fetch_pre _ _ _ _ _ _ _ Hf H) as Hx.
    eapply (elim_loadWord_fetch _ z) in H; [| exact Hf | exact Hx | exact Hl]. cbn beta in H.
    match type of H with context [decode iset ?x] =>
      assert (Hd': decode iset x = IInstruction i) by exact Hd; rewrite Hd' in H end.
    pose proof (fun Hg' => tail_mem_transfer i _ _ _ _ _ _ Hm Hg' H) as Htail. specialize (Htail Hg).
    rewrite base_bind. apply base_getPC. cbn beta.
    rewrite base_bind. apply base_leak. cbn beta.
    rewrite base_bind. eapply base_loadWord_fetch; [exact Hx | exact Hl |]. cbn beta.
    rewrite Hd'. exact Htail.
  Qed.

  Lemma run1_mem_fault iset m mc cs md z i postF postA :
    ~ nonmem i -> mem_gate cs md m.(RiscvMachine.getRegs) i = false ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode iset (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = IInstruction i ->
    pmp_fetchR cs md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    mcomp_sat_priv (run1 iset : M unit) (sP m mc cs md) postF postA ->
    exists mach' mc', same_but_trace mach' m /\
      postA (mkMPrivMachine
               (mkM (MinimalMMIO.updatePc (RiscvMachine.withNextPc (ZToReg (cs.(r_mtvb) * 4)) mach')) mc')
               (pmp_fault_final md (regToZ_unsigned m.(RiscvMachine.getPc))
                                (regToZ_unsigned (mem_addr m.(RiscvMachine.getRegs) i))
                                (pmp_cause (mem_at i)) cs) Machine).
  Proof.
    intros Hm Hg Hl Hd Hf H.
    destruct m as [regs pc npc mem xaddrs log trace].
    cbv [run1] in H.
    rewrite sat_bind in H. apply elim_getPC in H. cbn beta in H.
    rewrite sat_bind in H. apply elim_leakEvent in H.
    rewrite sat_bind in H.
    pose proof (elim_loadWord_fetch_pre _ _ _ _ _ _ _ Hf H) as Hx.
    eapply (elim_loadWord_fetch _ z) in H; [| exact Hf | exact Hx | exact Hl]. cbn beta in H.
    match type of H with context [decode iset ?x] =>
      assert (Hd': decode iset x = IInstruction i) by exact Hd; rewrite Hd' in H end.
    destruct (fault_naprf _ _ _ _ _ _ (naprf_tail cs md regs i Hm Hg) _ _ _ _ H eq_refl) as (mach' & mc' & Hs & Hp).
    exists mach', mc'. destruct Hs as (H1 & H2 & H3 & H4 & H5 & H6). cbn in *.
    split; [repeat split; assumption |]. rewrite H2 in Hp. exact Hp.
  Qed.

  (** C4b : fetch refusé par la PMP : faute d'accès instruction, cause 1, [mtval] = [mepc] = le pc. *)
  Lemma run1_fetch_fault iset m mc cs md postF postA :
    pmp_fetchR cs md (regToZ_unsigned m.(RiscvMachine.getPc)) = false ->
    mcomp_sat_priv (run1 iset : M unit) (sP m mc cs md) postF postA ->
    postA (mkMPrivMachine
             (mkM (MinimalMMIO.updatePc (RiscvMachine.withNextPc (ZToReg (cs.(r_mtvb) * 4))
                    (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m)))
                  (addMetricLoads 1 mc))
             (pmp_fault_final md (regToZ_unsigned m.(RiscvMachine.getPc))
                              (regToZ_unsigned m.(RiscvMachine.getPc)) 1 cs) Machine).
  Proof.
    intros Hf H.
    destruct m as [regs pc npc mem xaddrs log trace].
    cbv [run1] in H.
    rewrite sat_bind in H. apply elim_getPC in H. cbn beta in H.
    rewrite sat_bind in H. apply elim_leakEvent in H.
    rewrite sat_bind in H.
    exact (elim_loadWord_fetch_fault _ _ _ _ _ _ _ Hf H).
  Qed.
End Transfer.
