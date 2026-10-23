(** * J6 : confinement du mode utilisateur (deuxième partie : la plateforme privilégiée).

    On remonte [KernelConf.interpret_action_BC] à [mcomp_sat_priv], pour les trois formes de queue
    d'instruction que [Transfer.v] distingue :

    - [NAPS] : aucune primitive privilégiée, aucun rangement (arithmétique, [lui], [fence], M) ;
    - [NAPRS] : lectures de registres, puis un accès aux données que la PMP permet, puis [NAPS]
      (chargements et rangements permis) ;
    - [NDS] avec [Safe] : sauts et branches dont la cible est alignée (aucun accès aux données).

    Dans chaque cas, si le calcul est sûr avec la postcondition [PF], il l'est avec
    [PF /\ PC K s s'] : l'état final est obtenu sans toucher à [K] ([BC]), avec les mêmes CSR et le
    même mode. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.Monads.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.LeakageOfInstr.
Require Import riscv.Platform.Run.
Require Import riscv.Spec.Execute.
Require Import riscv.Spec.ExecuteI.
Require Import riscv.Spec.ExecuteM.
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Spec.Primitives.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import processor.PrivPlatform.
Require Import processor.CsrSpec.
Require Import processor.KernelConf.
Require Import processor.Transfer.
Import ListNotations.

Local Open Scope Z_scope.

Section KernelConf2.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).

  Definition PC (K: word -> Prop) (s s': MPrivMachine) : Prop :=
    BC K s.(mpbase).(getMachine) s'.(mpbase).(getMachine) /\ s'.(mpcsrs) = s.(mpcsrs) /\ s'.(mpmode) = s.(mpmode).

  Lemma PC_refl K s : PC K s s.
  Proof. exact (conj (BC_refl _ _) (conj eq_refl eq_refl)). Qed.

  Lemma PC_trans K s1 s2 s3 : PC K s1 s2 -> PC K s2 s3 -> PC K s1 s3.
  Proof.
    intros (A1 & A2 & A3) (B1 & B2 & B3). refine (conj (BC_trans _ _ _ _ A1 B1) (conj _ _)).
    - rewrite B2. exact A2.
    - rewrite B3. exact A3.
  Qed.

  Lemma sat_weaken {A} (m: M A) s (PF1 PF2: A -> MPrivMachine -> Prop) (PA1 PA2: MPrivMachine -> Prop) :
    (forall r s', PF1 r s' -> PF2 r s') -> (forall s', PA1 s' -> PA2 s') ->
    mcomp_sat_priv m s PF1 PA1 -> mcomp_sat_priv m s PF2 PA2.
  Proof.
    intros HF HA H.
    eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [exact HF | exact HA | exact H].
  Qed.

  Definition nostore (p: riscv_primitive) : Prop :=
    match p with
    | StoreByte _ _ _ | StoreHalf _ _ _ | StoreWord _ _ _ | StoreDouble _ _ _ => False
    | _ => True
    end.

  Lemma interp_action_BC_m K a (b: MetricRiscvMachine) (P: primitive_result (snd a) -> MetricRiscvMachine -> Prop) :
    okp K (snd a) -> interp_action a b P ->
    interp_action a b (fun r b' => P r b' /\ BC K b.(getMachine) b'.(getMachine)).
  Proof.
    intros Hok H. unfold interp_action in *.
    pose proof (interpret_action_BC (Hw := Hw) K (snd a) b.(getMachine) _ Hok H) as H1.
    eapply MinimalMMIO.interpret_action_weaken_post; [| | exact H1]; [intros r m Hm; exact Hm | intros s Hf; exact Hf].
  Qed.

  Lemma okp_nostore K p : nostore p -> okp K p.
  Proof. destruct p; cbn; intros H; try exact I; contradiction. Qed.

  (** ** Queues sans primitive privilégiée ni rangement *)
  Inductive NAPS {A: Type} : M A -> Prop :=
  | NS_ret x : NAPS (free.ret x)
  | NS_act f p (k: primitive_result p -> M A) :
      nonpriv p -> nostore p -> (forall r, NAPS (k r)) -> NAPS (free.act (f, p) k).

  Lemma NAPS_bind {A B} (m: M A) (k: A -> M B) :
    NAPS m -> (forall x, NAPS (k x)) -> NAPS (Bind m k).
  Proof.
    intros Hm Hk. induction Hm as [x | f p k0 Hn Hs Hk0 IH].
    - exact (Hk x).
    - cbn [Bind free.Monad_free]. cbv [free.bind]. cbn.
      apply NS_act; [assumption | assumption |]. intros r. apply IH.
  Qed.

  Lemma NAPS_if {A} (c: bool) (t e: M A) : NAPS t -> NAPS e -> NAPS (if c then t else e).
  Proof. destruct c; auto. Qed.

  Lemma conf_naps {A} (m: M A) : NAPS m ->
    forall K b cs md (PF: A -> MPrivMachine -> Prop) PA PA2,
      mcomp_sat_priv m (mkMPrivMachine b cs md) PF PA ->
      mcomp_sat_priv m (mkMPrivMachine b cs md) (fun r s' => PF r s' /\ PC K (mkMPrivMachine b cs md) s') PA2.
  Proof.
    intros Hm. induction Hm as [x | f p k Hn Hs Hk IH]; intros K b cs md PF PA PA2 H.
    - exact (conj H (PC_refl _ _)).
    - rewrite priv_step_nonpriv in H |- * by exact Hn.
      pose proof (interp_action_BC_m K (f, p) b _ (okp_nostore K p Hs) H) as H1.
      eapply interp_action_weaken_post; [| exact H1].
      intros r b' (Hb' & Hbc).
      eapply sat_weaken; [| intros s' Hf; exact Hf | exact (IH r K b' cs md PF PA PA2 Hb')].
      intros r' s' (Hp & Hpc). refine (conj Hp _).
      exact (PC_trans K (mkMPrivMachine b cs md) (mkMPrivMachine b' cs md) s'
               (conj Hbc (conj eq_refl eq_refl)) Hpc).
  Qed.

  (** ** Lectures de registres, puis un accès aux données permis, puis [NAPS] *)
  Inductive NAPRS (cs: PrivRegs) (md: PrivMode) (regs: Registers) {A: Type} : M A -> Prop :=
  | NRS_ret x : NAPRS cs md regs (free.ret x)
  | NRS_get f x (k: word -> M A) :
      NAPRS cs md regs (k (getReg regs x)) -> NAPRS cs md regs (free.act (f, GetRegister x) k)
  | NRS_leak f e (k: unit -> M A) :
      NAPRS cs md regs (k tt) -> NAPRS cs md regs (free.act (f, LeakEvent e) k)
  | NRS_data f p (k: primitive_result p -> M A) :
      datap p -> data_gate cs md p = Some true -> (forall r, NAPS (k r)) ->
      NAPRS cs md regs (free.act (f, p) k).

  Lemma conf_naprs {A} cs md regs (m: M A) : NAPRS cs md regs m ->
    forall K, (forall p, datap p -> data_gate cs md p = Some true -> okp K p) ->
    forall mach mc (PF: A -> MPrivMachine -> Prop) PA PA2, mach.(RiscvMachine.getRegs) = regs ->
      mcomp_sat_priv m (mkMPrivMachine (mkMetricRiscvMachine mach mc) cs md) PF PA ->
      mcomp_sat_priv m (mkMPrivMachine (mkMetricRiscvMachine mach mc) cs md)
        (fun r s' => PF r s' /\ PC K (mkMPrivMachine (mkMetricRiscvMachine mach mc) cs md) s') PA2.
  Proof.
    induction 1 as [x | f x k Hk IH | f e k Hk IH | f p k Hdp Hg Hk]; intros K Hprot mach mc PF PA PA2 Hr H.
    - exact (conj H (PC_refl _ _)).
    - rewrite priv_step_nonpriv in H |- * by exact I.
      destruct mach as [r0 p0 n0 m0 x0 l0 t0]. cbn in Hr. subst r0.
      cbv [interp_action MinimalMMIO.interpret_action] in H |- *. cbn in H |- *.
      exact (IH K Hprot (mkRiscvMachine regs p0 n0 m0 x0 l0 t0) _ _ _ _ eq_refl H).
    - rewrite priv_step_nonpriv in H |- * by exact I.
      destruct mach as [r0 p0 n0 m0 x0 l0 t0]. cbn in Hr. subst r0.
      cbv [interp_action MinimalMMIO.interpret_action] in H |- *. cbn in H |- *.
      unshelve eapply (IH K Hprot _ _ _ _ _ _ H); reflexivity.
    - rewrite priv_step_gate_ok in H |- * by exact Hg.
      pose proof (interp_action_BC_m K (f, p) _ _ (Hprot p Hdp Hg) H) as H1.
      eapply interp_action_weaken_post; [| exact H1].
      intros r b' (Hb' & Hbc).
      eapply sat_weaken; [| intros s' Hf; exact Hf | exact (conf_naps _ (Hk r) K _ _ _ _ _ _ Hb')].
      intros r' s' (Hp & Hpc). refine (conj Hp _).
      exact (PC_trans K (mkMPrivMachine (mkMetricRiscvMachine mach mc) cs md) (mkMPrivMachine b' cs md) s'
               (conj Hbc (conj eq_refl eq_refl)) Hpc).
  Qed.

  (** ** Sauts et branches alignés : aucun accès aux données, calcul sûr sur la plateforme de base *)
  Inductive NDS {A: Type} : M A -> Prop :=
  | NDS_ret x : NDS (free.ret x)
  | NDS_act f p (k: primitive_result p -> M A) :
      ~ datap p -> nostore p -> (forall r, NDS (k r)) -> NDS (free.act (f, p) k).

  Lemma NDS_bind {A B} (m: M A) (k: A -> M B) :
    NDS m -> (forall x, NDS (k x)) -> NDS (Bind m k).
  Proof.
    intros Hm Hk. induction Hm as [x | f p k0 Hd Hs Hk0 IH].
    - exact (Hk x).
    - cbn [Bind free.Monad_free]. cbv [free.bind]. cbn.
      apply NDS_act; [assumption | assumption |]. intros r. apply IH.
  Qed.

  Lemma NDS_if {A} (c: bool) (t e: M A) : NDS t -> NDS e -> NDS (if c then t else e).
  Proof. destruct c; auto. Qed.

  Lemma conf_nds {A} (m: M A) : NDS m ->
    forall K b cs md (PF: A -> MPrivMachine -> Prop) PA PA2, Safe m b ->
      mcomp_sat_priv m (mkMPrivMachine b cs md) PF PA ->
      mcomp_sat_priv m (mkMPrivMachine b cs md)
        (fun r s' => PF r s' /\ PC K (mkMPrivMachine b cs md) s') PA2.
  Proof.
    intros Hnd. induction Hnd as [x | f p k Hdp Hs Hk IH]; intros K b cs md PF PA PA2 Hsafe H.
    - exact (conj H (PC_refl _ _)).
    - assert (Hnp: nonpriv p).
      { destruct p; try match goal with s: SourceType |- _ => destruct s end;
          first [exact I | exact (Hdp I) | (exfalso; exact Hsafe)]. }
      rewrite priv_step_nonpriv in H |- * by exact Hnp.
      cbv [Safe free.interp] in Hsafe. cbn [free.interp_fix free.interp_body] in Hsafe.
      cbv [interp_action] in Hsafe, H |- *.
      pose proof (interpret_action_and _ _ _ _ Hsafe H) as Hc.
      pose proof (interpret_action_BC (Hw := Hw) K p b.(getMachine) _ (okp_nostore K p Hs) Hc) as H1.
      eapply MinimalMMIO.interpret_action_weaken_post; [| | exact H1];
        [| intros s' Hf; exact Hf].
      intros r mach ((Hs1 & Hs2) & Hbc).
      eapply sat_weaken; [| intros s' Hf; exact Hf | exact (IH r K _ cs md PF PA PA2 Hs1 Hs2)].
      intros r' s' (Hp & Hpc). refine (conj Hp _).
      exact (PC_trans K (mkMPrivMachine b cs md) (mkMPrivMachine (mkMetricRiscvMachine mach (f (getMetrics b))) cs md) s'
               (conj Hbc (conj eq_refl eq_refl)) Hpc).
  Qed.

  (** ** Les queues d'instruction concrètes *)
  Ltac naps :=
    first
      [ apply NS_ret
      | (apply NAPS_if; naps)
      | (apply NAPS_bind; [naps | let x := fresh "x" in intro x; naps])
      | (eapply NS_act; [exact I | exact I | let r := fresh "r" in intro r; naps])
      | (cbv [when]; apply NAPS_if; naps) ].

  Lemma NAPS_exec_end i :
    nonjump i -> nonmem i ->
    NAPS (Bind (Execute.execute (IInstruction i)) (fun _ => endCycleNormal) : M unit).
  Proof.
    intros Hnj Hnm.
    apply NAPS_bind.
    - cbv [Execute.execute]. destruct i; cbv [ExecuteI.execute]; try (exfalso; exact Hnj); try (exfalso; exact Hnm); naps.
    - intros _. naps.
  Qed.

  Lemma NAPS_exec_end_M i :
    NAPS (Bind (Execute.execute (MInstruction i)) (fun _ => endCycleNormal) : M unit).
  Proof.
    apply NAPS_bind.
    - cbv [Execute.execute]. destruct i; cbv [ExecuteM.execute]; naps.
    - intros _. naps.
  Qed.

  Lemma NAPS_tail_I i : nonjump i -> nonmem i -> NAPS (tail_of (IInstruction i)).
  Proof.
    intros Hnj Hnm. unfold tail_of. apply NAPS_bind.
    - cbv [LeakageOfInstr.leakage_of_instr]. destruct i; cbv [LeakageOfInstr.leakage_of_instr_I]; naps.
    - intros le. apply NAPS_bind; [naps | intros _; apply NAPS_exec_end; [exact Hnj | exact Hnm]].
  Qed.

  Lemma NAPS_tail_M i : NAPS (tail_of (MInstruction i)).
  Proof.
    unfold tail_of. apply NAPS_bind.
    - cbv [LeakageOfInstr.leakage_of_instr]. destruct i; cbv [LeakageOfInstr.leakage_of_instr_M]; naps.
    - intros le. apply NAPS_bind; [naps | intros _; apply NAPS_exec_end_M].
  Qed.

  Ltac nds :=
    first
      [ apply NDS_ret
      | (apply NDS_if; nds)
      | (apply NDS_bind; [nds | let x := fresh "x" in intro x; nds])
      | (eapply NDS_act; [exact (fun x => x) | exact I | let r := fresh "r" in intro r; nds])
      | (cbv [when]; apply NDS_if; nds) ].

  Lemma NDS_tail_jump ins : isjump ins -> NDS (tail_of ins).
  Proof.
    intros Hj. unfold tail_of.
    destruct ins as [i | | | | | | | | | ]; try contradiction Hj. destruct i; try contradiction Hj;
      cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_I
           Execute.execute ExecuteI.execute when raiseExceptionWithInfo raiseException];
      nds.
  Qed.

  (** Chargements et rangements permis par la PMP. *)
  Lemma NRS_assoc cs md regs {A B C} (m: M A) (f: A -> M B) (g: B -> M C) :
    NAPRS cs md regs (Bind m (fun x => Bind (f x) g)) -> NAPRS cs md regs (Bind (Bind m f) g).
  Proof. intros H. replace (Bind (Bind m f) g) with (Bind m (fun x => Bind (f x) g)) by exact (eq_sym (free.bind_assoc m f g)). exact H. Qed.
  Lemma NRS_ret' cs md regs {A B} (v: A) (k: A -> M B) : NAPRS cs md regs (k v) -> NAPRS cs md regs (Bind (Return v) k).
  Proof. intros H. exact H. Qed.
  Lemma NRS_get' cs md regs {B} x (k: word -> M B) :
    NAPRS cs md regs (k (getReg regs x)) -> NAPRS cs md regs (Bind (getRegister x) k).
  Proof. intros H. apply NRS_get. exact H. Qed.
  Lemma NRS_leak' cs md regs {B} e (k: unit -> M B) :
    NAPRS cs md regs (k tt) -> NAPRS cs md regs (Bind (leakEvent e) k).
  Proof. intros H. apply NRS_leak. exact H. Qed.
  Lemma NRS_data' cs md regs {B} f p (k: primitive_result p -> M B) :
    datap p -> data_gate cs md p = Some true -> (forall r, NAPS (k r)) ->
    NAPRS cs md regs (Bind (free.act (f, p) free.ret) k).
  Proof. intros Hdp Hg Hk. apply NRS_data; [exact Hdp | exact Hg|]. intros r. exact (Hk r). Qed.

  Ltac nrs1 :=
    lazymatch goal with
    | |- NAPRS _ _ _ (Bind (Bind _ _) _) => apply NRS_assoc
    | |- NAPRS _ _ _ (Bind (Return _) _) => apply NRS_ret'
    | |- NAPRS _ _ _ (Bind (getRegister _) _) => apply NRS_get'
    | |- NAPRS _ _ _ (Bind (leakEvent _) _) => apply NRS_leak'
    end.

  Lemma naprs_tail cs md regs i :
    ~ nonmem i -> mem_gate cs md regs i = true -> NAPRS cs md regs (tail_of (IInstruction i) : M unit).
  Proof.
    intros Hm Hg. destruct i; try (exfalso; exact (Hm I)); unfold tail_of;
      cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_I
           Execute.execute ExecuteI.execute translate DefaultRiscvState
           Machine.loadByte Machine.loadHalf Machine.loadWord Machine.storeByte Machine.storeHalf Machine.storeWord
           MetricMaterialize];
      repeat (nrs1; cbv beta);
      (apply NRS_data'; [ exact I
                        | cbv [mem_gate] in Hg; cbv [data_gate pmp_gate ld_access]; rewrite Hg; reflexivity
                        | let r := fresh "r" in intros r; naps ]).
  Qed.

  (** ** Le préfixe de [run1] (compteur ordinal, fuite, fetch) : équivalence avec la queue *)
  Local Notation mkM := mkMetricRiscvMachine.

  Lemma intro_getPC m mc cs md (postF: word -> MPrivMachine -> Prop) postA :
    postF m.(RiscvMachine.getPc) (mkMPrivMachine (mkM m mc) cs md) ->
    mcomp_sat_priv (getPC : M word) (mkMPrivMachine (mkM m mc) cs md) postF postA.
  Proof.
    intros H.
    change (getPC : M word) with (free.act (id, GetPC) (fun x => free.ret x) : M word).
    rewrite priv_step_nonpriv by exact I.
    destruct m. exact H.
  Qed.

  Lemma intro_leakEvent e m mc cs md (postF: unit -> MPrivMachine -> Prop) postA :
    postF tt (mkMPrivMachine (mkM (RiscvMachine.withLeakageEvent e m) mc) cs md) ->
    mcomp_sat_priv (leakEvent e : M unit) (mkMPrivMachine (mkM m mc) cs md) postF postA.
  Proof.
    intros H.
    change (leakEvent e : M unit) with (free.act (id, LeakEvent e) (fun x => free.ret x) : M unit).
    rewrite priv_step_nonpriv by exact I.
    destruct m. exact H.
  Qed.

  Lemma intro_loadWord_fetch a z m mc cs md (postF: bits (8 * Z.of_nat 4) -> MPrivMachine -> Prop) postA :
    pmp_fetchR cs md (regToZ_unsigned a) = true ->
    isXAddr4 a m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) a 4 = Some z ->
    postF (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z) (mkMPrivMachine (mkM m (addMetricLoads 1 mc)) cs md) ->
    mcomp_sat_priv (Machine.loadWord Fetch a : M _) (mkMPrivMachine (mkM m mc) cs md) postF postA.
  Proof.
    intros Hf Hx Hl H.
    change (Machine.loadWord Fetch a : M _)
      with (free.act (addMetricLoads 1, LoadWord Fetch a) (fun x => free.ret x) : M _).
    rewrite priv_step_gate_ok by exact (fetch_gate_true _ _ _ Hf).
    exact (base_loadWord_fetch a z m mc _ Hx Hl H).
  Qed.

  Lemma run1_pre iset m mc cs md z ins PF PA :
    pmp_fetchR cs md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode iset (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = ins ->
    mcomp_sat_priv (run1 iset : M unit) (mkMPrivMachine (mkM m mc) cs md) PF PA <->
    mcomp_sat_priv (tail_of ins)
      (mkMPrivMachine (mkM (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m)
                           (addMetricLoads 1 mc)) cs md) PF PA.
  Proof.
    intros Hf Hx Hl Hd. destruct m as [regs pc npc mem xa lg tr]. cbv [run1].
    rewrite sat_bind. split.
    - intros H. apply elim_getPC in H. cbn beta in H.
      rewrite sat_bind in H. apply elim_leakEvent in H. cbn beta in H.
      rewrite sat_bind in H.
      eapply (elim_loadWord_fetch _ z) in H; [| exact Hf | exact Hx | exact Hl]. cbn beta in H.
      match type of H with context [decode iset ?x] =>
        assert (Hd': decode iset x = ins) by exact Hd; rewrite Hd' in H end.
      exact H.
    - intros H. apply intro_getPC. cbn beta.
      rewrite sat_bind. apply intro_leakEvent. cbn beta.
      rewrite sat_bind. apply (intro_loadWord_fetch _ z); [exact Hf | exact Hx | exact Hl |]. cbn beta.
      match goal with |- context [decode iset ?x] =>
        assert (Hd': decode iset x = ins) by exact Hd; rewrite Hd' end.
      exact H.
  Qed.

  Lemma PC_prefix K m mc cs md e :
    PC K (mkMPrivMachine (mkM m mc) cs md)
         (mkMPrivMachine (mkM (RiscvMachine.withLeakageEvent e m) (addMetricLoads 1 mc)) cs md).
  Proof. destruct m. exact (PC_refl _ _). Qed.

  (** ** Un pas d'instruction ordinaire conserve [PC] *)

  Lemma step_conf_naps iset m mc cs md z ins K PF PA PA2 :
    NAPS (tail_of ins) ->
    pmp_fetchR cs md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode iset (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = ins ->
    mcomp_sat_priv (run1 iset : M unit) (mkMPrivMachine (mkM m mc) cs md) PF PA ->
    mcomp_sat_priv (run1 iset : M unit) (mkMPrivMachine (mkM m mc) cs md)
      (fun r s' => PF r s' /\ PC K (mkMPrivMachine (mkM m mc) cs md) s') PA2.
  Proof.
    intros Hn Hfet Hx Hl Hd H.
    apply (proj1 (run1_pre iset m mc cs md z ins _ _ Hfet Hx Hl Hd)) in H.
    apply (proj2 (run1_pre iset m mc cs md z ins _ _ Hfet Hx Hl Hd)).
    pose proof (conf_naps _ Hn K _ cs md _ _ PA2 H) as H1.
    eapply sat_weaken; [| intros s' Hf; exact Hf | exact H1].
    intros r s' (Hp & Hpc). refine (conj Hp _).
    exact (PC_trans K _ _ _ (PC_prefix K m mc cs md _) Hpc).
  Qed.

  Lemma step_conf_naprs iset m mc cs md z i K PF PA PA2 :
    ~ nonmem i -> mem_gate cs md m.(RiscvMachine.getRegs) i = true ->
    (forall p, datap p -> data_gate cs md p = Some true -> okp K p) ->
    pmp_fetchR cs md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode iset (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = IInstruction i ->
    mcomp_sat_priv (run1 iset : M unit) (mkMPrivMachine (mkM m mc) cs md) PF PA ->
    mcomp_sat_priv (run1 iset : M unit) (mkMPrivMachine (mkM m mc) cs md)
      (fun r s' => PF r s' /\ PC K (mkMPrivMachine (mkM m mc) cs md) s') PA2.
  Proof.
    intros Hm Hg Hprot Hfet Hx Hl Hd H.
    apply (proj1 (run1_pre iset m mc cs md z _ _ _ Hfet Hx Hl Hd)) in H.
    apply (proj2 (run1_pre iset m mc cs md z _ _ _ Hfet Hx Hl Hd)).
    pose proof (conf_naprs cs md m.(RiscvMachine.getRegs) _ (naprs_tail cs md _ i Hm Hg) K Hprot
                  (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m)
                  (addMetricLoads 1 mc) _ _ PA2 ltac:(destruct m; reflexivity) H) as H1.
    eapply sat_weaken; [| intros s' Hf; exact Hf | exact H1].
    intros r s' (Hp & Hpc). refine (conj Hp _).
    exact (PC_trans K _ _ _ (PC_prefix K m mc cs md _) Hpc).
  Qed.

  Lemma step_conf_nds iset m mc cs md z ins K PF PA PA2 :
    isjump ins -> jump_ok ins m.(RiscvMachine.getRegs) m.(RiscvMachine.getPc) ->
    pmp_fetchR cs md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode iset (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = ins ->
    mcomp_sat_priv (run1 iset : M unit) (mkMPrivMachine (mkM m mc) cs md) PF PA ->
    mcomp_sat_priv (run1 iset : M unit) (mkMPrivMachine (mkM m mc) cs md)
      (fun r s' => PF r s' /\ PC K (mkMPrivMachine (mkM m mc) cs md) s') PA2.
  Proof.
    intros Hj Hok Hfet Hx Hl Hd H.
    apply (proj1 (run1_pre iset m mc cs md z ins _ _ Hfet Hx Hl Hd)) in H.
    apply (proj2 (run1_pre iset m mc cs md z ins _ _ Hfet Hx Hl Hd)).
    pose proof (conf_nds _ (NDS_tail_jump ins Hj) K _ cs md _ _ PA2
                  (Safe_tail_jump ins (RiscvMachine.withLeakageEvent
                     (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m) (addMetricLoads 1 mc) Hj
                     ltac:(destruct m; exact Hok)) H) as H1.
    eapply sat_weaken; [| intros s' Hf; exact Hf | exact H1].
    intros r s' (Hp & Hpc). refine (conj Hp _).
    exact (PC_trans K _ _ _ (PC_prefix K m mc cs md _) Hpc).
  Qed.
End KernelConf2.
