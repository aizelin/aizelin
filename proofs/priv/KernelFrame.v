(** * B2 : lemme de cadre — la sûreté sur la mémoire restreinte se transporte à la mémoire complète.

    Si un calcul est sûr depuis une machine [b] et atteint des états de [b'], alors il est sûr depuis la machine
    [extm m2 b] (la même, avec le cadre [m2] ajouté à la mémoire) et atteint les [extm m2 b'].  Il faut que le
    cadre ne recoupe pas le domaine restreint (ici : [m2] est vide sur [S] et le domaine de [b] est dans [S]) et
    qu'il ne contienne aucune adresse de périphérique d'une fenêtre alignée (sinon un accès de périphérique de la
    machine restreinte deviendrait un accès mémoire). *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Map.Properties.
Require Import coqutil.Map.Memory coqutil.Word.LittleEndianList.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Spec.Primitives.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import processor.PrivPlatform.
Require Import processor.KernelEmbedS.

Local Open Scope Z_scope.

Section Frame.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.

  Definition extm (m2: Mem) (b: RiscvMachine) : RiscvMachine := withMem (map.putmany m2 (getMem b)) b.

  (** Hypothèses sur le cadre : vide sur [S], et vide sur toute fenêtre de périphérique alignée. *)
  Definition Fr (S: word -> Prop) (m2: Mem) : Prop :=
    (forall k, S k -> map.get m2 k = None) /\
    (forall a n, isMMIOAddr a -> isMMIOAligned n a -> forall i, (i < n)%nat ->
       map.get m2 (Zmod.add a (bits.of_Z width (Z.of_nat i))) = None).

  Lemma getXAddrs_ext m2 b : getXAddrs (extm m2 b) = getXAddrs b. Proof. destruct b; reflexivity. Qed.
  Lemma getMem_ext m2 b : getMem (extm m2 b) = map.putmany m2 (getMem b). Proof. destruct b; reflexivity. Qed.
  Lemma ext_wr m2 r b : withRegs r (extm m2 b) = extm m2 (withRegs r b). Proof. destruct b; reflexivity. Qed.
  Lemma ext_wnp m2 p b : withNextPc p (extm m2 b) = extm m2 (withNextPc p b). Proof. destruct b; reflexivity. Qed.
  Lemma ext_wle m2 e b : withLeakageEvent e (extm m2 b) = extm m2 (withLeakageEvent e b). Proof. destruct b; reflexivity. Qed.
  Lemma ext_wl m2 i b : withLogItem i (extm m2 b) = extm m2 (withLogItem i b). Proof. destruct b; reflexivity. Qed.
  Lemma ext_upc m2 b : updatePc (extm m2 b) = extm m2 (updatePc b). Proof. destruct b; reflexivity. Qed.
  Lemma ext_store m2 xa m b :
    withXAddrs xa (withMem (map.putmany m2 m) (extm m2 b)) = extm m2 (withXAddrs xa (withMem m b)).
  Proof. destruct b; reflexivity. Qed.
  Lemma ext_wx m2 xa b : withXAddrs xa (extm m2 b) = extm m2 (withXAddrs xa b). Proof. destruct b; reflexivity. Qed.

  (** Un chargement qui réussit dans la mémoire restreinte réussit dans la mémoire étendue. *)
  Lemma load_bytes_ext m2 n (mR: Mem) a v :
    Memory.load_bytes n mR a = Some v -> Memory.load_bytes n (map.putmany m2 mR) a = Some v.
  Proof.
    cbv [Memory.load_Z Map.Memory.load_Z].
    destruct (Map.Memory.load_bytes mR a n) as [bs|] eqn:E; [|discriminate].
    intros H. rewrite (Map.Memory.load_bytes_putmany_right m2 mR n a bs E). exact H.
  Qed.

  (** Un chargement qui échoue sur un accès de périphérique aligné échoue aussi dans la mémoire étendue. *)
  Lemma cload_bytes_ext_none m2 n (mR: Mem) a :
    Map.Memory.load_bytes mR a n = None ->
    (forall i, (i < n)%nat -> map.get m2 (Zmod.add a (bits.of_Z width (Z.of_nat i))) = None) ->
    Map.Memory.load_bytes (map.putmany m2 mR) a n = None.
  Proof.
    intros E Hm2.
    destruct (Map.Memory.load_bytes (map.putmany m2 mR) a n) as [bs2|] eqn:E2; [|reflexivity].
    exfalso. destruct (Map.Memory.load_bytes_None _ _ _ E) as (i & Hi & Hn).
    pose proof (Map.Memory.nth_error_load_bytes _ _ _ _ E2 i Hi) as Hb.
    pose proof (Map.Memory.length_load_bytes _ _ _ _ E2) as Hl.
    rewrite map.get_putmany_dec, Hn, (Hm2 i Hi) in Hb.
    destruct (nth_error bs2 i) as [x|] eqn:En.
    - discriminate.
    - apply nth_error_None in En. lia.
  Qed.

  Lemma store_ext S m2 n c a v (b: RiscvMachine) (post: RiscvMachine -> Prop) :
    Fr S m2 -> store n c a v b post ->
    store n c a v (extm m2 b) (fun b'' => exists b', post b' /\ b'' = extm m2 b').
  Proof.
    intros (_ & Hm) H. cbv [store nonmem_store] in H |- *. rewrite getMem_ext, getXAddrs_ext.
    destruct (Memory.store_bytes n (getMem b) a v) as [m|] eqn:E.
    - cbv [Memory.store_bytes Memory.store_Z Map.Memory.store_Z Map.Memory.store_bytes] in E |- *.
      rewrite length_le_split in E |- *.
      destruct (Map.Memory.load_bytes (getMem b) a n) as [bs|] eqn:E2; [|discriminate].
      injection E as <-.
      rewrite (Map.Memory.load_bytes_putmany_right m2 (getMem b) n a bs E2).
      exists (withXAddrs (invalidateWrittenXAddrs n a (getXAddrs b)) (withMem (Map.Memory.unchecked_store_bytes (getMem b) a (le_split n (Zmod.unsigned v))) b)).
      split; [exact H|].
      rewrite <- ext_store. cbv [Map.Memory.unchecked_store_bytes]. rewrite map.putmany_assoc. reflexivity.
    - destruct H as (A & B & C).
      assert (E3 : Memory.store_bytes n (map.putmany m2 (getMem b)) a v = None).
      { cbv [Memory.store_bytes Memory.store_Z Map.Memory.store_Z Map.Memory.store_bytes] in E |- *.
        rewrite length_le_split in E |- *.
        destruct (Map.Memory.load_bytes (getMem b) a n) as [bs|] eqn:E2; [discriminate|].
        rewrite (cload_bytes_ext_none m2 n (getMem b) a E2 (Hm a n A B)). reflexivity. }
      rewrite E3. refine (conj A (conj B _)).
      exists (withXAddrs (invalidateWrittenXAddrs n a (getXAddrs b)) (withLogItem (mmioStoreEvent a v) b)).
      split; [exact C|]. rewrite ext_wl, ext_wx. reflexivity.
  Qed.

  Lemma getRegs_ext m2 b : getRegs (extm m2 b) = getRegs b. Proof. destruct b; reflexivity. Qed.
  Lemma getPc_ext m2 b : getPc (extm m2 b) = getPc b. Proof. destruct b; reflexivity. Qed.
  Lemma getNextPc_ext m2 b : getNextPc (extm m2 b) = getNextPc b. Proof. destruct b; reflexivity. Qed.
  Lemma getLog_ext m2 b : getLog (extm m2 b) = getLog b. Proof. destruct b; reflexivity. Qed.

  Lemma riscv_load_bytes_ext_none m2 n (mR: Mem) a :
    Memory.load_bytes n mR a = None ->
    (forall i, (i < n)%nat -> map.get m2 (Zmod.add a (bits.of_Z width (Z.of_nat i))) = None) ->
    Memory.load_bytes n (map.putmany m2 mR) a = None.
  Proof.
    cbv [Memory.load_Z Map.Memory.load_Z]. intros E Hm2.
    destruct (Map.Memory.load_bytes mR a n) as [bs|] eqn:E1; [discriminate|].
    rewrite (cload_bytes_ext_none m2 n mR a E1 Hm2). reflexivity.
  Qed.

  Lemma load_ext S m2 n c a (b: RiscvMachine) (post: bits (8 * Z.of_nat n) -> RiscvMachine -> Prop) :
    Fr S m2 ->
    ((c = Fetch -> isXAddr4 a b.(getXAddrs)) /\
       (match Memory.load_bytes n b.(getMem) a with Some v => post v b | None => nonmem_load n c a b post end)) ->
    ((c = Fetch -> isXAddr4 a (extm m2 b).(getXAddrs)) /\
       (match Memory.load_bytes n (extm m2 b).(getMem) a with
        | Some v => (fun v b'' => exists b', post v b' /\ b'' = extm m2 b') v (extm m2 b)
        | None => nonmem_load n c a (extm m2 b) (fun v b'' => exists b', post v b' /\ b'' = extm m2 b') end)).
  Proof.
    intros (_ & Hm) (H1 & H2). rewrite getXAddrs_ext, getMem_ext. split; [exact H1|].
    destruct (Memory.load_bytes n (getMem b) a) as [v|] eqn:E.
    - rewrite (load_bytes_ext m2 n _ a v E). exists b. split; [exact H2|reflexivity].
    - cbv [nonmem_load] in H2 |- *. destruct H2 as (A & B & (v0 & Hv0) & D).
      rewrite (riscv_load_bytes_ext_none m2 n _ a E (Hm a n A B)).
      rewrite getLog_ext.
      refine (conj A (conj B (conj (ex_intro _ v0 Hv0) _))).
      intros v Hv. exists (withLogItem (mmioLoadEvent a v) b). split; [exact (D v Hv)|].
      rewrite ext_wl. reflexivity.
  Qed.

  Lemma interpret_action_frame S m2 a b postF :
    Fr S m2 -> interpret_action a b postF (fun _ => False) ->
    interpret_action a (extm m2 b) (fun r b'' => exists b', postF r b' /\ b'' = extm m2 b') (fun _ => False).
  Proof.
    intros Hf H.
    destruct a; cbn [interpret_action] in H |- *;
      first
        [ exact (load_ext S m2 _ _ _ b _ Hf H)
        | exact (store_ext S m2 _ _ _ _ b _ Hf H)
        | (refine (ex_intro _ _ (conj H _)); rewrite ?getRegs_ext, ?getPc_ext, ?ext_wr, ?ext_wnp, ?ext_wle, ?ext_upc; reflexivity)
        | (exists b; split; [(rewrite ?getRegs_ext, ?getPc_ext; exact H)|reflexivity])
        | exact H ].
  Qed.

  Definition extP (m2: Mem) (s: PrivMachine) : PrivMachine := mkPrivMachine (extm m2 (pbase s)) (pcsrs s) (pmode s).

  Lemma interpret_priv_frame S m2 a (b: RiscvMachine) cs md
        (PF: primitive_result a -> PrivMachine -> Prop) :
    Fr S m2 -> dom_in S b ->
    interpret_priv a (mkPrivMachine b cs md) PF (fun _ => False) ->
    interpret_priv a (mkPrivMachine (extm m2 b) cs md)
      (fun r s'' => exists s', PF r s' /\ s'' = extP m2 s' /\ dom_in S (pbase s')) (fun _ => False).
  Proof.
    intros Hf Hd H.
    destruct a; cbn [interpret_priv pcsrs pmode pbase] in H |- *;
      try first
        [ (destruct H as [_ []])
        | (destruct (regs_get cs _) as [v|]; [|contradiction];
           refine (ex_intro _ _ (conj H (conj _ Hd))); reflexivity)
        | (destruct (regs_set cs _ _) as [r|]; [|contradiction];
           refine (ex_intro _ _ (conj H (conj _ Hd))); reflexivity)
        | (refine (ex_intro _ _ (conj H (conj _ Hd))); reflexivity)
        | (destruct (pmp_gate _ cs md _ _ _) eqn:Eg; [|contradiction];
           pose proof (interpret_action_dom S _ b _ Hd H) as H';
           pose proof (interpret_action_frame S m2 _ b _ Hf H') as H'';
           eapply interpret_action_weaken_post; [| intros ? Hfalse; exact (False_rect _ Hfalse) | exact H''];
           intros r b'' (b' & (A & B) & ->);
           refine (ex_intro _ _ (conj A (conj _ B))); reflexivity)
        | (pose proof (interpret_action_dom S _ b _ Hd H) as H';
           pose proof (interpret_action_frame S m2 _ b _ Hf H') as H'';
           eapply interpret_action_weaken_post; [| intros ? Hfalse; exact (False_rect _ Hfalse) | exact H''];
           intros r b'' (b' & (A & B) & ->);
           refine (ex_intro _ _ (conj A (conj _ B))); reflexivity) ].
  Qed.
End Frame.

Require Import riscv.Utility.runsToNonDet.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import processor.KernelRT.

Section FrameMetric.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).

  Definition extMP (m2: Mem) (s: MPrivMachine) : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (extm m2 (getMachine (mpbase s))) (getMetrics (mpbase s))) (mpcsrs s) (mpmode s).

  Lemma mcomp_sat_priv_frame {A} (m: M A) S m2 :
    forall (s: MPrivMachine) (PF: A -> MPrivMachine -> Prop),
    Fr S m2 -> dom_in S (getMachine (mpbase s)) ->
    mcomp_sat_priv m s PF (fun _ => False) ->
    mcomp_sat_priv m (extMP m2 s)
      (fun r s'' => exists s', PF r s' /\ s'' = extMP m2 s' /\ dom_in S (getMachine (mpbase s'))) (fun _ => False).
  Proof.
    induction m as [a k IH | x]; intros s PF Hf Hd H.
    - cbv [mcomp_sat_priv free.interpret] in H |- *.
      cbn [free.interpret_fix free.interpret_body] in H |- *.
      cbv [interp_action_priv] in H |- *.
      cbn [mpbase mpcsrs mpmode getMachine getMetrics] in H |- *.
      cbv [extMP]. cbn [mpbase mpcsrs mpmode getMachine getMetrics].
      eapply (interpret_priv_weaken_post _ _ _ _ _); [| | exact (interpret_priv_frame S m2 _ _ _ _ _ Hf Hd H)].
      + intros r p (s0 & Hs0 & -> & Hd0).
        cbv [rewrap]. cbn [pbase pcsrs pmode getMachine getMetrics].
        exact (IH r (rewrap a s s0) _ Hf Hd0 Hs0).
      + intros p Hp. exact Hp.
    - exists s. split; [exact H|]. split; [reflexivity|exact Hd].
  Qed.

  (** Lemme de cadre pour [RT] : la sûreté depuis la mémoire restreinte se transporte à la mémoire étendue. *)
  Lemma RT_frame S m2 (Q: MPrivMachine -> Prop) (s: MPrivMachine) :
    Fr S m2 -> dom_in S (getMachine (mpbase s)) -> RT s Q ->
    RT (extMP m2 s) (fun s'' => exists s', Q s' /\ s'' = extMP m2 s').
  Proof.
    intros Hf Hd H. unfold RT in H. revert Hd.
    induction H as [s0 P0 Hq | s0 P0 midset Hs Hm IH]; intros Hd.
    - apply RT_done. exists s0. split; [exact Hq|reflexivity].
    - destruct Hs as [Hmd Hs]. apply RT_step; [exact Hmd|].
      pose proof (mcomp_sat_priv_frame (run1 RV32IM : M unit) S m2 s0 (fun _ => midset) Hf Hd Hs) as F.
      eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [| | exact F].
      + intros r s'' (s' & Hs' & -> & Hd'). exact (IH s' Hs' Hd').
      + intros s' Hfalse. exact Hfalse.
  Qed.
End FrameMetric.
