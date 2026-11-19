(** * T8 (point (c) d'EcallLink) : déterminisme de la machine réelle le long de [run1], sans MMIO

    Complète [T8Real.v] (restriction de [ia] à la machine réelle) par [T8LinkDet.v] / [T8LinkDetM.v] (déterminisme des
    primitives).  Là où [run_restriction] dit « la postcondition tient sur un état en relation », ce fichier dit « il existe
    UN SEUL résultat et UN SEUL état d'arrivée de la machine réelle (au sens de [det_run]) et il est en relation avec l'état
    réduit atteint ».

    DÉMONTRÉ.
    - [detp] : chacune des six primitives de [ia], sous [Rm] et [Grd], est déterministe sur la machine réelle ([DetAct]) et
      son résultat est en relation avec celui de [ia] ;
    - [det_run_restriction] : tout calcul qui réussit dans [ia] avec ses gardes est déterministe sur la machine réelle ;
    - [det_cycle] : un cycle ([execute i] puis [endCycleNormal]) ; [det_run1] : le cycle complet de [run1].
    Hypothèses de [run1_restriction] inchangées : instruction entière décodée, mot lu au [pc] en mémoire, adresse exécutable,
    programme de fuite qui ne lit que des registres, pas réduit [stepG].  « Pas d'accès MMIO » se lit dans les gardes : tous
    les octets lus ou écrits sont dans la mémoire à cartes de la machine ([Dom], mot de [pc]). *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.Memory coqutil.Map.OfListWord.
Require Import coqutil.Word.LittleEndianList coqutil.Word.Bitwidth coqutil.Byte.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Spec.VirtualMemory riscv.Spec.LeakageOfInstr riscv.Platform.Run.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8LinkDet t8.T8LinkDetM.
Import ListNotations.
Local Open Scope Z_scope.

Section DetR.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation RM := (@RiscvMachine 32 Regs Mem _).

  Lemma detp_getreg Dom r s (b: RM) P :
    Rm Dom s b -> 0 <= r < 32 -> ia (GetRegister r) s P ->
    exists r1 s1 b1, DetAct (fun a s => interpret_action a s) (GetRegister r) b r1 b1 /\ Rm Dom s1 b1 /\ P r1 s1.
  Proof.
    intros R G H. exists (MinimalMMIO.getReg (getRegs b) r), s, b. split; [apply det_getreg|]. split; [exact R|].
    destruct R as (R1 & _). specialize (R1 _ G). cbn [ia] in H. rewrite R1 in H. exact H.
  Qed.

  Lemma detp_setreg Dom r v s (b: RM) P :
    Rm Dom s b -> 0 <= r < 32 -> ia (SetRegister r v) s P ->
    exists r1 s1 b1, DetAct (fun a s => interpret_action a s) (SetRegister r v) b r1 b1 /\ Rm Dom s1 b1 /\ P r1 s1.
  Proof.
    intros R G H. eexists. eexists. eexists. split; [apply det_setreg|]. split; [eapply rm_setr; [exact R | exact G]|]. exact H.
  Qed.

  Lemma detp_getpc Dom s (b: RM) P :
    Rm Dom s b -> ia GetPC s P ->
    exists r1 s1 b1, DetAct (fun a s => interpret_action a s) GetPC b r1 b1 /\ Rm Dom s1 b1 /\ P r1 s1.
  Proof.
    intros R H. exists (getPc b), s, b. split; [apply det_getpc|]. split; [exact R|].
    destruct R as (_ & R2 & _). cbn [ia] in H. rewrite R2 in H. exact H.
  Qed.

  Lemma detp_setpc Dom v s (b: RM) P :
    Rm Dom s b -> ia (SetPC v) s P ->
    exists r1 s1 b1, DetAct (fun a s => interpret_action a s) (SetPC v) b r1 b1 /\ Rm Dom s1 b1 /\ P r1 s1.
  Proof.
    intros R H. destruct b as [bregs bpc bnpc bmem bxa blog btr].
    destruct R as (R1 & R2 & R3 & R4 & R5). cbn [getRegs getPc getNextPc getMem] in R1, R2, R3, R4, R5.
    eexists. eexists. eexists. split; [apply det_setpc|]. split; [|exact H].
    unfold Rm. cbn [getRegs getPc getNextPc getMem withNextPc].
    refine (conj R1 (conj R2 (conj eq_refl (conj R4 R5)))).
  Qed.

  Lemma detp_loadbyte Dom c x s (b: RM) P :
    Rm Dom s b -> c = Execute -> Dom x -> ia (LoadByte c x) s P ->
    exists r1 s1 b1, DetAct (fun a s => interpret_action a s) (LoadByte c x) b r1 b1 /\ Rm Dom s1 b1 /\ P r1 s1.
  Proof.
    intros R Hc Hd H. subst c.
    destruct b as [bregs bpc bnpc bmem bxa blog btr].
    pose proof R as R0. destruct R as (R1 & R2 & R3 & R4 & R5). cbn [getRegs getPc getNextPc getMem] in R1, R2, R3, R4, R5.
    destruct (R5 x Hd) as (y & Hy).
    assert (HL: load_Z bmem x 1 = Some (byte.unsigned y)).
    { unfold load_Z, coqutil.Map.Memory.load_bytes, footprint. cbn.
      change (x + Zmod.of_Z 4294967296 0)%Zmod with (x + 0)%Zmod. rewrite Zmod.add_0_r. assert (Hy2: @map.get (Zmod 4294967296) byte Mem bmem x = Some y) by exact Hy. rewrite Hy2. rewrite le_combine_1. reflexivity. }
    eexists. eexists. eexists. split.
    - eapply det_loadbyte; [intros HH; discriminate HH|].
      cbn [getMem]. rewrite HL. reflexivity.
    - split; [exact R0|].
      cbn [ia] in H. pose proof (R4 x) as R4x. rewrite Hy in R4x. rewrite R4x in H. exact H.
  Qed.

  Lemma detp_storeword Dom c x v s (b: RM) P :
    Rm Dom s b -> c = Execute -> (forall i, (i < 4)%nat -> Dom (Zmod.add x (bits.of_Z 32 (Z.of_nat i)))) ->
    ia (StoreWord c x v) s P ->
    exists r1 s1 b1, DetAct (fun a s => interpret_action a s) (StoreWord c x v) b r1 b1 /\ Rm Dom s1 b1 /\ P r1 s1.
  Proof.
    intros R Hc Hd H. subst c.
    destruct b as [bregs bpc bnpc bmem bxa blog btr].
    destruct R as (R1 & R2 & R3 & R4 & R5). cbn [getRegs getPc getNextPc getMem] in R1, R2, R3, R4, R5.
    set (M' := map.putmany bmem (map.of_list_word_at x (le_split 4 (Zmod.unsigned v)))).
    assert (HLB: exists bs, coqutil.Map.Memory.load_bytes bmem x (length (le_split 4 (Zmod.unsigned v))) = Some bs).
    { rewrite length_le_split. apply coqutil.Map.Memory.load_bytes_all.
      intros i Hi. exact (R5 _ (Hd i Hi)). }
    destruct HLB as (bs & HLB).
    assert (HS: riscv.Platform.Memory.store_bytes 4 bmem x v = Some M').
    { unfold riscv.Platform.Memory.store_bytes, store_Z, coqutil.Map.Memory.store_bytes.
      match goal with |- context [coqutil.Map.Memory.load_bytes ?m ?a ?n] => assert (E: coqutil.Map.Memory.load_bytes m a n = Some bs) by exact HLB; rewrite E end. reflexivity. }
    eexists. exists (storew s x v). eexists. split.
    - eapply det_storeword. cbn [getMem]. exact HS.
    - split; [|exact H].
      unfold Rm. cbn [getRegs getPc getNextPc getMem withXAddrs withMem].
      refine (conj _ (conj _ (conj _ (conj _ _)))).
      + intros r Hr. rewrite getr_storew by (unfold MB; lia). exact (R1 r Hr).
      + rewrite pc_storew. exact R2.
      + rewrite npc_storew. exact R3.
      + exact (store_rel bmem s x v R4).
      + intros a Ha. destruct (R5 a Ha) as (y & Hy). subst M'. rewrite map.get_putmany_dec.
        destruct (map.get (map.of_list_word_at x (le_split 4 (Zmod.unsigned v))) a); [eexists; reflexivity | eexists; exact Hy].
  Qed.

  Lemma detp Dom (a: @riscv_primitive 32 _) s (b: RM) P :
    Rm Dom s b -> Grd Dom a -> ia a s P ->
    exists r1 s1 b1, DetAct (fun a s => interpret_action a s) a b r1 b1 /\ Rm Dom s1 b1 /\ P r1 s1.
  Proof.
    intros R G H. destruct a; try (cbn [ia] in H; contradiction); cbn [Grd] in G.
    - eapply detp_getreg; eauto.
    - eapply detp_setreg; eauto.
    - eapply detp_loadbyte; eauto; apply G.
    - eapply detp_storeword; eauto; apply G.
    - eapply detp_getpc; eauto.
    - eapply detp_setpc; eauto.
  Qed.

  Theorem det_run_restriction Dom T (m: free.free (@riscv_primitive 32 _) (@primitive_result 32 _) T) :
    forall s (b: RM) P, Rm Dom s b -> free.interp (iaG Dom) m s P ->
    exists r s' b', det_run (fun a s => interpret_action a s) m b r b' /\ Rm Dom s' b' /\ P r s'.
  Proof.
    induction m as [a k IH | x]; intros s b P R Hi.
    - rewrite free.interp_act in Hi. destruct Hi as (G & H).
      destruct (detp Dom a s b _ R G H) as (r1 & s1 & b1 & Hd & R1 & HP).
      destruct (IH r1 s1 b1 P R1 HP) as (r & s' & b' & Hr & R' & HP').
      exists r, s', b'. split; [|split; assumption]. cbn [det_run]. exists r1, b1. split; assumption.
    - rewrite free.interp_ret in Hi. exists x, s, b. cbn [det_run]. split; [split; reflexivity | split; [exact R | exact Hi]].
  Qed.

  (** Fin de cycle : l'état réduit [fin s1] est en relation [Rc] avec la machine après [updatePc]. *)
  Lemma rc_fin Dom s1 (b1: RM) : Rm Dom s1 b1 -> Rc Dom (fin s1) (MinimalMMIO.updatePc b1).
  Proof.
    intros R1. destruct b1 as [bregs bpc bnpc bmem bxa blog btr].
    destruct R1 as (R1 & R2 & R3 & R4 & R5). cbn [getRegs getPc getNextPc getMem] in R1, R2, R3, R4, R5.
    unfold Rc, Rm. unfold MinimalMMIO.updatePc. cbn [getRegs getPc getNextPc getMem withPc withNextPc start fin regs pc npc].
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    - intros r Hr. exact (R1 r Hr).
    - exact R3.
    - rewrite R3. reflexivity.
    - intros a. exact (R4 a).
    - exact R5.
  Qed.

  (** Un cycle : [execute i] puis [endCycleNormal] est déterministe sur la machine réelle. *)
  Theorem det_cycle Dom i s (b: RM) P :
    Rc Dom s b -> stepG Dom i s P ->
    exists b', det_run (fun a s => interpret_action a s)
      (free.bind (@ExecuteI.execute M W _ _ _ _ i) (fun _ => (Machine.endCycleNormal : M unit))) b tt b' /\
      exists s', Rc Dom s' b' /\ P s'.
  Proof.
    intros R H.
    destruct (det_run_restriction Dom _ _ (start s) b _ R H) as (r & s1 & b1 & Hd & R1 & HP).
    exists (MinimalMMIO.updatePc b1). split.
    - apply det_run_bind. exists r, b1. split; [exact Hd|].
      cbn [Machine.endCycleNormal det_run].
      exists tt, (MinimalMMIO.updatePc b1). split; [apply det_endcycle | split; reflexivity].
    - exists (fin s1). split; [apply rc_fin; exact R1 | exact HP].
  Qed.

  Lemma xa_leak e (b: RM) : getXAddrs (withLeakageEvent e b) = getXAddrs b.
  Proof. destruct b; reflexivity. Qed.
  Lemma mem_leak e (b: RM) : getMem (withLeakageEvent e b) = getMem b.
  Proof. destruct b; reflexivity. Qed.

  (** Le cycle complet de [run1] : mêmes hypothèses que [T8Real.run1_restriction]. *)
  Theorem det_run1 Dom i (w: W) s (b: RM) P :
    Rc Dom s b ->
    decode RV32IM (Zmod.unsigned w) = IInstruction i ->
    coqutil.Map.Memory.load_Z (getMem b) (getPc b) 4 = Some (Zmod.unsigned w) ->
    isXAddr4 (getPc b) (getXAddrs b) ->
    free.interp (iaG Dom) (leakage_of_instr (Machine.getRegister : Z -> M W) (IInstruction i)) (start s) (fun _ s1 => s1 = start s) ->
    stepG Dom i s P ->
    exists b', det_run (fun a s => interpret_action a s) (riscv.Platform.Run.run1 RV32IM : M unit) b tt b' /\
      exists s', Rc Dom s' b' /\ P s'.
  Proof.
    intros R Hdec HL HX Hleak Hstep.
    set (b0 := withLeakageEvent (Some (fetchInstr (getPc b))) b).
    destruct (det_run_restriction Dom _ _ (start s) b0 _ (Rm_leak Dom (start s) b _ R) Hleak) as (ev & s1 & b1 & Hdl & R1 & ->).
    destruct (det_cycle Dom i s (withLeakageEvent ev b1) P (Rm_leak Dom (start s) b1 ev R1) Hstep) as (b' & Hdc & s' & Rc' & HP).
    exists b'. split.
    - unfold riscv.Platform.Run.run1. cbn [det_run free.bind].
      exists (getPc b), b. split; [apply det_getpc|].
      exists tt, b0. split; [apply det_leak|].
      exists w, b0. split.
      + apply det_loadword; [intros _; unfold b0; rewrite xa_leak; exact HX|].
        unfold b0. rewrite mem_leak. rewrite HL. cbn. rewrite Zmod.of_Z_unsigned. reflexivity.
      + cbn [free.bind]. cbv beta zeta. rewrite Hdec. apply det_run_bind. exists ev, b1. split; [exact Hdl|].
        cbn [det_run free.bind]. exists tt, (withLeakageEvent ev b1). split; [apply det_leak|].
        exact Hdc.
    - exists s'. split; assumption.
  Qed.

  (** Toute postcondition atteinte par [interpret run1] est celle de l'unique résultat. *)
  Corollary run1_interpret_unique Dom i (w: W) s (b: RM) P :
    Rc Dom s b ->
    decode RV32IM (Zmod.unsigned w) = IInstruction i ->
    coqutil.Map.Memory.load_Z (getMem b) (getPc b) 4 = Some (Zmod.unsigned w) ->
    isXAddr4 (getPc b) (getXAddrs b) ->
    free.interp (iaG Dom) (leakage_of_instr (Machine.getRegister : Z -> M W) (IInstruction i)) (start s) (fun _ s1 => s1 = start s) ->
    stepG Dom i s P ->
    exists b', (forall postF postA, free.interpret (fun a s => interpret_action a s) (riscv.Platform.Run.run1 RV32IM : M unit) b postF postA <-> postF tt b') /\
      exists s', Rc Dom s' b' /\ P s'.
  Proof.
    intros R Hdec HL HX Hleak Hstep.
    destruct (det_run1 Dom i w s b P R Hdec HL HX Hleak Hstep) as (b' & Hd & Hs).
    exists b'. split; [|exact Hs].
    intros postF postA. exact (det_interpret _ _ b tt b' Hd postF postA).
  Qed.
End DetR.

Print Assumptions det_run_restriction.
Print Assumptions det_cycle.
Print Assumptions det_run1.
Print Assumptions run1_interpret_unique.
