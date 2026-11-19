(** * Décodage puis exécution de FENCE, FENCE.TSO et FENCE.I : [InvM] conservé (engendré par scripts/sail-gen-decexec.py C)

    [InvM_decexec_FENCE], [InvM_decexec_FENCE_TSO], [InvM_decexec_FENCEI] et [InvM_decexec_fence] pour la disjonction [fam_fence w] : pour tout mot [w] de la famille,
    [encdec_backwards] puis [execute] du modèle Sail, sous [runB] (la barrière est sans effet sur l'état, comme dans la spécification : [SailFence]), et
    [decode RV32IM] puis [exec_free] de la spécification réussissent sans changer l'état, les états finaux sont en relation ([rel]) et [InvM] est conservé.
    Aucune autre hypothèse que [InvM] et [rel].

    Ce n'est pas un pas complet : ni fetch, ni avance du PC et retrait ne sont dans l'énoncé.

    [fam_fence_spec] : tout mot de [fam_fence] est décodé par la spécification en [Fence] ou [Fence_i].  [wit_fence_<I>] : un mot concret de la famille décodé en
    l'instruction attendue.  Réciproque non démontrée : un mot que la spécification décode en [Fence] ou [Fence_i] est dans [fam_fence].

    Axiomes : ceux de [SailFence] (aucun hors [functional_extensionality_dep]). *)

From Stdlib Require Import ZArith List Lia.
From SailStdpp Require Import Base.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Spec.Decode riscv.Spec.Execute.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv
  Aizelin.Sail.SailDecode Aizelin.Sail.SailDecodeZLemmas Aizelin.Sail.SailFence Aizelin.Sail.SailDecFence Aizelin.Sail.SailFullFence
  Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs.
Import Defs.
Local Open Scope Z_scope.

Definition fam_fence (w: mword 32) : Prop :=
  (known w 0x707F 0xF /\ eq_vec w (Ox"8330000F" : mword 32) = false) \/ known w 0xFFFFFFFF 0x8330000F \/ known w 0x707F 0x100F.

Definition spec_fence_inst (i: Instruction) : Prop :=
  match i with IInstruction (Fence _ _) | IInstruction Fence_i => True | _ => False end.

Lemma known_tso (w: mword 32) : known w 0xFFFFFFFF 0x8330000F -> knownz (uint w) 0x707F 0xF.
Proof.
  intros Hk.
  assert (Hu : uint w = 0x8330000F).
  { pose proof (uint_range32 w) as B. unfold known in Hk. rewrite <- Hk.
    change 0xFFFFFFFF with (Z.ones 32). rewrite Z.land_ones by lia. symmetry. apply Z.mod_small. lia. }
  unfold knownz. rewrite Hu. vm_compute. reflexivity.
Qed.

Section C.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation rel := (@rel Mem Registers).

  Theorem InvM_decexec_FENCE (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x707F 0xF -> eq_vec w (Ox"8330000F" : mword 32) = false ->
    InvM st (mpcsrs s) -> rel st s ->
    exists st' s', runB (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk Hne HI Hrel. exists st, s. refine (conj _ (conj _ (conj Hrel HI))).
    - rewrite runB_bind, (run_runB _ _ _ (dec_FENCE w st Hk Hne)). cbv iota beta. rewrite execute_FENCE_dispatch. apply runB_execute_FENCE.
    - rewrite (rdec_FENCE (uint w) Hk). reflexivity.
  Qed.

  Theorem InvM_decexec_FENCE_TSO (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0xFFFFFFFF 0x8330000F ->
    InvM st (mpcsrs s) -> rel st s ->
    exists st' s', runB (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel. exists st, s. refine (conj _ (conj _ (conj Hrel HI))).
    - rewrite runB_bind, (run_runB _ _ _ (dec_FENCE_TSO w st Hk)). cbv iota beta. rewrite execute_FENCE_TSO_dispatch. apply runB_execute_FENCE_TSO.
    - rewrite (rdec_FENCE (uint w) (known_tso w Hk)). reflexivity.
  Qed.

  Theorem InvM_decexec_FENCEI (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x707F 0x100F ->
    InvM st (mpcsrs s) -> rel st s ->
    exists st' s', runB (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel. exists st, s. refine (conj _ (conj _ (conj Hrel HI))).
    - rewrite runB_bind, (run_runB _ _ _ (dec_FENCEI w st Hk)). cbv iota beta. rewrite execute_FENCEI_dispatch. apply runB_execute_FENCEI.
    - rewrite (rdec_FENCEI (uint w) Hk). reflexivity.
  Qed.

  Theorem InvM_decexec_fence (w: mword 32) (st: sstate) (s: MPrivMachine) : fam_fence w -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', runB (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hw HI Hrel. destruct Hw as [[Hk Hne]|[Hk|Hk]].
    - exact (InvM_decexec_FENCE w st s Hk Hne HI Hrel).
    - exact (InvM_decexec_FENCE_TSO w st s Hk HI Hrel).
    - exact (InvM_decexec_FENCEI w st s Hk HI Hrel).
  Qed.
End C.

Lemma fam_fence_spec (w: mword 32) : fam_fence w -> spec_fence_inst (decode RV32IM (uint w)).
Proof.
  intros Hw. destruct Hw as [[Hk Hne]|[Hk|Hk]].
  - rewrite (rdec_FENCE (uint w) Hk). exact I.
  - rewrite (rdec_FENCE (uint w) (known_tso w Hk)). exact I.
  - rewrite (rdec_FENCEI (uint w) Hk). exact I.
Qed.

Lemma wit_fence_FENCE : fam_fence (Ox"0000000F" : mword 32) /\ decode RV32IM (uint (Ox"0000000F" : mword 32)) = IInstruction (Fence 0 0).
Proof.
  split.
  - left. split; vm_compute; reflexivity.
  - vm_compute. reflexivity.
Qed.

Lemma wit_fence_FENCE_TSO : fam_fence (Ox"8330000F" : mword 32) /\ decode RV32IM (uint (Ox"8330000F" : mword 32)) = IInstruction (Fence 3 3).
Proof.
  split.
  - right; left. vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

Lemma wit_fence_FENCEI : fam_fence (Ox"0000100F" : mword 32) /\ decode RV32IM (uint (Ox"0000100F" : mword 32)) = IInstruction Fence_i.
Proof.
  split.
  - right; right. vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.
