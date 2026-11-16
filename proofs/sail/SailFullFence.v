(** * Décodage puis exécution de FENCE, FENCE.TSO et FENCE.I : modèle Sail et spécification

    Pour tout mot [w] dont les bits fixes valent ceux de l'instruction : [encdec_backwards] puis [execute] du
    modèle Sail (interprète [runB] de [SailFence] : une barrière est sans effet), et [decode RV32IM] puis [exec_free]
    de la spécification, réussissent, avec des états finaux en relation ([rel]).  Le mot 0x8330000F est décodé en
    [FENCE_TSO] par Sail ([full_FENCE_TSO]) ; [full_FENCE] l'exclut.  La spécification décode les trois comme
    [Fence] ou [Fence_i] (champs réservés ignorés, [patches/riscv-coq/0003]) et les exécute comme des nop.

    Restriction : l'effet de barrière n'est pas observé.

    Axiomes : [functional_extensionality_dep] et les fonctions non interprétées de [rv32d] que les autres branches de
    [execute] mentionnent sans que la preuve s'en serve. *)

Set Default Timeout 14400.
From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.BitSlice riscv.Spec.Decode riscv.Spec.Execute.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailArith Aizelin.Sail.SailDecode
  Aizelin.Sail.SailDecodeZ Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailFence Aizelin.Sail.SailDecFence.
Import Defs.
Local Open Scope Z_scope.

Lemma rdec_FENCE (inst: Z) : knownz inst 0x707F 0xF ->
  decode RV32IM inst = IInstruction (Fence (bitSlice inst 24 28) (bitSlice inst 20 24)).
Proof. rdec. Qed.

Lemma rdec_FENCEI (inst: Z) : knownz inst 0x707F 0x100F -> decode RV32IM inst = IInstruction Fence_i.
Proof. rdec. Qed.

Lemma execute_FENCE_dispatch fm pred succ rs rd : execute (FENCE (fm, pred, succ, rs, rd)) = execute_FENCE fm pred succ rs rd.
Proof. reflexivity. Qed.

Lemma execute_FENCEI_dispatch f rs rd : execute (FENCEI (f, rs, rd)) = execute_FENCEI f rs rd.
Proof. reflexivity. Qed.

Lemma execute_FENCE_TSO_dispatch : execute (FENCE_TSO tt) = execute_FENCE_TSO tt.
Proof. reflexivity. Qed.

Section Full.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Theorem full_FENCE (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x707F 0xF ->
    eq_vec w (Ox"8330000F" : mword 32) = false -> rel st s ->
    exists st' s', runB (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s' /\ rel st' s'.
  Proof.
    intros Hk Hne Hrel. rewrite runB_bind, (run_runB _ _ _ (dec_FENCE w st Hk Hne)). cbv iota beta.
    rewrite execute_FENCE_dispatch.
    destruct (equiv_FENCE st s (subrange_vec_dec w 31 28) (subrange_vec_dec w 27 24) (subrange_vec_dec w 23 20)
      (Regidx (subrange_vec_dec w 19 15)) (Regidx (subrange_vec_dec w 11 7)) (bitSlice (uint w) 24 28) (bitSlice (uint w) 20 24) Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. split; [exact R|]. split; [|exact Rel].
    rewrite (rdec_FENCE (uint w) Hk). exact E.
  Qed.

  Theorem full_FENCE_TSO (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0xFFFFFFFF 0x8330000F -> rel st s ->
    exists st' s', runB (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s' /\ rel st' s'.
  Proof.
    intros Hk Hrel. rewrite runB_bind, (run_runB _ _ _ (dec_FENCE_TSO w st Hk)). cbv iota beta.
    rewrite execute_FENCE_TSO_dispatch.
    destruct (equiv_FENCE_TSO st s (bitSlice (uint w) 24 28) (bitSlice (uint w) 20 24) Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. split; [exact R|]. split; [|exact Rel].
    assert (Hk' : knownz (uint w) 0x707F 0xF).
    { assert (Hu : uint w = 0x8330000F).
      { pose proof (uint_range32 w) as B. unfold known in Hk. rewrite <- Hk.
        change 0xFFFFFFFF with (Z.ones 32). rewrite Z.land_ones by lia. symmetry. apply Z.mod_small. lia. }
      unfold knownz. rewrite Hu. vm_compute. reflexivity. }
    rewrite (rdec_FENCE (uint w) Hk'). exact E.
  Qed.

  Theorem full_FENCEI (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x707F 0x100F -> rel st s ->
    exists st' s', runB (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s' /\ rel st' s'.
  Proof.
    intros Hk Hrel. rewrite runB_bind, (run_runB _ _ _ (dec_FENCEI w st Hk)). cbv iota beta.
    rewrite execute_FENCEI_dispatch.
    destruct (equiv_FENCEI st s (subrange_vec_dec w 31 20) (Regidx (subrange_vec_dec w 19 15)) (Regidx (subrange_vec_dec w 11 7)) Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. split; [exact R|]. split; [|exact Rel].
    rewrite (rdec_FENCEI (uint w) Hk). exact E.
  Qed.
End Full.
