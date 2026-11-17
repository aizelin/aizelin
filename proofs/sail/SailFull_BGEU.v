(** * Décodage puis exécution : modèle Sail et spécification (engendré par scripts/sail-gen-full.py)

    Pour chacune des 29 instructions de calcul de RV32IM et tout mot [w] dont les bits fixes valent ceux de
    l'instruction : [encdec_backwards] puis [execute] du modèle Sail, et [decode RV32IM] puis [exec_free] de la
    spécification des théorèmes, réussissent, avec des états finaux en relation ([rel]).  Les instructions de M
    supposent que [misa] vaut la valeur du cœur.

    Axiomes : [functional_extensionality_dep] (celui d'[exec_free]) et les 68 fonctions non interprétées du modèle
    ([rv32d.*], liste exacte dans [proofs/sail/axiomes-modele.txt]) : elles n'entrent dans l'énoncé que par le corps de
    [execute] (ses autres branches) ; la preuve n'en ajoute aucune ([scripts/sail-check-stmt-assump.py] le contrôle). *)

From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.BitSlice riscv.Spec.Decode riscv.Spec.Execute.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailExec
  Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailDecode
  Aizelin.Sail.SailDec_BGEU Aizelin.Sail.SailDecodeZLemmas Aizelin.Sail.SailDecodeBridge
  Aizelin.Sail.SailJump Aizelin.Sail.SailSpecJump Aizelin.Sail.SailSpecJump2 Aizelin.Sail.SailEquivJump Aizelin.Sail.SailEquivJump2
  Aizelin.Sail.SailJalrBits Aizelin.Sail.SailJumpBridge Aizelin.Sail.SailRegs.
Import Defs.
Local Open Scope Z_scope.

Section Full.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Theorem full_BGEU (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x707F 0x7063 -> rel2 st s ->
        (sail_bop BGEU (sget st (ridx (Regidx (subrange_vec_dec w 19 15)))) (sget st (ridx (Regidx (subrange_vec_dec w 24 20)))) = true -> uint (add_vec (st PC) (sign_extend' 32 (concat_vec (concat_vec (concat_vec (concat_vec (subrange_vec_dec w 31 31) (subrange_vec_dec w 7 7)) (subrange_vec_dec w 30 25)) (subrange_vec_dec w 11 8)) ('b"0" : mword 1)))) mod 4 = 0) ->
        exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
          /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s' /\ rel2 st' s'.
      Proof.
        intros Hk Hrel Hal. rewrite run_bind, (dec_BGEU w st Hk). cbv iota beta.
        rewrite execute_BTYPE_dispatch.
        destruct (equiv_BTYPE st s (concat_vec (concat_vec (concat_vec (concat_vec (subrange_vec_dec w 31 31) (subrange_vec_dec w 7 7)) (subrange_vec_dec w 30 25)) (subrange_vec_dec w 11 8)) ('b"0" : mword 1)) (Regidx (subrange_vec_dec w 24 20)) (Regidx (subrange_vec_dec w 19 15)) BGEU Hrel Hal) as (st' & s' & R & E & Rel). exists st', s'. split; [exact R|]. split; [|exact Rel].
        rewrite (rdec_BGEU (uint w) Hk). cbv beta iota delta [spec_btype ridx] in E; rewrite <- sint_imm13; repeat (first [rewrite <- f_rd | rewrite <- f_rs1 | rewrite <- f_rs2 | rewrite <- f_sh]); exact E.
      Qed.
    
End Full.
