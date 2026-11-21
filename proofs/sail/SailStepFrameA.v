(** * [nextPC], [minstret_increment] et [minstret] conservés par le décodage puis l'exécution des 29 instructions de calcul (engendré par scripts/sail-gen-step-frame.py)

    [dec_compute] : pour tout mot de [fam_compute], il existe une instruction [ast], qui n'est pas [LPAD] ([is_lpad_instruction ast = false]), que [encdec_backwards w] rend sans changer l'état, de tout état dont [misa] est celui du cœur.

    [frz_decexec_<I>] : si [run (encdec_backwards w >>= execute) st = Some (RETIRE_SUCCESS, st')] pour un mot [w] de motif [<I>], alors [forall r, frz r -> st' r = st r]
    (les sept classes de calcul n'écrivent que des registres entiers : [SailStepFrame]) ; [frz r] : [r] est [nextPC], [minstret_increment] ou [minstret].  [frz_decexec_compute] : même énoncé pour [fam_compute w].
    Sert à [SailStepA] : le [nextPC] écrit avant [execute] est celui que [tick_pc] lit après.

    Axiomes : ceux des [dec_<I>]. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import riscv.Utility.Utility.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailExec Aizelin.Sail.SailArith Aizelin.Sail.SailDecode Aizelin.Sail.SailDecodeZLemmas
  Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvNoncsr Aizelin.Sail.SailStepFrame Aizelin.Sail.SailDecExecA
  Aizelin.Sail.SailDec_ADD Aizelin.Sail.SailDec_SUB Aizelin.Sail.SailDec_SLL Aizelin.Sail.SailDec_SLT Aizelin.Sail.SailDec_SLTU Aizelin.Sail.SailDec_XOR Aizelin.Sail.SailDec_SRL Aizelin.Sail.SailDec_SRA Aizelin.Sail.SailDec_OR Aizelin.Sail.SailDec_AND Aizelin.Sail.SailDec_ADDI Aizelin.Sail.SailDec_SLTI Aizelin.Sail.SailDec_SLTIU Aizelin.Sail.SailDec_XORI Aizelin.Sail.SailDec_ORI Aizelin.Sail.SailDec_ANDI Aizelin.Sail.SailDec_SLLI Aizelin.Sail.SailDec_SRLI Aizelin.Sail.SailDec_SRAI Aizelin.Sail.SailDec_LUI Aizelin.Sail.SailDec_AUIPC Aizelin.Sail.SailDec_MUL Aizelin.Sail.SailDec_MULH Aizelin.Sail.SailDec_MULHSU Aizelin.Sail.SailDec_MULHU Aizelin.Sail.SailDec_DIV Aizelin.Sail.SailDec_DIVU Aizelin.Sail.SailDec_REM Aizelin.Sail.SailDec_REMU.
Import Defs.
Local Open Scope Z_scope.

Theorem frz_decexec_ADD (w: mword 32) (st st': sstate) : known w 0xFE00707F 0x33 ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk R.
  rewrite run_bind, (dec_ADD w st Hk) in R. cbv iota beta in R.
  rewrite execute_RTYPE_dispatch in R. exact (nwn_run _ st st' _ (nwn_RTYPE _ _ _ _) R).
Qed.

Theorem frz_decexec_SUB (w: mword 32) (st st': sstate) : known w 0xFE00707F 0x40000033 ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk R.
  rewrite run_bind, (dec_SUB w st Hk) in R. cbv iota beta in R.
  rewrite execute_RTYPE_dispatch in R. exact (nwn_run _ st st' _ (nwn_RTYPE _ _ _ _) R).
Qed.

Theorem frz_decexec_SLL (w: mword 32) (st st': sstate) : known w 0xFE00707F 0x1033 ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk R.
  rewrite run_bind, (dec_SLL w st Hk) in R. cbv iota beta in R.
  rewrite execute_RTYPE_dispatch in R. exact (nwn_run _ st st' _ (nwn_RTYPE _ _ _ _) R).
Qed.

Theorem frz_decexec_SLT (w: mword 32) (st st': sstate) : known w 0xFE00707F 0x2033 ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk R.
  rewrite run_bind, (dec_SLT w st Hk) in R. cbv iota beta in R.
  rewrite execute_RTYPE_dispatch in R. exact (nwn_run _ st st' _ (nwn_RTYPE _ _ _ _) R).
Qed.

Theorem frz_decexec_SLTU (w: mword 32) (st st': sstate) : known w 0xFE00707F 0x3033 ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk R.
  rewrite run_bind, (dec_SLTU w st Hk) in R. cbv iota beta in R.
  rewrite execute_RTYPE_dispatch in R. exact (nwn_run _ st st' _ (nwn_RTYPE _ _ _ _) R).
Qed.

Theorem frz_decexec_XOR (w: mword 32) (st st': sstate) : known w 0xFE00707F 0x4033 ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk R.
  rewrite run_bind, (dec_XOR w st Hk) in R. cbv iota beta in R.
  rewrite execute_RTYPE_dispatch in R. exact (nwn_run _ st st' _ (nwn_RTYPE _ _ _ _) R).
Qed.

Theorem frz_decexec_SRL (w: mword 32) (st st': sstate) : known w 0xFE00707F 0x5033 ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk R.
  rewrite run_bind, (dec_SRL w st Hk) in R. cbv iota beta in R.
  rewrite execute_RTYPE_dispatch in R. exact (nwn_run _ st st' _ (nwn_RTYPE _ _ _ _) R).
Qed.

Theorem frz_decexec_SRA (w: mword 32) (st st': sstate) : known w 0xFE00707F 0x40005033 ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk R.
  rewrite run_bind, (dec_SRA w st Hk) in R. cbv iota beta in R.
  rewrite execute_RTYPE_dispatch in R. exact (nwn_run _ st st' _ (nwn_RTYPE _ _ _ _) R).
Qed.

Theorem frz_decexec_OR (w: mword 32) (st st': sstate) : known w 0xFE00707F 0x6033 ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk R.
  rewrite run_bind, (dec_OR w st Hk) in R. cbv iota beta in R.
  rewrite execute_RTYPE_dispatch in R. exact (nwn_run _ st st' _ (nwn_RTYPE _ _ _ _) R).
Qed.

Theorem frz_decexec_AND (w: mword 32) (st st': sstate) : known w 0xFE00707F 0x7033 ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk R.
  rewrite run_bind, (dec_AND w st Hk) in R. cbv iota beta in R.
  rewrite execute_RTYPE_dispatch in R. exact (nwn_run _ st st' _ (nwn_RTYPE _ _ _ _) R).
Qed.

Theorem frz_decexec_ADDI (w: mword 32) (st st': sstate) : known w 0x707F 0x13 ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk R.
  rewrite run_bind, (dec_ADDI w st Hk) in R. cbv iota beta in R.
  rewrite execute_ITYPE_dispatch in R. exact (nwn_run _ st st' _ (nwn_ITYPE _ _ _ _) R).
Qed.

Theorem frz_decexec_SLTI (w: mword 32) (st st': sstate) : known w 0x707F 0x2013 ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk R.
  rewrite run_bind, (dec_SLTI w st Hk) in R. cbv iota beta in R.
  rewrite execute_ITYPE_dispatch in R. exact (nwn_run _ st st' _ (nwn_ITYPE _ _ _ _) R).
Qed.

Theorem frz_decexec_SLTIU (w: mword 32) (st st': sstate) : known w 0x707F 0x3013 ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk R.
  rewrite run_bind, (dec_SLTIU w st Hk) in R. cbv iota beta in R.
  rewrite execute_ITYPE_dispatch in R. exact (nwn_run _ st st' _ (nwn_ITYPE _ _ _ _) R).
Qed.

Theorem frz_decexec_XORI (w: mword 32) (st st': sstate) : known w 0x707F 0x4013 ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk R.
  rewrite run_bind, (dec_XORI w st Hk) in R. cbv iota beta in R.
  rewrite execute_ITYPE_dispatch in R. exact (nwn_run _ st st' _ (nwn_ITYPE _ _ _ _) R).
Qed.

Theorem frz_decexec_ORI (w: mword 32) (st st': sstate) : known w 0x707F 0x6013 ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk R.
  rewrite run_bind, (dec_ORI w st Hk) in R. cbv iota beta in R.
  rewrite execute_ITYPE_dispatch in R. exact (nwn_run _ st st' _ (nwn_ITYPE _ _ _ _) R).
Qed.

Theorem frz_decexec_ANDI (w: mword 32) (st st': sstate) : known w 0x707F 0x7013 ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk R.
  rewrite run_bind, (dec_ANDI w st Hk) in R. cbv iota beta in R.
  rewrite execute_ITYPE_dispatch in R. exact (nwn_run _ st st' _ (nwn_ITYPE _ _ _ _) R).
Qed.

Theorem frz_decexec_SLLI (w: mword 32) (st st': sstate) : known w 0xFE00707F 0x1013 ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk R.
  rewrite run_bind, (dec_SLLI w st Hk) in R. cbv iota beta in R.
  rewrite execute_SHIFTIOP_dispatch in R. exact (nwn_run _ st st' _ (nwn_SHIFTIOP _ _ _ _) R).
Qed.

Theorem frz_decexec_SRLI (w: mword 32) (st st': sstate) : known w 0xFE00707F 0x5013 ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk R.
  rewrite run_bind, (dec_SRLI w st Hk) in R. cbv iota beta in R.
  rewrite execute_SHIFTIOP_dispatch in R. exact (nwn_run _ st st' _ (nwn_SHIFTIOP _ _ _ _) R).
Qed.

Theorem frz_decexec_SRAI (w: mword 32) (st st': sstate) : known w 0xFE00707F 0x40005013 ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk R.
  rewrite run_bind, (dec_SRAI w st Hk) in R. cbv iota beta in R.
  rewrite execute_SHIFTIOP_dispatch in R. exact (nwn_run _ st st' _ (nwn_SHIFTIOP _ _ _ _) R).
Qed.

Theorem frz_decexec_LUI (w: mword 32) (st st': sstate) : known w 0x7F 0x37 ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk R.
  rewrite run_bind, (dec_LUI w st Hk) in R. cbv iota beta in R.
  rewrite execute_UTYPE_dispatch in R. exact (nwn_run _ st st' _ (nwn_UTYPE _ _ _) R).
Qed.

Theorem frz_decexec_AUIPC (w: mword 32) (st st': sstate) : known w 0x7F 0x17 ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk R.
  rewrite run_bind, (dec_AUIPC w st Hk) in R. cbv iota beta in R.
  rewrite execute_UTYPE_dispatch in R. exact (nwn_run _ st st' _ (nwn_UTYPE _ _ _) R).
Qed.

Theorem frz_decexec_MUL (w: mword 32) (st st': sstate) : known w 0xFE00707F 0x2000033 -> st misa = misa_coeur ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk Hm R.
  rewrite run_bind, (dec_MUL w st Hk Hm) in R. cbv iota beta in R.
  rewrite execute_MUL_dispatch in R. exact (nwn_run _ st st' _ (nwn_MUL _ _ _ _) R).
Qed.

Theorem frz_decexec_MULH (w: mword 32) (st st': sstate) : known w 0xFE00707F 0x2001033 -> st misa = misa_coeur ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk Hm R.
  rewrite run_bind, (dec_MULH w st Hk Hm) in R. cbv iota beta in R.
  rewrite execute_MUL_dispatch in R. exact (nwn_run _ st st' _ (nwn_MUL _ _ _ _) R).
Qed.

Theorem frz_decexec_MULHSU (w: mword 32) (st st': sstate) : known w 0xFE00707F 0x2002033 -> st misa = misa_coeur ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk Hm R.
  rewrite run_bind, (dec_MULHSU w st Hk Hm) in R. cbv iota beta in R.
  rewrite execute_MUL_dispatch in R. exact (nwn_run _ st st' _ (nwn_MUL _ _ _ _) R).
Qed.

Theorem frz_decexec_MULHU (w: mword 32) (st st': sstate) : known w 0xFE00707F 0x2003033 -> st misa = misa_coeur ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk Hm R.
  rewrite run_bind, (dec_MULHU w st Hk Hm) in R. cbv iota beta in R.
  rewrite execute_MUL_dispatch in R. exact (nwn_run _ st st' _ (nwn_MUL _ _ _ _) R).
Qed.

Theorem frz_decexec_DIV (w: mword 32) (st st': sstate) : known w 0xFE00707F 0x2004033 -> st misa = misa_coeur ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk Hm R.
  rewrite run_bind, (dec_DIV w st Hk Hm) in R. cbv iota beta in R.
  rewrite execute_DIV_dispatch in R. exact (nwn_run _ st st' _ (nwn_DIV _ _ _ _) R).
Qed.

Theorem frz_decexec_DIVU (w: mword 32) (st st': sstate) : known w 0xFE00707F 0x2005033 -> st misa = misa_coeur ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk Hm R.
  rewrite run_bind, (dec_DIVU w st Hk Hm) in R. cbv iota beta in R.
  rewrite execute_DIV_dispatch in R. exact (nwn_run _ st st' _ (nwn_DIV _ _ _ _) R).
Qed.

Theorem frz_decexec_REM (w: mword 32) (st st': sstate) : known w 0xFE00707F 0x2006033 -> st misa = misa_coeur ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk Hm R.
  rewrite run_bind, (dec_REM w st Hk Hm) in R. cbv iota beta in R.
  rewrite execute_REM_dispatch in R. exact (nwn_run _ st st' _ (nwn_REM _ _ _ _) R).
Qed.

Theorem frz_decexec_REMU (w: mword 32) (st st': sstate) : known w 0xFE00707F 0x2007033 -> st misa = misa_coeur ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hk Hm R.
  rewrite run_bind, (dec_REMU w st Hk Hm) in R. cbv iota beta in R.
  rewrite execute_REM_dispatch in R. exact (nwn_run _ st st' _ (nwn_REM _ _ _ _) R).
Qed.

Theorem frz_decexec_compute (w: mword 32) (st st': sstate) : fam_compute w -> st misa = misa_coeur ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hw Hm R. unfold fam_compute in Hw.
  destruct Hw as [Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|Hk]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  - exact (frz_decexec_ADD w st st' Hk R).
  - exact (frz_decexec_SUB w st st' Hk R).
  - exact (frz_decexec_SLL w st st' Hk R).
  - exact (frz_decexec_SLT w st st' Hk R).
  - exact (frz_decexec_SLTU w st st' Hk R).
  - exact (frz_decexec_XOR w st st' Hk R).
  - exact (frz_decexec_SRL w st st' Hk R).
  - exact (frz_decexec_SRA w st st' Hk R).
  - exact (frz_decexec_OR w st st' Hk R).
  - exact (frz_decexec_AND w st st' Hk R).
  - exact (frz_decexec_ADDI w st st' Hk R).
  - exact (frz_decexec_SLTI w st st' Hk R).
  - exact (frz_decexec_SLTIU w st st' Hk R).
  - exact (frz_decexec_XORI w st st' Hk R).
  - exact (frz_decexec_ORI w st st' Hk R).
  - exact (frz_decexec_ANDI w st st' Hk R).
  - exact (frz_decexec_SLLI w st st' Hk R).
  - exact (frz_decexec_SRLI w st st' Hk R).
  - exact (frz_decexec_SRAI w st st' Hk R).
  - exact (frz_decexec_LUI w st st' Hk R).
  - exact (frz_decexec_AUIPC w st st' Hk R).
  - exact (frz_decexec_MUL w st st' Hk Hm R).
  - exact (frz_decexec_MULH w st st' Hk Hm R).
  - exact (frz_decexec_MULHSU w st st' Hk Hm R).
  - exact (frz_decexec_MULHU w st st' Hk Hm R).
  - exact (frz_decexec_DIV w st st' Hk Hm R).
  - exact (frz_decexec_DIVU w st st' Hk Hm R).
  - exact (frz_decexec_REM w st st' Hk Hm R).
  - exact (frz_decexec_REMU w st st' Hk Hm R).
Qed.

Theorem dec_compute (w: mword 32) : fam_compute w ->
  exists ast, is_lpad_instruction ast = false /\ forall st: sstate, st misa = misa_coeur -> run (encdec_backwards w) st = Some (ast, st).
Proof.
  intros Hw. unfold fam_compute in Hw.
  destruct Hw as [Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|Hk]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  - eexists; split; [ | intros st Hm; exact (dec_ADD w st Hk)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_SUB w st Hk)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_SLL w st Hk)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_SLT w st Hk)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_SLTU w st Hk)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_XOR w st Hk)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_SRL w st Hk)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_SRA w st Hk)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_OR w st Hk)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_AND w st Hk)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_ADDI w st Hk)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_SLTI w st Hk)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_SLTIU w st Hk)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_XORI w st Hk)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_ORI w st Hk)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_ANDI w st Hk)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_SLLI w st Hk)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_SRLI w st Hk)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_SRAI w st Hk)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_LUI w st Hk)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_AUIPC w st Hk)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_MUL w st Hk Hm)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_MULH w st Hk Hm)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_MULHSU w st Hk Hm)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_MULHU w st Hk Hm)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_DIV w st Hk Hm)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_DIVU w st Hk Hm)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_REM w st Hk Hm)]; reflexivity.
  - eexists; split; [ | intros st Hm; exact (dec_REMU w st Hk Hm)]; reflexivity.
Qed.
