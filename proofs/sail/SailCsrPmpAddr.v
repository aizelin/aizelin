(** * CSR : [pmpaddr_n] dans le modèle Sail (lecture et écriture, entrée non verrouillée)

    Lecture : [pmpReadAddrReg n] rend [pmpaddr_n[n]] (la granularité [sys_pmp_grain] est 0).  Écriture :
    [pmpWriteAddrReg n v] met [v] dans [pmpaddr_n[n]] si l'entrée [n] n'est pas verrouillée et si l'entrée [n + 1]
    n'est pas une TOR verrouillée ([pmpLocked], [pmpTORLocked] faux) ; sinon elle est sans effet.

    Axiomes : ceux des fonctions du modèle que les définitions mentionnent (voir [axiomes-modele.txt]). *)

Set Default Timeout 600.
From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailMemAccess Aizelin.Sail.SailCsr Aizelin.Sail.SailVecLemmas.
Import Defs.
Local Open Scope Z_scope.

Lemma run_read_pmpaddr_bind {A} (f: vec (mword 32) 64 -> monad exception A) (st: sstate) :
  run (read_reg pmpaddr_n >>= f) st = run (f (st pmpaddr_n)) st.
Proof. rewrite run_bind. reflexivity. Qed.

Lemma run_read_pmpcfg_bind {A} (f: vec (mword 8) 64 -> monad exception A) (st: sstate) :
  run (read_reg pmpcfg_n >>= f) st = run (f (st pmpcfg_n)) st.
Proof. rewrite run_bind. reflexivity. Qed.

Lemma pmpWriteAddr_free (reg v: mword 32) : uint v < 2 ^ 30 -> pmpWriteAddr false false reg v = v.
Proof.
  intros Hv. unfold pmpWriteAddr. cbv [orb]. cbv iota. unfold physaddr_bits.
  apply mw_ext. unfold zero_extend'. change 32 with 32. erewrite uint_zext; [|cbn; lia|cbn; lia].
  rewrite uint_subrange by (cbn; lia). cbn [Z.sub Z.add].
  rewrite Z.shiftr_0_r. pose proof (uint_range32 v) as R. rewrite Z.mod_small by (cbn; lia). reflexivity.
Qed.

Lemma run_pmpReadAddrReg (n: Z) (st: sstate) :
  run (pmpReadAddrReg n) st = Some (vec_access_dec (st pmpaddr_n) n, st).
Proof.
  unfold pmpReadAddrReg. rewrite run_read_pmpcfg_bind, run_read_pmpaddr_bind. cbv zeta beta iota.
  cbv [sys_pmp_grain]. change (0 >=? 2) with false. change (0 >=? 1) with false. cbv [andb]. cbv iota.
  rewrite run_ret. reflexivity.
Qed.

Lemma run_pmpWriteAddrReg (n: Z) (v: mword 32) (st: sstate) : 0 <= n < 4 -> uint v < 2 ^ 30 ->
  pmpLocked (vec_access_dec (st pmpcfg_n) n) = false ->
  pmpTORLocked (vec_access_dec (st pmpcfg_n) (n + 1)) = false ->
  run (pmpWriteAddrReg n v) st = Some (tt, supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) n v)).
Proof.
  intros Hn Hv HL1 HL2. unfold pmpWriteAddrReg. unfold sys_pmp_usable_count.
  replace (n <? 4) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota.
  rewrite run_read_pmpaddr_bind. cbv beta. rewrite run_read_pmpcfg_bind. cbv beta.
  replace (n + 1 <? 64) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota.
  rewrite run_bind, run_read_pmpcfg_bind. cbv beta iota. rewrite run_ret. cbv beta iota.
  rewrite run_read_pmpaddr_bind. cbv beta iota.
  rewrite HL1, HL2, pmpWriteAddr_free by exact Hv.
  reflexivity.
Qed.
