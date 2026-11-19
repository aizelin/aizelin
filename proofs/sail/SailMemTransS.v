(** * Rangements : [translateAddr] en mode machine, sans MMU

    Comme [SailMemTrans.run_translateAddr_M] pour [Store Data] : en privilège [Machine], quel que soit l'état,
    [translateAddr] réussit, l'adresse physique est l'adresse virtuelle étendue à 34 bits, l'attribut de page est
    [PBMT_PMA], l'état n'est pas modifié.

    Axiomes : l'énoncé cite [translateAddr], dont le texte mentionne [rv32d.plat_term_write] (liste
    [axiomes-modele.txt]) ; la preuve ne s'en sert pas. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailJump Aizelin.Sail.SailMemPmp Aizelin.Sail.SailRegTac Aizelin.Sail.SailMemTrans.
Import Defs.
Local Open Scope Z_scope.

Lemma run_tvs_MS gva (st: sstate) :
  run (translate_vs_stage gva (Store Data) Machine) st = Some (Ok (zero_extend' 34 (bits_of_virtaddr gva), PBMT_PMA, init_ext_ptw), st).
Proof. reflexivity. Qed.

Lemma run_translateAddr_MS gva (st: sstate) :
  run (translateAddr gva (Store Data) Machine) st = Some (Ok (Physaddr (zero_extend' 34 (bits_of_virtaddr gva)), PBMT_PMA, init_ext_ptw), st).
Proof.
  rewrite run_runG. unfold translateAddr, catch_early_return. apply runG_try_catch.
  cbv zeta. ifc. rewrite runG_bind.
  rewrite (@runG_liftR_run _ _ (satp_mode Machine) st Bare st eq_refl). cbv beta iota.
  rewrite runG_bind. rewrite (@runG_liftR_run _ _ (is_shadow_stack_access (Store Data)) st false st eq_refl). cbv beta iota.
  unfold bind0, and_boolM. rewrite runG_bind. rewrite runG_bind. rewrite runG_retR. cbv beta iota.
  rewrite runG_bind.
  rewrite (@runG_liftR_run _ _ (is_svukte_qualified (Store Data) Machine Bare) st false st (run_svukte_M st _)). cbv beta iota.
  rewrite runG_ret. cbv beta iota.
  rewrite runG_bind. rewrite (@runG_liftR_run _ _ (translate_vs_stage gva (Store Data) Machine) st _ st (run_tvs_MS gva st)). cbv beta iota.
  ifc. apply runG_retR.
Qed.
