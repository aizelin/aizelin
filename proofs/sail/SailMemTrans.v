(** * Chargements et rangements : [translateAddr] en mode machine, sans MMU

    Pour un chargement de données ([Load Data]) en privilège [Machine], quel que soit l'état : [translateAddr] réussit,
    l'adresse physique est l'adresse virtuelle étendue à 34 bits, l'attribut de page est [PBMT_PMA], et l'état n'est
    pas modifié.  Les fonctions traversées sont traitées une à une : [satp_mode Machine] vaut [Bare],
    [is_shadow_stack_access (Load Data)] est faux, [is_svukte_qualified] est faux (après lecture de [senvcfg], dont
    la lecture composée réussit sans modifier l'état), [translate_vs_stage] est l'identité en mode [Bare].

    Axiomes : l'énoncé de [run_translateAddr_M] cite [translateAddr], dont le texte mentionne le paramètre non
    interprété [rv32d.plat_term_write] (de la liste [axiomes-modele.txt]) ; la preuve ne s'en sert pas.  Les autres
    lemmes sont clos. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailJump Aizelin.Sail.SailMemPmp Aizelin.Sail.SailRegTac.
Import Defs.
Local Open Scope Z_scope.

Lemma run_senvcfg_ok (st: sstate) : exists v, run (read_senvcfg tt) st = Some (v, st).
Proof.
  unfold read_senvcfg, inVirtualPrivilege. rsteps.
  destruct (st cur_privilege);
    (unfold privLevel_is_virtual; cbv iota; rsteps; try ifc; rsteps; eexists; reflexivity).
Qed.

Lemma run_svukte_M (st: sstate) (acc: MemoryAccessType mem_payload) :
  run (is_svukte_qualified acc Machine Bare) st = Some (false, st).
Proof.
  unfold is_svukte_qualified, and_boolM. rsteps.
  try ifc. rsteps. try ifc.
  destruct (run_senvcfg_ok st) as [v Hv]. rewrite Hv. rsteps.
  assert (E: generic_neq Bare Bare = false) by reflexivity. rewrite E. reflexivity.
Qed.

Lemma runG_liftR_run {R A} (m: monad exception A) (st: sstate) a st' :
  run m st = Some (a, st') -> runG (liftR m : monadR R exception A) st = Some (a, st').
Proof. intros H. apply runG_liftR. rewrite <- run_runG. exact H. Qed.

Lemma run_tvs_M gva (st: sstate) :
  run (translate_vs_stage gva (Load Data) Machine) st = Some (Ok (zero_extend' 34 (bits_of_virtaddr gva), PBMT_PMA, init_ext_ptw), st).
Proof. reflexivity. Qed.

Lemma run_translateAddr_M gva (st: sstate) :
  run (translateAddr gva (Load Data) Machine) st = Some (Ok (Physaddr (zero_extend' 34 (bits_of_virtaddr gva)), PBMT_PMA, init_ext_ptw), st).
Proof.
  rewrite run_runG. unfold translateAddr, catch_early_return. apply runG_try_catch.
  cbv zeta. ifc. rewrite runG_bind.
  rewrite (@runG_liftR_run _ _ (satp_mode Machine) st Bare st eq_refl). cbv beta iota.
  rewrite runG_bind. rewrite (@runG_liftR_run _ _ (is_shadow_stack_access (Load Data)) st false st eq_refl). cbv beta iota.
  unfold bind0, and_boolM. rewrite runG_bind. rewrite runG_bind. rewrite runG_retR. cbv beta iota.
  rewrite runG_bind.
  rewrite (@runG_liftR_run _ _ (is_svukte_qualified (Load Data) Machine Bare) st false st (run_svukte_M st _)). cbv beta iota.
  rewrite runG_ret. cbv beta iota.
  rewrite runG_bind. rewrite (@runG_liftR_run _ _ (translate_vs_stage gva (Load Data) Machine) st _ st (run_tvs_M gva st)). cbv beta iota.
  ifc. apply runG_retR.
Qed.
