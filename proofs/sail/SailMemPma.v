(** * Chargements et rangements : [pmaCheck] pour un chargement aligné dans une région lisible

    [run_mag_aligned] : pour une adresse alignée sur la largeur de l'accès, [mag_pma_check] d'un [Load Data] rend
    [Ok (CannotSplit, 0)] sans modifier l'état.
    [run_pmaCheck_load] : si la région des attributs de l'adresse (liste [pma_regions] de l'état) est lisible,
    l'adresse alignée, l'attribut de page [PBMT_PMA] et l'accès un chargement de données non réservé, [pmaCheck]
    rend l'information d'accès [Ok {| splittable := CannotSplit; granule_size_exp := 0 |}], état inchangé.
    Restrictions : [Load Data], [PBMT_PMA], [res_or_con = false], accès aligné, région lisible trouvée par
    [matching_pma_region].  Le lien avec le contenu de [pma_regions] de la configuration du cœur (RAM lisible et
    inscriptible) reste à énoncer.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailJump Aizelin.Sail.SailRegTac Aizelin.Sail.SailMemTrans.
Import Defs.
Local Open Scope Z_scope.

Lemma runG_bind_prop {E} {A: Prop} {B: Type} (m: monad E A) (f: A -> monad E B) (st: sstate) :
  runG (m >>= f) st = match runG m st with Some (a, st') => runG (f a) st' | None => None end.
Proof. apply runG_bind. Qed.

Lemma liftR_ret_bind_p {R E} {A: Prop} {B: Type} (a: A) (f: A -> monadR R E B) : (liftR (returnm a : monad E A) : monadR R E A) >>= f = f a.
Proof. reflexivity. Qed.

Lemma run_mag_aligned (pma: PMA) (paddr: physaddr) (width: Z) (st: sstate) :
  is_aligned_paddr paddr width = true ->
  run (mag_pma_check pma (Load Data) paddr width) st = Some (Ok (CannotSplit, 0), st).
Proof.
  intros Hal. unfold mag_pma_check. rsteps.
  rewrite Hal. unfold is_mag_applicable_access. cbv iota. rsteps. cbv [orb]. cbv iota. rsteps. reflexivity.
Qed.

Lemma runG_liftR_run {R A} (m: monad exception A) (st: sstate) a st' :
  run m st = Some (a, st') -> runG (liftR m : monadR R exception A) st = Some (a, st').
Proof. intros H. apply runG_liftR. rewrite <- run_runG. exact H. Qed.

Lemma run_pmaCheck_load (paddr: physaddr) (width: Z) (st: sstate) (reg: PMA_Region) :
  matching_pma_region (st pma_regions) paddr width = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
  is_aligned_paddr paddr width = true ->
  run (pmaCheck paddr width (Load Data) PBMT_PMA false) st =
  Some (Ok {| Phys_Mem_Access_Info_splittable := CannotSplit; Phys_Mem_Access_Info_granule_size_exp := 0 |}, st).
Proof.
  intros Hm Hr Hal. rewrite run_runG. unfold pmaCheck, catch_early_return. apply runG_try_catch.
  rewrite runG_bind. rewrite (@runG_liftR_run _ _ (read_reg pma_regions) st (st pma_regions) st eq_refl). cbv beta iota.
  rewrite Hm. destruct reg as [attrs sz inc base]. cbn [PMA_Region_attributes] in Hr. cbv iota.
  rewrite runG_bind. rewrite runG_retR. cbv beta iota. unfold override_PMA. cbv iota.
  rewrite runG_bind. unfold assert_exp'. ifc.
  rewrite liftR_ret_bind_p. cbv beta iota.
  rewrite runG_retR. cbv beta iota. rewrite Hr. ifc.
  rewrite runG_bind. rewrite (@runG_liftR_run _ _ (mag_pma_check inc (Load Data) paddr width) st (Ok (CannotSplit, 0)) st (run_mag_aligned inc paddr width st Hal)). cbv beta iota.
  apply runG_retR.
Qed.
