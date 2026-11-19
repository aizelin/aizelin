(** * Témoins de non-vacuité : l'état de reset et un état de mode U à PMP active

    État de reset ([st_reset], [cs_reset] de [SailReset.v]) : [Inv], [InvM], [mclean], [csr_tblM], [csr_tblV], [mtvec] modulo 4 et
    [pmp_hi_off] y sont vrais.  Les énoncés qui supposent ces propriétés ne sont donc pas vides.

    État de mode U ([st_u], [cs_u]) : privilège User, [pmpcfg0] = [cfgP0] (entrée 1 en TOR, R et X ; entrée 3 en TOR, R et W ; entrées 0 et 2
    éteintes) et [pmpaddr0..3] = 0x800, 0xC00, 0x1000, 0x1800 (le réglage du processus 0, [SailPmpSys2]), une région de mémoire
    principale lisible et inscriptible sur tout l'espace : [Inv], [InvM], [pmp_csr_rel], [pmp_hi_off] y sont vrais, [pmpCheck] y accepte
    un chargement à 0x4000 et y refuse un chargement à 0x100 (aucune entrée n'apparie : refus par défaut), et la région PMA apparie ces
    accès.  Les hypothèses de [equiv_LW_U_fault] et d'[InvM_LW_U_fault] sont donc satisfaites ensemble.

    Axiomes : aucun (hors fonctions du modèle citées par les définitions). *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Spec.Machine.
Require Import processor.PrivPlatform.
Require processor.PmpSpec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailRegs Aizelin.Sail.SailDecode Aizelin.Sail.SailMret Aizelin.Sail.SailMretBits
  Aizelin.Sail.SailMretEq Aizelin.Sail.SailTrapEq Aizelin.Sail.SailReset Aizelin.Sail.SailCsrInst Aizelin.Sail.SailIllegalEq Aizelin.Sail.SailPmpRel2
  Aizelin.Sail.SailPmpSys2 Aizelin.Sail.SailPmpDeny Aizelin.Sail.SailInv Aizelin.Sail.SailCsrMtvec Aizelin.Sail.SailCsrMstatus
  Aizelin.Sail.SailCsrMstatusInst Aizelin.Sail.SailInvMs Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailMemPmp Aizelin.Sail.SailVecLemmas.
Import Defs.
Local Open Scope Z_scope.

Lemma csr_rel_N_of_A st cs : csr_rel csr_tblA st cs -> csr_rel csr_tblN st cs.
Proof.
  intros H e He. apply H. cbn [csr_tblN In] in He. cbn [csr_tblA In].
  repeat (destruct He as [<-|He]); try contradiction; tauto.
Qed.

Section Reset.
  Ltac wit := to_st0; vm_compute; reflexivity.

  Lemma reset_mtv : mtv_rel st_reset cs_reset.
  Proof. unfold mtv_rel. split; [wit | cbn; lia]. Qed.

  Lemma reset_Inv : Inv st_reset cs_reset.
  Proof.
    destruct st_reset_hyps as (Hm & Hp & Hh & Hc & Hms & Hpp & H39 & Hmprv & Hpmp).
    refine (conj (csr_rel_N_of_A _ _ Hc) (conj Hms (conj reset_mtv (conj Hpp (conj H39 Hm))))).
  Qed.

  Lemma reset_mclean : mclean (st_reset mstatus).
  Proof. intros j Hj H3 H7 H11 H12 H17 H21. unfold tb. to_st0. vm_compute. apply Z.testbit_0_l. Qed.

  Lemma reset_InvM : InvM st_reset cs_reset.
  Proof. refine (conj reset_Inv (conj reset_mclean _)). unfold tb. to_st0. vm_compute. reflexivity. Qed.

  Lemma reset_tblM : csr_rel csr_tblM st_reset cs_reset.
  Proof. exact (invM_tblM _ _ reset_InvM). Qed.

  Lemma reset_tblV : csr_rel csr_tblV st_reset cs_reset.
  Proof. intros e [<-|[]]. unfold e_mtvec. cbn [fst snd]. to_st0. vm_compute. reflexivity. Qed.

  Lemma reset_mtvec_mod4 : uint (st_reset mtvec) mod 4 = 0.
  Proof. to_st0. vm_compute. reflexivity. Qed.

  Lemma reset_hi_off : pmp_hi_off st_reset.
  Proof.
    intros n Hn.
    assert (Hall: forallb (fun n => Z.eqb (uint (subrange_vec_dec (vec_access_dec (st_reset pmpcfg_n) n) 4 3 : mword 2)) 0) (map Z.of_nat (seq 4 12)) = true)
      by (to_st0; vm_compute; reflexivity).
    rewrite forallb_forall in Hall.
    assert (Hin: In n (map Z.of_nat (seq 4 12))) by (apply in_map_iff; exists (Z.to_nat n); split; [lia | apply in_seq; lia]).
    pose proof (Hall n Hin) as E. apply Z.eqb_eq in E.
    apply mw_ext_gen. etransitivity; [exact E | vm_compute; reflexivity].
  Qed.
End Reset.

Section UMode.
  Ltac wit := to_st0; vm_compute; reflexivity.

  Definition ram_region : PMA_Region :=
    {| PMA_Region_base := zeros' 64; PMA_Region_size := to_bits 64 4294967296;
       PMA_Region_attributes :=
         {| PMA_mem_type := MainMemory; PMA_cacheable := true; PMA_coherent := true; PMA_executable := true;
            PMA_readable := true; PMA_writable := true; PMA_read_idempotent := true; PMA_write_idempotent := true;
            PMA_misaligned_exceptions := {| PMAMisalignedExceptions_load_store := None; PMAMisalignedExceptions_vector := None;
                                            PMAMisalignedExceptions_amo := AccessFault; PMAMisalignedExceptions_lrsc := AccessFault |};
            PMA_atomic_support := AMONone; PMA_reservability := RsrvNone; PMA_supports_cbo_zero := false;
            PMA_supports_pte_read := false; PMA_supports_pte_write := false;
            PMA_misaligned_atomicity_granule_size_exp := 0; PMA_vector_misaligned_atomicity_granule_size_exp := 0 |};
       PMA_Region_include_in_device_tree := false |}.

  Definition st_u1 : sstate := supd st_reset cur_privilege User.
  Definition st_u2 : sstate :=
    supd st_u1 pmpcfg_n (vec_update_dec (vec_update_dec (vec_update_dec (vec_update_dec (st_u1 pmpcfg_n) 0 (to_bits 8 0)) 1 (to_bits 8 13)) 2 (to_bits 8 0)) 3 (to_bits 8 11)).
  Definition st_u3 : sstate :=
    supd st_u2 pmpaddr_n (vec_update_dec (vec_update_dec (vec_update_dec (vec_update_dec (st_u2 pmpaddr_n) 0 (to_bits 32 2048)) 1 (to_bits 32 3072)) 2 (to_bits 32 4096)) 3 (to_bits 32 6144)).
  Definition st_u : sstate := supd st_u3 pma_regions (ram_region :: nil).

  Definition cs_u : PrivRegs :=
    set_pmpaddr3 (set_pmpaddr2 (set_pmpaddr1 (set_pmpaddr0 (set_pmpcfg0 cs_reset cfgP0) 2048) 3072) 4096) 6144.

  Lemma st_u_other (r: register) : r <> pma_regions -> r <> pmpaddr_n -> r <> pmpcfg_n -> r <> cur_privilege -> st_u r = st_reset r.
  Proof.
    intros H1 H2 H3 H4. unfold st_u, st_u3, st_u2, st_u1.
    rewrite (supd_other _ pma_regions _ r (not_eq_sym H1)). rewrite (supd_other _ pmpaddr_n _ r (not_eq_sym H2)).
    rewrite (supd_other _ pmpcfg_n _ r (not_eq_sym H3)). apply (supd_other _ cur_privilege _ r (not_eq_sym H4)).
  Qed.

  Lemma u_priv : st_u cur_privilege = User.
  Proof.
    unfold st_u, st_u3, st_u2. rewrite !supd_other by discriminate. unfold st_u1. apply supd_same.
  Qed.

  Lemma u_cfg : st_u pmpcfg_n = vec_update_dec (vec_update_dec (vec_update_dec (vec_update_dec (st_reset pmpcfg_n) 0 (to_bits 8 0)) 1 (to_bits 8 13)) 2 (to_bits 8 0)) 3 (to_bits 8 11).
  Proof.
    unfold st_u, st_u3, st_u2. rewrite !supd_other by discriminate. rewrite supd_same.
    unfold st_u1. rewrite supd_other by discriminate. reflexivity.
  Qed.

  Lemma u_addr : st_u pmpaddr_n = vec_update_dec (vec_update_dec (vec_update_dec (vec_update_dec (st_reset pmpaddr_n) 0 (to_bits 32 2048)) 1 (to_bits 32 3072)) 2 (to_bits 32 4096)) 3 (to_bits 32 6144).
  Proof.
    unfold st_u, st_u3. rewrite supd_other by discriminate. rewrite supd_same.
    unfold st_u2. rewrite supd_other by discriminate. unfold st_u1. rewrite supd_other by discriminate. reflexivity.
  Qed.

  Lemma u_regions : st_u pma_regions = ram_region :: nil.
  Proof. unfold st_u. apply supd_same. Qed.

  Lemma u_pmp_rel : pmp_csr_rel st_u (r_pmpcfg0 cs_u) (r_pmpaddr0 cs_u) (r_pmpaddr1 cs_u) (r_pmpaddr2 cs_u) (r_pmpaddr3 cs_u).
  Proof.
    intros n Hn. rewrite u_cfg, u_addr. cbn -[PmpSpec.pmp_cfg PmpSpec.pmp_addr].
    to_st0. repeat split; destruct n as [|[|[|[|n]]]]; try lia; vm_compute; reflexivity.
  Qed.

  Lemma u_hi_off : pmp_hi_off st_u.
  Proof.
    intros n Hn. rewrite u_cfg.
    assert (Hall: forallb (fun n => Z.eqb (uint (subrange_vec_dec (vec_access_dec (vec_update_dec (vec_update_dec (vec_update_dec (vec_update_dec (st_reset pmpcfg_n) 0 (to_bits 8 0)) 1 (to_bits 8 13)) 2 (to_bits 8 0)) 3 (to_bits 8 11)) n) 4 3 : mword 2)) 0) (map Z.of_nat (seq 4 12)) = true)
      by (to_st0; vm_compute; reflexivity).
    rewrite forallb_forall in Hall.
    assert (Hin: In n (map Z.of_nat (seq 4 12))) by (apply in_map_iff; exists (Z.to_nat n); split; [lia | apply in_seq; lia]).
    pose proof (Hall n Hin) as E. apply Z.eqb_eq in E.
    apply mw_ext_gen. etransitivity; [exact E | vm_compute; reflexivity].
  Qed.

  Lemma u_Inv : Inv st_u cs_u.
  Proof.
    unfold Inv. refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
    - intros e He. cbn [csr_tblN In] in He.
      repeat (destruct He as [<-|He]); try contradiction; cbn -[apc PmpSpec.pmp_cfg PmpSpec.pmp_addr]; rewrite ?u_cfg, ?u_addr; to_st0;
        rewrite ?st_u_other by discriminate; to_st0; vm_compute; reflexivity.
    - unfold mst_rel. rewrite !st_u_other by discriminate. to_st0. vm_compute. repeat split; reflexivity.
    - unfold mtv_rel. rewrite !st_u_other by discriminate. split; [to_st0; vm_compute; reflexivity | cbn; lia].
    - left. reflexivity.
    - unfold tb. rewrite !st_u_other by discriminate. to_st0. vm_compute. reflexivity.
    - rewrite !st_u_other by discriminate. exact (proj1 st_reset_hyps).
  Qed.

  Lemma u_InvM : InvM st_u cs_u.
  Proof.
    refine (conj u_Inv (conj _ _)).
    - intros j Hj H3 H7 H11 H12 H17 H21. unfold tb. rewrite !st_u_other by discriminate. to_st0. vm_compute. apply Z.testbit_0_l.
    - unfold tb. rewrite !st_u_other by discriminate. to_st0. vm_compute. reflexivity.
  Qed.

  Lemma u_allow : run (pmpCheck (Physaddr (to_bits 34 16384)) 4 (Load Data) User) st_u = Some (None, st_u).
  Proof.
    refine (pmpCheck_user_of_pmp_ok st_u (r_pmpcfg0 cs_u) (r_pmpaddr0 cs_u) (r_pmpaddr1 cs_u) (r_pmpaddr2 cs_u) (r_pmpaddr3 cs_u)
      (to_bits 34 16384) 4 (Load Data) Spec.Machine.Load (E_Load_Access_Fault tt) u_pmp_rel _ _ _ _).
    - lia.
    - left. split; reflexivity.
    - reflexivity.
    - vm_compute. reflexivity.
  Qed.

  Lemma u_deny : run (pmpCheck (Physaddr (to_bits 34 256)) 4 (Load Data) User) st_u = Some (Some (E_Load_Access_Fault tt), st_u).
  Proof.
    refine (pmpCheck_user_deny st_u (r_pmpcfg0 cs_u) (r_pmpaddr0 cs_u) (r_pmpaddr1 cs_u) (r_pmpaddr2 cs_u) (r_pmpaddr3 cs_u)
      (to_bits 34 256) 4 (Load Data) Spec.Machine.Load (E_Load_Access_Fault tt) u_pmp_rel u_hi_off _ _ _ _).
    - lia.
    - left. split; reflexivity.
    - reflexivity.
    - vm_compute. reflexivity.
  Qed.

  Lemma u_pma (a: Z) : matching_pma_region (st_u pma_regions) (Physaddr (to_bits 34 a)) 4 = Some ram_region
    -> (ram_region.(PMA_Region_attributes)).(PMA_readable) = true.
  Proof. intros _. reflexivity. Qed.

  Lemma u_pma_16384 : matching_pma_region (st_u pma_regions) (Physaddr (to_bits 34 16384)) 4 = Some ram_region.
  Proof. rewrite u_regions. vm_compute. reflexivity. Qed.

  Lemma u_pma_256 : matching_pma_region (st_u pma_regions) (Physaddr (to_bits 34 256)) 4 = Some ram_region.
  Proof. rewrite u_regions. vm_compute. reflexivity. Qed.
End UMode.

