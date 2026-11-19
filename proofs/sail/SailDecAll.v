(** * Décodage de Sail : tout mot d'opcode non traité est illégal (engendré par scripts/sail-gen-dec-all.py)

    [ill_all] : pour tout mot [w] dont les sept bits bas sont dans [ILL] (les 117 opcodes qu'aucune instruction traitée n'utilise),
    [encdec_backwards w] rend [ILLEGAL w] sans changer l'état.  Une seule preuve pour tous ces opcodes : [pre] (dépliage et extensions
    absentes) puis un saut de clause par [eapply] de [skip_block'] ; une clause est écartée parce que son opcode n'est pas le bon
    (lemmes [set_false_*]) ou parce qu'une extension est absente ([skip_ext], avec les lemmes « le décodeur d'opérande réussit » et
    « la fonction de validité rend faux »).

    Axiomes : aucun. *)

Set Default Timeout 1800.
From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailDecode.
Import Defs.
Local Open Scope Z_scope.

(** ** Les décodeurs d'opérande réussissent quand leur [_matches] est vrai *)

Ltac dec_ex_tac :=
  intros H;
  repeat (match goal with
    | |- context [if ?c then _ else _] => destruct c eqn:?E
    | H0: context [if ?c then _ else _] |- _ => destruct c eqn:?E
    end);
  first [ discriminate | (eexists; reflexivity) | idtac ].

Lemma encdec_rounding_mode_ex (st: sstate) x : encdec_rounding_mode_backwards_matches x = true -> exists v, run (encdec_rounding_mode_backwards x) st = Some (v, st).
Proof. unfold encdec_rounding_mode_backwards_matches, encdec_rounding_mode_backwards. dec_ex_tac. Qed.

Lemma encdec_vlewidth_ex (st: sstate) x : encdec_vlewidth_backwards_matches x = true -> exists v, run (encdec_vlewidth_backwards x) st = Some (v, st).
Proof. unfold encdec_vlewidth_backwards_matches, encdec_vlewidth_backwards. dec_ex_tac. Qed.

Lemma encdec_indexed_mop_ex (st: sstate) x : encdec_indexed_mop_backwards_matches x = true -> exists v, run (encdec_indexed_mop_backwards x) st = Some (v, st).
Proof. unfold encdec_indexed_mop_backwards_matches, encdec_indexed_mop_backwards. dec_ex_tac. Qed.

Lemma encdec_nfields_pow2_ex (st: sstate) x : encdec_nfields_pow2_forwards_matches x = true -> exists v, run (encdec_nfields_pow2_forwards x) st = Some (v, st).
Proof. unfold encdec_nfields_pow2_forwards_matches, encdec_nfields_pow2_forwards. dec_ex_tac. Qed.

Lemma encdec_zvabd_vabd_func6_ex (st: sstate) x : encdec_zvabd_vabd_func6_backwards_matches x = true -> exists v, run (encdec_zvabd_vabd_func6_backwards x) st = Some (v, st).
Proof. unfold encdec_zvabd_vabd_func6_backwards_matches, encdec_zvabd_vabd_func6_backwards. dec_ex_tac. Qed.

Lemma encdec_zvabd_vwabda_func6_ex (st: sstate) x : encdec_zvabd_vwabda_func6_backwards_matches x = true -> exists v, run (encdec_zvabd_vwabda_func6_backwards x) st = Some (v, st).
Proof. unfold encdec_zvabd_vwabda_func6_backwards_matches, encdec_zvabd_vwabda_func6_backwards. dec_ex_tac. Qed.

Lemma encdec_csrop_ex (st: sstate) x : encdec_csrop_backwards_matches x = true -> exists v, run (encdec_csrop_backwards x) st = Some (v, st).
Proof. unfold encdec_csrop_backwards_matches, encdec_csrop_backwards. dec_ex_tac. Qed.

Lemma encdec_cbop_zicbop_ex (st: sstate) x : encdec_cbop_zicbop_backwards_matches x = true -> exists v, run (encdec_cbop_zicbop_backwards x) st = Some (v, st).
Proof. unfold encdec_cbop_zicbop_backwards_matches, encdec_cbop_zicbop_backwards. dec_ex_tac. Qed.

Lemma encdec_ntl_ex (st: sstate) x : encdec_ntl_backwards_matches x = true -> exists v, run (encdec_ntl_backwards x) st = Some (v, st).
Proof. unfold encdec_ntl_backwards_matches, encdec_ntl_backwards. dec_ex_tac. Qed.

Lemma encdec_uop_ex (st: sstate) x : encdec_uop_backwards_matches x = true -> exists v, run (encdec_uop_backwards x) st = Some (v, st).
Proof. unfold encdec_uop_backwards_matches, encdec_uop_backwards. dec_ex_tac. Qed.

Lemma encdec_amoop_ex (st: sstate) x : encdec_amoop_backwards_matches x = true -> exists v, run (encdec_amoop_backwards x) st = Some (v, st).
Proof. unfold encdec_amoop_backwards_matches, encdec_amoop_backwards. dec_ex_tac. Qed.

Lemma width_enc_wide_ex (st: sstate) x : width_enc_wide_backwards_matches x = true -> exists v, run (width_enc_wide_backwards x) st = Some (v, st).
Proof. unfold width_enc_wide_backwards_matches, width_enc_wide_backwards. dec_ex_tac. Qed.

Lemma encdec_mul_op_ex (st: sstate) x : encdec_mul_op_backwards_matches x = true -> exists v, run (encdec_mul_op_backwards x) st = Some (v, st).
Proof. unfold encdec_mul_op_backwards_matches, encdec_mul_op_backwards. dec_ex_tac. Qed.

Lemma encdec_vvfunct6_ex (st: sstate) x : encdec_vvfunct6_backwards_matches x = true -> exists v, run (encdec_vvfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_vvfunct6_backwards_matches, encdec_vvfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_nvsfunct6_ex (st: sstate) x : encdec_nvsfunct6_backwards_matches x = true -> exists v, run (encdec_nvsfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_nvsfunct6_backwards_matches, encdec_nvsfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_nvfunct6_ex (st: sstate) x : encdec_nvfunct6_backwards_matches x = true -> exists v, run (encdec_nvfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_nvfunct6_backwards_matches, encdec_nvfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_vxfunct6_ex (st: sstate) x : encdec_vxfunct6_backwards_matches x = true -> exists v, run (encdec_vxfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_vxfunct6_backwards_matches, encdec_vxfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_nxsfunct6_ex (st: sstate) x : encdec_nxsfunct6_backwards_matches x = true -> exists v, run (encdec_nxsfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_nxsfunct6_backwards_matches, encdec_nxsfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_nxfunct6_ex (st: sstate) x : encdec_nxfunct6_backwards_matches x = true -> exists v, run (encdec_nxfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_nxfunct6_backwards_matches, encdec_nxfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_vxsgfunct6_ex (st: sstate) x : encdec_vxsgfunct6_backwards_matches x = true -> exists v, run (encdec_vxsgfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_vxsgfunct6_backwards_matches, encdec_vxsgfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_vifunct6_ex (st: sstate) x : encdec_vifunct6_backwards_matches x = true -> exists v, run (encdec_vifunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_vifunct6_backwards_matches, encdec_vifunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_nisfunct6_ex (st: sstate) x : encdec_nisfunct6_backwards_matches x = true -> exists v, run (encdec_nisfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_nisfunct6_backwards_matches, encdec_nisfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_nifunct6_ex (st: sstate) x : encdec_nifunct6_backwards_matches x = true -> exists v, run (encdec_nifunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_nifunct6_backwards_matches, encdec_nifunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_visgfunct6_ex (st: sstate) x : encdec_visgfunct6_backwards_matches x = true -> exists v, run (encdec_visgfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_visgfunct6_backwards_matches, encdec_visgfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_nreg_ex (st: sstate) x : encdec_nreg_forwards_matches x = true -> exists v, run (encdec_nreg_forwards x) st = Some (v, st).
Proof. unfold encdec_nreg_forwards_matches, encdec_nreg_forwards. dec_ex_tac. Qed.

Lemma encdec_mvvfunct6_ex (st: sstate) x : encdec_mvvfunct6_backwards_matches x = true -> exists v, run (encdec_mvvfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_mvvfunct6_backwards_matches, encdec_mvvfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_mvvmafunct6_ex (st: sstate) x : encdec_mvvmafunct6_backwards_matches x = true -> exists v, run (encdec_mvvmafunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_mvvmafunct6_backwards_matches, encdec_mvvmafunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_wvvfunct6_ex (st: sstate) x : encdec_wvvfunct6_backwards_matches x = true -> exists v, run (encdec_wvvfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_wvvfunct6_backwards_matches, encdec_wvvfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_wvfunct6_ex (st: sstate) x : encdec_wvfunct6_backwards_matches x = true -> exists v, run (encdec_wvfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_wvfunct6_backwards_matches, encdec_wvfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_wmvvfunct6_ex (st: sstate) x : encdec_wmvvfunct6_backwards_matches x = true -> exists v, run (encdec_wmvvfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_wmvvfunct6_backwards_matches, encdec_wmvvfunct6_backwards. dec_ex_tac. Qed.

Lemma vext_vs1_ex (st: sstate) x : vext_vs1_backwards_matches x = true -> exists v, run (vext_vs1_backwards x) st = Some (v, st).
Proof. unfold vext_vs1_backwards_matches, vext_vs1_backwards. dec_ex_tac. Qed.

Lemma encdec_mvxfunct6_ex (st: sstate) x : encdec_mvxfunct6_backwards_matches x = true -> exists v, run (encdec_mvxfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_mvxfunct6_backwards_matches, encdec_mvxfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_mvxmafunct6_ex (st: sstate) x : encdec_mvxmafunct6_backwards_matches x = true -> exists v, run (encdec_mvxmafunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_mvxmafunct6_backwards_matches, encdec_mvxmafunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_wvxfunct6_ex (st: sstate) x : encdec_wvxfunct6_backwards_matches x = true -> exists v, run (encdec_wvxfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_wvxfunct6_backwards_matches, encdec_wvxfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_wxfunct6_ex (st: sstate) x : encdec_wxfunct6_backwards_matches x = true -> exists v, run (encdec_wxfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_wxfunct6_backwards_matches, encdec_wxfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_wmvxfunct6_ex (st: sstate) x : encdec_wmvxfunct6_backwards_matches x = true -> exists v, run (encdec_wmvxfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_wmvxfunct6_backwards_matches, encdec_wmvxfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_fvvfunct6_ex (st: sstate) x : encdec_fvvfunct6_backwards_matches x = true -> exists v, run (encdec_fvvfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_fvvfunct6_backwards_matches, encdec_fvvfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_fvvmafunct6_ex (st: sstate) x : encdec_fvvmafunct6_backwards_matches x = true -> exists v, run (encdec_fvvmafunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_fvvmafunct6_backwards_matches, encdec_fvvmafunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_fwvvfunct6_ex (st: sstate) x : encdec_fwvvfunct6_backwards_matches x = true -> exists v, run (encdec_fwvvfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_fwvvfunct6_backwards_matches, encdec_fwvvfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_fwvvmafunct6_ex (st: sstate) x : encdec_fwvvmafunct6_backwards_matches x = true -> exists v, run (encdec_fwvvmafunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_fwvvmafunct6_backwards_matches, encdec_fwvvmafunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_fwvfunct6_ex (st: sstate) x : encdec_fwvfunct6_backwards_matches x = true -> exists v, run (encdec_fwvfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_fwvfunct6_backwards_matches, encdec_fwvfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_vfunary0_vs1_ex (st: sstate) x : encdec_vfunary0_vs1_backwards_matches x = true -> exists v, run (encdec_vfunary0_vs1_backwards x) st = Some (v, st).
Proof. unfold encdec_vfunary0_vs1_backwards_matches, encdec_vfunary0_vs1_backwards. dec_ex_tac. Qed.

Lemma encdec_vfwunary0_vs1_ex (st: sstate) x : encdec_vfwunary0_vs1_backwards_matches x = true -> exists v, run (encdec_vfwunary0_vs1_backwards x) st = Some (v, st).
Proof. unfold encdec_vfwunary0_vs1_backwards_matches, encdec_vfwunary0_vs1_backwards. dec_ex_tac. Qed.

Lemma encdec_vfnunary0_vs1_ex (st: sstate) x : encdec_vfnunary0_vs1_backwards_matches x = true -> exists v, run (encdec_vfnunary0_vs1_backwards x) st = Some (v, st).
Proof. unfold encdec_vfnunary0_vs1_backwards_matches, encdec_vfnunary0_vs1_backwards. dec_ex_tac. Qed.

Lemma encdec_vfunary1_vs1_ex (st: sstate) x : encdec_vfunary1_vs1_backwards_matches x = true -> exists v, run (encdec_vfunary1_vs1_backwards x) st = Some (v, st).
Proof. unfold encdec_vfunary1_vs1_backwards_matches, encdec_vfunary1_vs1_backwards. dec_ex_tac. Qed.

Lemma encdec_fvffunct6_ex (st: sstate) x : encdec_fvffunct6_backwards_matches x = true -> exists v, run (encdec_fvffunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_fvffunct6_backwards_matches, encdec_fvffunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_fvfmafunct6_ex (st: sstate) x : encdec_fvfmafunct6_backwards_matches x = true -> exists v, run (encdec_fvfmafunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_fvfmafunct6_backwards_matches, encdec_fvfmafunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_fwvffunct6_ex (st: sstate) x : encdec_fwvffunct6_backwards_matches x = true -> exists v, run (encdec_fwvffunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_fwvffunct6_backwards_matches, encdec_fwvffunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_fwvfmafunct6_ex (st: sstate) x : encdec_fwvfmafunct6_backwards_matches x = true -> exists v, run (encdec_fwvfmafunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_fwvfmafunct6_backwards_matches, encdec_fwvfmafunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_fwffunct6_ex (st: sstate) x : encdec_fwffunct6_backwards_matches x = true -> exists v, run (encdec_fwffunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_fwffunct6_backwards_matches, encdec_fwffunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_lsop_ex (st: sstate) x : encdec_lsop_backwards_matches x = true -> exists v, run (encdec_lsop_backwards x) st = Some (v, st).
Proof. unfold encdec_lsop_backwards_matches, encdec_lsop_backwards. dec_ex_tac. Qed.

Lemma encdec_mmfunct6_ex (st: sstate) x : encdec_mmfunct6_backwards_matches x = true -> exists v, run (encdec_mmfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_mmfunct6_backwards_matches, encdec_mmfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_vvmfunct6_ex (st: sstate) x : encdec_vvmfunct6_backwards_matches x = true -> exists v, run (encdec_vvmfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_vvmfunct6_backwards_matches, encdec_vvmfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_vvmcfunct6_ex (st: sstate) x : encdec_vvmcfunct6_backwards_matches x = true -> exists v, run (encdec_vvmcfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_vvmcfunct6_backwards_matches, encdec_vvmcfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_vvmsfunct6_ex (st: sstate) x : encdec_vvmsfunct6_backwards_matches x = true -> exists v, run (encdec_vvmsfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_vvmsfunct6_backwards_matches, encdec_vvmsfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_vvcmpfunct6_ex (st: sstate) x : encdec_vvcmpfunct6_backwards_matches x = true -> exists v, run (encdec_vvcmpfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_vvcmpfunct6_backwards_matches, encdec_vvcmpfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_vxmfunct6_ex (st: sstate) x : encdec_vxmfunct6_backwards_matches x = true -> exists v, run (encdec_vxmfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_vxmfunct6_backwards_matches, encdec_vxmfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_vxmcfunct6_ex (st: sstate) x : encdec_vxmcfunct6_backwards_matches x = true -> exists v, run (encdec_vxmcfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_vxmcfunct6_backwards_matches, encdec_vxmcfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_vxmsfunct6_ex (st: sstate) x : encdec_vxmsfunct6_backwards_matches x = true -> exists v, run (encdec_vxmsfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_vxmsfunct6_backwards_matches, encdec_vxmsfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_vxcmpfunct6_ex (st: sstate) x : encdec_vxcmpfunct6_backwards_matches x = true -> exists v, run (encdec_vxcmpfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_vxcmpfunct6_backwards_matches, encdec_vxcmpfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_vimfunct6_ex (st: sstate) x : encdec_vimfunct6_backwards_matches x = true -> exists v, run (encdec_vimfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_vimfunct6_backwards_matches, encdec_vimfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_vimcfunct6_ex (st: sstate) x : encdec_vimcfunct6_backwards_matches x = true -> exists v, run (encdec_vimcfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_vimcfunct6_backwards_matches, encdec_vimcfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_vimsfunct6_ex (st: sstate) x : encdec_vimsfunct6_backwards_matches x = true -> exists v, run (encdec_vimsfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_vimsfunct6_backwards_matches, encdec_vimsfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_vicmpfunct6_ex (st: sstate) x : encdec_vicmpfunct6_backwards_matches x = true -> exists v, run (encdec_vicmpfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_vicmpfunct6_backwards_matches, encdec_vicmpfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_fvvmfunct6_ex (st: sstate) x : encdec_fvvmfunct6_backwards_matches x = true -> exists v, run (encdec_fvvmfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_fvvmfunct6_backwards_matches, encdec_fvvmfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_fvfmfunct6_ex (st: sstate) x : encdec_fvfmfunct6_backwards_matches x = true -> exists v, run (encdec_fvfmfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_fvfmfunct6_backwards_matches, encdec_fvfmfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_rivvfunct6_ex (st: sstate) x : encdec_rivvfunct6_backwards_matches x = true -> exists v, run (encdec_rivvfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_rivvfunct6_backwards_matches, encdec_rivvfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_rmvvfunct6_ex (st: sstate) x : encdec_rmvvfunct6_backwards_matches x = true -> exists v, run (encdec_rmvvfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_rmvvfunct6_backwards_matches, encdec_rmvvfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_rfvvfunct6_ex (st: sstate) x : encdec_rfvvfunct6_backwards_matches x = true -> exists v, run (encdec_rfvvfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_rfvvfunct6_backwards_matches, encdec_rfvvfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_rfwvvfunct6_ex (st: sstate) x : encdec_rfwvvfunct6_backwards_matches x = true -> exists v, run (encdec_rfwvvfunct6_backwards x) st = Some (v, st).
Proof. unfold encdec_rfwvvfunct6_backwards_matches, encdec_rfwvvfunct6_backwards. dec_ex_tac. Qed.

Lemma encdec_vaesdf_ex (st: sstate) x : encdec_vaesdf_backwards_matches x = true -> exists v, run (encdec_vaesdf_backwards x) st = Some (v, st).
Proof. unfold encdec_vaesdf_backwards_matches, encdec_vaesdf_backwards. dec_ex_tac. Qed.

Lemma encdec_vaesdm_ex (st: sstate) x : encdec_vaesdm_backwards_matches x = true -> exists v, run (encdec_vaesdm_backwards x) st = Some (v, st).
Proof. unfold encdec_vaesdm_backwards_matches, encdec_vaesdm_backwards. dec_ex_tac. Qed.

Lemma encdec_vaesef_ex (st: sstate) x : encdec_vaesef_backwards_matches x = true -> exists v, run (encdec_vaesef_backwards x) st = Some (v, st).
Proof. unfold encdec_vaesef_backwards_matches, encdec_vaesef_backwards. dec_ex_tac. Qed.

Lemma encdec_vaesem_ex (st: sstate) x : encdec_vaesem_backwards_matches x = true -> exists v, run (encdec_vaesem_backwards x) st = Some (v, st).
Proof. unfold encdec_vaesem_backwards_matches, encdec_vaesem_backwards. dec_ex_tac. Qed.

Lemma encdec_vsha2_ex (st: sstate) x : encdec_vsha2_backwards_matches x = true -> exists v, run (encdec_vsha2_backwards x) st = Some (v, st).
Proof. unfold encdec_vsha2_backwards_matches, encdec_vsha2_backwards. dec_ex_tac. Qed.

Lemma encdec_wrsop_ex (st: sstate) x : encdec_wrsop_backwards_matches x = true -> exists v, run (encdec_wrsop_backwards x) st = Some (v, st).
Proof. unfold encdec_wrsop_backwards_matches, encdec_wrsop_backwards. dec_ex_tac. Qed.

Lemma encdec_zicondop_ex (st: sstate) x : encdec_zicondop_backwards_matches x = true -> exists v, run (encdec_zicondop_backwards x) st = Some (v, st).
Proof. unfold encdec_zicondop_backwards_matches, encdec_zicondop_backwards. dec_ex_tac. Qed.

Lemma encdec_cbop_ex (st: sstate) x : encdec_cbop_backwards_matches x = true -> exists v, run (encdec_cbop_backwards x) st = Some (v, st).
Proof. unfold encdec_cbop_backwards_matches, encdec_cbop_backwards. dec_ex_tac. Qed.

Lemma encdec_zilx_mode_ex (st: sstate) x : encdec_zilx_mode_backwards_matches x = true -> exists v, run (encdec_zilx_mode_backwards x) st = Some (v, st).
Proof. unfold encdec_zilx_mode_backwards_matches, encdec_zilx_mode_backwards. dec_ex_tac. Qed.

Create HintDb decex.
#[global] Hint Resolve encdec_rounding_mode_ex encdec_vlewidth_ex encdec_indexed_mop_ex encdec_nfields_pow2_ex encdec_zvabd_vabd_func6_ex encdec_zvabd_vwabda_func6_ex encdec_csrop_ex encdec_cbop_zicbop_ex encdec_ntl_ex encdec_uop_ex encdec_amoop_ex width_enc_wide_ex encdec_mul_op_ex encdec_vvfunct6_ex encdec_nvsfunct6_ex encdec_nvfunct6_ex encdec_vxfunct6_ex encdec_nxsfunct6_ex encdec_nxfunct6_ex encdec_vxsgfunct6_ex encdec_vifunct6_ex encdec_nisfunct6_ex encdec_nifunct6_ex encdec_visgfunct6_ex encdec_nreg_ex encdec_mvvfunct6_ex encdec_mvvmafunct6_ex encdec_wvvfunct6_ex encdec_wvfunct6_ex encdec_wmvvfunct6_ex vext_vs1_ex encdec_mvxfunct6_ex encdec_mvxmafunct6_ex encdec_wvxfunct6_ex encdec_wxfunct6_ex encdec_wmvxfunct6_ex encdec_fvvfunct6_ex encdec_fvvmafunct6_ex encdec_fwvvfunct6_ex encdec_fwvvmafunct6_ex encdec_fwvfunct6_ex encdec_vfunary0_vs1_ex encdec_vfwunary0_vs1_ex encdec_vfnunary0_vs1_ex encdec_vfunary1_vs1_ex encdec_fvffunct6_ex encdec_fvfmafunct6_ex encdec_fwvffunct6_ex encdec_fwvfmafunct6_ex encdec_fwffunct6_ex encdec_lsop_ex encdec_mmfunct6_ex encdec_vvmfunct6_ex encdec_vvmcfunct6_ex encdec_vvmsfunct6_ex encdec_vvcmpfunct6_ex encdec_vxmfunct6_ex encdec_vxmcfunct6_ex encdec_vxmsfunct6_ex encdec_vxcmpfunct6_ex encdec_vimfunct6_ex encdec_vimcfunct6_ex encdec_vimsfunct6_ex encdec_vicmpfunct6_ex encdec_fvvmfunct6_ex encdec_fvfmfunct6_ex encdec_rivvfunct6_ex encdec_rmvvfunct6_ex encdec_rfvvfunct6_ex encdec_rfwvvfunct6_ex encdec_vaesdf_ex encdec_vaesdm_ex encdec_vaesef_ex encdec_vaesem_ex encdec_vsha2_ex encdec_wrsop_ex encdec_zicondop_ex encdec_cbop_ex encdec_zilx_mode_ex : decex.

(** ** Les fonctions de validité des extensions absentes rendent faux *)

Lemma amo_valid_false st w op rs2 rd : run (amo_encoding_valid w op rs2 rd) st = Some (false, st).
Proof.
  destruct rs2 as [r2]. destruct rd as [r3]. unfold amo_encoding_valid, and_boolM.
  destruct (generic_eq op AMOCAS); reflexivity.
Qed.

Lemma run_if_false (c: bool) st : run (if c then returnM false else returnm false) st = Some (false, st). Proof. destruct c; reflexivity. Qed.

Lemma haveSingleFPU_false st : run (haveSingleFPU tt) st = Some (false, st). Proof. reflexivity. Qed.
Lemma haveHalfFPU_false st : run (haveHalfFPU tt) st = Some (false, st). Proof. reflexivity. Qed.
Lemma haveHalfMin_false st : run (haveHalfMin tt) st = Some (false, st). Proof. reflexivity. Qed.
Lemma float_ls_false st w : run (float_load_store_width_supported w) st = Some (false, st).
Proof. unfold float_load_store_width_supported. destruct (Z.eqb w 1); [reflexivity|]. destruct (Z.eqb w 2); [reflexivity|]. destruct (Z.eqb w 4); reflexivity. Qed.
Lemma valid_widening_false st c : run (valid_widening_fp_conversion c) st = Some (false, st). Proof. destruct c; reflexivity. Qed.
Lemma valid_narrowing_false st c : run (valid_narrowing_fp_conversion c) st = Some (false, st). Proof. destruct c; reflexivity. Qed.

(** ** L'ensemble des opcodes non traités *)

Definition ILL : list Z := [0x00; 0x01; 0x02; 0x04; 0x05; 0x06; 0x07; 0x08; 0x09; 0x0A; 0x0B; 0x0C; 0x0D; 0x0E; 0x10; 0x11; 0x12; 0x14; 0x15; 0x16; 0x18; 0x19; 0x1A; 0x1B; 0x1C; 0x1D; 0x1E; 0x1F; 0x20; 0x21; 0x22; 0x24; 0x25; 0x26; 0x27; 0x28; 0x29; 0x2A; 0x2B; 0x2C; 0x2D; 0x2E; 0x2F; 0x30; 0x31; 0x32; 0x34; 0x35; 0x36; 0x38; 0x39; 0x3A; 0x3B; 0x3C; 0x3D; 0x3E; 0x3F; 0x40; 0x41; 0x42; 0x43; 0x44; 0x45; 0x46; 0x47; 0x48; 0x49; 0x4A; 0x4B; 0x4C; 0x4D; 0x4E; 0x4F; 0x50; 0x51; 0x52; 0x53; 0x54; 0x55; 0x56; 0x57; 0x58; 0x59; 0x5A; 0x5B; 0x5C; 0x5D; 0x5E; 0x5F; 0x60; 0x61; 0x62; 0x64; 0x65; 0x66; 0x68; 0x69; 0x6A; 0x6B; 0x6C; 0x6D; 0x6E; 0x70; 0x71; 0x72; 0x74; 0x75; 0x76; 0x77; 0x78; 0x79; 0x7A; 0x7B; 0x7C; 0x7D; 0x7E; 0x7F].

Definition in_set (S: list Z) (w: mword 32) : Prop := In (uint w mod 128) S.

Definition ill_op (w: mword 32) : Prop := in_set ILL w.

Lemma uint_sl60 (w: mword 32) : uint (subrange_vec_dec w 6 0 : mword (6 - 0 + 1)) = uint w mod 128.
Proof.
  rewrite (uint_subrange w 6 0 ltac:(lia) ltac:(lia)). change (6 - 0 + 1) with 7. rewrite Z.shiftr_0_r. reflexivity.
Qed.

Lemma set_false_60 S (w: mword 32) (K: mword 7) : in_set S w -> existsb (Z.eqb (uint K)) S = false ->
  @eq_vec 7 (subrange_vec_dec w 6 0) K = false.
Proof.
  intros Hs Hb. destruct (@eq_vec 7 (subrange_vec_dec w 6 0) K) eqn:E; [|reflexivity].
  exfalso. apply eq_vec_true_iff in E. unfold in_set in Hs.
  assert (Hu: uint w mod 128 = uint K).
  { rewrite <- (uint_sl60 w). exact (f_equal (fun x => uint x) E). }
  rewrite Hu in Hs.
  assert (existsb (Z.eqb (uint K)) S = true) by (apply existsb_exists; exists (uint K); split; [exact Hs | apply Z.eqb_refl]).
  congruence.
Qed.

Lemma set_false_60b S (w: mword 32) (K: mword (6 - 0 + 1)) : in_set S w -> existsb (Z.eqb (uint K)) S = false ->
  eq_vec (subrange_vec_dec w 6 0) K = false.
Proof. intros Hs Hb. exact (set_false_60 S w K Hs Hb). Qed.

Lemma sub60_mw (w: mword 32) : subrange_vec_dec w 6 0 = @mword_of_int 7 (uint w mod 128).
Proof.
  apply mw_ext_gen. rewrite uint_of_int by lia. change (2 ^ 7) with 128. rewrite Z.mod_mod by lia.
  exact (uint_sl60 w).
Qed.

Lemma matches_false S (f: mword 7 -> bool) (w: mword 32) : in_set S w ->
  forallb (fun z => negb (f (@mword_of_int 7 z))) S = true -> f (subrange_vec_dec w 6 0) = false.
Proof.
  intros Hs Hb. rewrite sub60_mw. unfold in_set in Hs.
  pose proof (proj1 (forallb_forall _ _) Hb _ Hs) as H. apply Bool.negb_true_iff in H. exact H.
Qed.

Lemma set_false_w S (w K: mword 32) : in_set S w -> existsb (Z.eqb (uint K mod 128)) S = false -> eq_vec w K = false.
Proof.
  intros Hs Hb. destruct (eq_vec w K) eqn:E; [|reflexivity].
  exfalso. apply eq_vec_true_iff in E. subst K. unfold in_set in Hs.
  assert (existsb (Z.eqb (uint w mod 128)) S = true) by (apply existsb_exists; exists (uint w mod 128); split; [exact Hs | apply Z.eqb_refl]).
  congruence.
Qed.

Lemma set_false_h S (w: mword 32) (hi: Z) (K: mword (hi - 0 + 1)) : 6 <= hi <= 31 -> in_set S w -> existsb (Z.eqb (uint K mod 128)) S = false ->
  eq_vec (subrange_vec_dec w hi 0) K = false.
Proof.
  intros Hh Hs Hb. destruct (eq_vec (subrange_vec_dec w hi 0) K) eqn:E; [|reflexivity].
  exfalso. apply eq_vec_true_iff in E.
  assert (Hu: uint w mod 2 ^ (hi - 0 + 1) = uint K).
  { rewrite <- (f_equal (fun x => uint x) E). rewrite (uint_subrange w hi 0 ltac:(lia) ltac:(lia)). rewrite Z.shiftr_0_r. reflexivity. }
  unfold in_set in Hs.
  assert (Hm: uint w mod 128 = uint K mod 128).
  { rewrite <- Hu. rewrite Z.mod_mod_divide; [reflexivity|].
    exists (2 ^ (hi - 6)). replace (hi - 0 + 1) with (7 + (hi - 6)) by lia.
    rewrite Z.pow_add_r by lia. change (2 ^ 7) with 128. apply Z.mul_comm. }
  rewrite Hm in Hs.
  assert (existsb (Z.eqb (uint K mod 128)) S = true) by (apply existsb_exists; exists (uint K mod 128); split; [exact Hs | apply Z.eqb_refl]).
  congruence.
Qed.

Ltac killS Hs :=
  lazymatch type of Hs with in_set ?S ?W =>
  repeat multimatch goal with
  | |- context [eq_vec W ?K] => rewrite (set_false_w S W K Hs ltac:(vm_compute; reflexivity))
  | |- context [eq_vec (subrange_vec_dec ?w ?hi 0) ?K] => rewrite (set_false_h S w hi K ltac:(lia) Hs ltac:(vm_compute; reflexivity))
  | |- context [@eq_vec 7 (subrange_vec_dec ?w 6 0) ?K] => rewrite (set_false_60 S w K Hs ltac:(vm_compute; reflexivity))
  | |- context [eq_vec (subrange_vec_dec ?w 6 0) ?K] => rewrite (set_false_60b S w K Hs ltac:(vm_compute; reflexivity))
  | |- context [?f (subrange_vec_dec ?w 6 0)] => rewrite (matches_false S f w Hs ltac:(vm_compute; reflexivity))
  end end.

Ltac pnS Hs := killS Hs; simpb2; reflexivity.

(** ** Saut d'une clause *)

Ltac dec_step :=
  match goal with
  | |- context [run (?d ?x >>= _) ?st] =>
      let E := fresh "E" in
      assert (E: exists v, run (d x) st = Some (v, st)) by eauto with decex;
      destruct E as [?v E]; rewrite run_bind, E; cbv beta iota
  end.

Ltac skip_ext :=
  cbv zeta; apply if_skip; intros Hc;
  rewrite ?Bool.andb_true_iff in Hc; repeat (match goal with H: _ /\ _ |- _ => destruct H end);
  repeat (first [ rewrite !reg_bw | rewrite bind_retm | progress bret
                | rewrite (run_bind (haveSingleFPU tt)) | rewrite (run_bind (haveHalfFPU tt)) | rewrite (run_bind (haveHalfMin tt))
                | rewrite (run_bind (float_load_store_width_supported _)) | rewrite (run_bind (amo_encoding_valid _ _ _ _))
                | rewrite (run_bind (valid_widening_fp_conversion _)) | rewrite (run_bind (valid_narrowing_fp_conversion _))
                | dec_step
                | rewrite run_if_false | rewrite amo_valid_false | rewrite haveSingleFPU_false | rewrite haveHalfFPU_false | rewrite haveHalfMin_false
                | rewrite float_ls_false | rewrite valid_widening_false | rewrite valid_narrowing_false
                | rewrite run_bind | rewrite run_ret | cbv beta iota ]);
  try apply run_ret.

Lemma skip_block' (M1: M (option instruction)) (K: M instruction) st R :
  run M1 st = Some (None, st) ->
  run K st = R ->
  run (M1 >>= (fun r => match r with Some x => returnM x | None => K end)) st = R.
Proof. intros H1 H2. rewrite run_bind, H1. exact H2. Qed.

Lemma skip_last' (M1: M (option instruction)) (d: instruction) st :
  run M1 st = Some (None, st) ->
  run (M1 >>= (fun r => returnM (match r with Some x => x | None => d end))) st = Some (d, st).
Proof. intros H. rewrite run_bind, H. cbv beta iota. apply run_ret. Qed.

Lemma ill_all (w: mword 32) (st: sstate) : in_set ILL w ->
  run (encdec_backwards w) st = Some (ILLEGAL w, st).
Proof.
  intros Hs. pre.
  repeat (eapply skip_block'; [first [pnS Hs | skip_cl | skip_ext] | ]).
  apply skip_last'; first [pnS Hs | skip_ext].
Qed.
