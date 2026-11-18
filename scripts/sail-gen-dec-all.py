#!/usr/bin/env python3
"""Engendre proofs/sail/SailDecAll.v : le décodeur [encdec_backwards] du modèle Sail rend [ILLEGAL w] pour tout mot [w] dont l'opcode (bits 6..0) n'est
utilisé par aucune des instructions traitées (lemme [ill_all]), en une seule preuve au lieu d'une cellule par opcode.

Pièces : [ILL] (les 117 opcodes), [ill_op], lemmes qui écartent une comparaison d'opcode ou d'un mot entier quand l'opcode est dans [ILL] ;
lemmes « le décodeur d'opérande réussit quand son [_matches] est vrai » (un par décodeur monadique qui apparaît dans une clause d'extension absente) ;
lemmes « la fonction de validité rend faux » (extensions F, D, V, A absentes) ; [skip_block'] et [skip_last'] (saut d'une clause par [eapply] : une
réécriture reparcourt tout le terme à chaque clause, quadratique).

Usage : sail-gen-dec-all.py > proofs/sail/SailDecAll.v
"""
import re, sys

HANDLED = {0x33, 0x13, 0x37, 0x17, 0x63, 0x6F, 0x67, 0x03, 0x23, 0x0F, 0x73}
ILL = [op for op in range(128) if op not in HANDLED]

DECODERS = """encdec_rounding_mode_backwards encdec_vlewidth_backwards encdec_indexed_mop_backwards encdec_nfields_pow2_forwards encdec_zvabd_vabd_func6_backwards
encdec_zvabd_vwabda_func6_backwards encdec_csrop_backwards encdec_cbop_zicbop_backwards encdec_ntl_backwards encdec_uop_backwards encdec_amoop_backwards
width_enc_wide_backwards encdec_mul_op_backwards encdec_vvfunct6_backwards encdec_nvsfunct6_backwards encdec_nvfunct6_backwards encdec_vxfunct6_backwards
encdec_nxsfunct6_backwards encdec_nxfunct6_backwards encdec_vxsgfunct6_backwards encdec_vifunct6_backwards encdec_nisfunct6_backwards encdec_nifunct6_backwards
encdec_visgfunct6_backwards encdec_nreg_forwards encdec_mvvfunct6_backwards encdec_mvvmafunct6_backwards encdec_wvvfunct6_backwards encdec_wvfunct6_backwards
encdec_wmvvfunct6_backwards vext_vs1_backwards encdec_mvxfunct6_backwards encdec_mvxmafunct6_backwards encdec_wvxfunct6_backwards encdec_wxfunct6_backwards
encdec_wmvxfunct6_backwards encdec_fvvfunct6_backwards encdec_fvvmafunct6_backwards encdec_fwvvfunct6_backwards encdec_fwvvmafunct6_backwards
encdec_fwvfunct6_backwards encdec_vfunary0_vs1_backwards encdec_vfwunary0_vs1_backwards encdec_vfnunary0_vs1_backwards encdec_vfunary1_vs1_backwards
encdec_fvffunct6_backwards encdec_fvfmafunct6_backwards encdec_fwvffunct6_backwards encdec_fwvfmafunct6_backwards encdec_fwffunct6_backwards
encdec_lsop_backwards encdec_mmfunct6_backwards encdec_vvmfunct6_backwards encdec_vvmcfunct6_backwards encdec_vvmsfunct6_backwards encdec_vvcmpfunct6_backwards
encdec_vxmfunct6_backwards encdec_vxmcfunct6_backwards encdec_vxmsfunct6_backwards encdec_vxcmpfunct6_backwards encdec_vimfunct6_backwards
encdec_vimcfunct6_backwards encdec_vimsfunct6_backwards encdec_vicmpfunct6_backwards encdec_fvvmfunct6_backwards encdec_fvfmfunct6_backwards
encdec_rivvfunct6_backwards encdec_rmvvfunct6_backwards encdec_rfvvfunct6_backwards encdec_rfwvvfunct6_backwards encdec_vaesdf_backwards
encdec_vaesdm_backwards encdec_vaesef_backwards encdec_vaesem_backwards encdec_vsha2_backwards encdec_wrsop_backwards encdec_zicondop_backwards
encdec_cbop_backwards encdec_zilx_mode_backwards""".split()

lst = '; '.join('0x%02X' % v for v in ILL)
dec_lemmas = []
names = []
for d in DECODERS:
    base = re.sub('_(backwards|forwards)$', '', d)
    dec_lemmas.append("Lemma %s_ex (st: sstate) x : %s_matches x = true -> exists v, run (%s x) st = Some (v, st).\n"
                      "Proof. unfold %s_matches, %s. dec_ex_tac. Qed." % (base, d, d, d, d))
    names.append(base + '_ex')

TEXT = r'''(** * Décodage de Sail : tout mot d'opcode non traité est illégal (engendré par scripts/sail-gen-dec-all.py)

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

%(dec_lemmas)s

Create HintDb decex.
#[global] Hint Resolve %(names)s : decex.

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

Definition ILL : list Z := [%(lst)s].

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
'''
sys.stdout.write(TEXT % dict(dec_lemmas="\n\n".join(dec_lemmas), names=" ".join(names), lst=lst))
