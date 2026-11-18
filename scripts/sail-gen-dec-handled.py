#!/usr/bin/env python3
"""Engendre les fichiers de la jonction décodage -> classe pour les opcodes traités :
  SailDecHLib.v      : tactiques et lemmes communs (parcours de la chaîne, séparation d'un bloc de clause) ;
  SailDecH_<XX>.v    : pour un opcode traité XX, [encdec_backwards w] rend une instruction de la classe [class_ast] pour tout mot d'opcode XX ;
  SailDecJunction.v  : [decode_junction] (les 128 opcodes : 117 par [SailDecAll.ill_all], 11 par SailDecH_<XX>).

Le parcours ne se sépare qu'aux clauses de même opcode : on saute les autres comme dans [SailDecAll], et à une clause de l'opcode on sépare
« le bloc rend une valeur » / « le bloc rend Some X, donc X est de la classe » / « le bloc rend None, la chaîne continue ».

Usage : sail-gen-dec-handled.py lib | XX | junction
"""
import sys

HANDLED = [0x03, 0x0F, 0x13, 0x17, 0x23, 0x33, 0x37, 0x63, 0x67, 0x6F, 0x73]

LIB = r'''(** * Jonction décodage -> classe : outils communs (engendré par scripts/sail-gen-dec-handled.py)

    Axiomes : aucun. *)

Set Default Timeout 1800.
From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailDecode Aizelin.Sail.SailDecAll Aizelin.Sail.SailDecCls.
Import Defs.
Local Open Scope Z_scope.

(** Décodeurs d'opérande des clauses des opcodes traités. *)
Lemma bop_ex (st: sstate) x : encdec_bop_backwards_matches x = true -> exists v, run (encdec_bop_backwards x) st = Some (v, st).
Proof. unfold encdec_bop_backwards_matches, encdec_bop_backwards. dec_ex_tac. Qed.
Lemma iop_ex (st: sstate) x : encdec_iop_backwards_matches x = true -> exists v, run (encdec_iop_backwards x) st = Some (v, st).
Proof. unfold encdec_iop_backwards_matches, encdec_iop_backwards. dec_ex_tac. Qed.
Lemma sop_ex (st: sstate) x : encdec_sop_backwards_matches x = true -> exists v, run (encdec_sop_backwards x) st = Some (v, st).
Proof. unfold encdec_sop_backwards_matches, encdec_sop_backwards. dec_ex_tac. Qed.
Lemma biop_ex (st: sstate) x : encdec_biop_backwards_matches x = true -> exists v, run (encdec_biop_backwards x) st = Some (v, st).
Proof. unfold encdec_biop_backwards_matches, encdec_biop_backwards. dec_ex_tac. Qed.
Lemma ceM_ex (st: sstate) : exists b, run (currentlyEnabled Ext_M) st = Some (b, st).
Proof. cbv. eexists. reflexivity. Qed.
Lemma mul_enabled_ex (st: sstate) :
  exists b, run (currentlyEnabled Ext_M >>= (fun l : bool => if l then returnm true else currentlyEnabled Ext_Zmmul)) st = Some (b, st).
Proof.
  rewrite run_bind. destruct (ceM_ex st) as [b Hb]. rewrite Hb. cbv beta iota. destruct b.
  - exists true. apply run_retm_t.
  - eexists. reflexivity.
Qed.
Lemma vms_false (st: sstate) : run (virtual_memory_supported tt) st = Some (false, st). Proof. reflexivity. Qed.
#[global] Hint Resolve bop_ex iop_ex sop_ex biop_ex ceM_ex mul_enabled_ex : decex.

Lemma skip_block_ex (M1: M (option instruction)) (K: M instruction) st (P: instruction -> Prop) :
  run M1 st = Some (None, st) ->
  (exists i, run K st = Some (i, st) /\ P i) ->
  exists i, run (M1 >>= (fun r => match r with Some x => returnM x | None => K end)) st = Some (i, st) /\ P i.
Proof. intros H1 H2. rewrite run_bind, H1. exact H2. Qed.

Lemma block_split2 (M1: M (option instruction)) (K: M instruction) st (P: instruction -> Prop) :
  (exists r, run M1 st = Some (r, st)) ->
  (forall X, run M1 st = Some (Some X, st) -> P X) ->
  (run M1 st = Some (None, st) -> exists i, run K st = Some (i, st) /\ P i) ->
  exists i, run (M1 >>= (fun r => match r with Some x => returnM x | None => K end)) st = Some (i, st) /\ P i.
Proof.
  intros [r Hr] H1 H2. rewrite run_bind, Hr. destruct r as [X|].
  - cbv beta iota. exists X. split; [apply run_ret | exact (H1 X Hr)].
  - exact (H2 Hr).
Qed.

Lemma skip_last_ex (M1: M (option instruction)) (d: instruction) st (P: instruction -> Prop) :
  P d -> run M1 st = Some (None, st) ->
  exists i, run (M1 >>= (fun r => returnM (match r with Some x => x | None => d end))) st = Some (i, st) /\ P i.
Proof. intros HP H. rewrite run_bind, H. cbv beta iota. exists d. split; [apply run_ret | exact HP]. Qed.

(** Largeurs des chargements et rangements. *)
Lemma width_enc_vals (x: mword 2) : width_enc_backwards x = 1 \/ width_enc_backwards x = 2 \/ width_enc_backwards x = 4 \/ width_enc_backwards x = 8.
Proof. unfold width_enc_backwards. repeat (destruct (eq_vec _ _)); auto. Qed.

Lemma valid_load_ww (w: Z) (u: bool) : (w = 1 \/ w = 2 \/ w = 4 \/ w = 8) -> valid_load_encdec w u = true -> ww_handled w.
Proof.
  intros H Hv. unfold ww_handled. destruct H as [-> | [-> | [-> | ->]]]; auto.
  unfold valid_load_encdec, xlen_bytes in Hv. cbn in Hv. destruct u; discriminate Hv.
Qed.

Lemma store_ww (w: Z) : (w = 1 \/ w = 2 \/ w = 4 \/ w = 8) -> (w <=? xlen_bytes) = true -> ww_handled w.
Proof.
  intros H Hv. unfold ww_handled. destruct H as [-> | [-> | [-> | ->]]]; auto.
  unfold xlen_bytes in Hv. cbn in Hv. discriminate Hv.
Qed.

Ltac class_tac :=
  first [ exact I
        | (cbn [class_ast]; first [ (eapply valid_load_ww; [apply width_enc_vals | eassumption]) | (eapply store_ww; [apply width_enc_vals | eassumption]) ]) ].

Ltac simp_true Hc :=
  rewrite ?Bool.andb_true_iff in Hc; repeat (match goal with H: _ /\ _ |- _ => destruct H end);
  repeat (first [ rewrite !reg_bw | rewrite bind_retm | progress bret
                | rewrite (run_bind (haveSingleFPU tt)) | rewrite (run_bind (haveHalfFPU tt)) | rewrite (run_bind (haveHalfMin tt))
                | rewrite (run_bind (float_load_store_width_supported _)) | rewrite (run_bind (amo_encoding_valid _ _ _ _))
                | rewrite (run_bind (valid_widening_fp_conversion _)) | rewrite (run_bind (valid_narrowing_fp_conversion _))
                | rewrite (run_bind (virtual_memory_supported _))
                | dec_step
                | rewrite vms_false | rewrite run_if_false | rewrite amo_valid_false | rewrite haveSingleFPU_false | rewrite haveHalfFPU_false | rewrite haveHalfMin_false
                | rewrite float_ls_false | rewrite valid_widening_false | rewrite valid_narrowing_false
                | rewrite run_bind | rewrite run_ret | cbv beta iota ]).

Ltac block_exists :=
  first [ (eexists; reflexivity)
        | lazymatch goal with
          | |- exists r, run (if ?c then _ else _) _ = _ =>
              let Hc := fresh "Hc" in
              destruct c eqn:Hc; cbv iota;
              [ (try simp_true Hc); block_exists | block_exists ]
          end ].

Ltac block_some :=
  first [ lazymatch goal with
          | |- run (if ?c then _ else _) _ = _ -> _ =>
              let Hc := fresh "Hc" in
              destruct c eqn:Hc; cbv iota;
              [ (try simp_true Hc); block_some | block_some ]
          end
        | (repeat (match goal with |- context [if ?d then _ else _] => let Hv := fresh "Hv" in destruct d eqn:Hv end);
           let Hr := fresh "Hr" in intros Hr; first [ discriminate Hr | (injection Hr as <-; class_tac) ]) ].

Ltac walk_loop Hs :=
  repeat first
    [ eapply skip_block_ex; [solve [first [pnS Hs | skip_cl | skip_ext]] | ]
    | (eapply block_split2; [ solve [block_exists] | (let X := fresh "X" in intros X); solve [block_some] | intros ])
    | (eapply skip_last_ex; [ try exact I | solve [first [pnS Hs | skip_ext]] ]) ].
'''

CELL = r'''(** * Jonction décodage -> classe : opcode 0x%(h)s (engendré par scripts/sail-gen-dec-handled.py)

    Pour tout mot [w] dont les sept bits bas valent 0x%(h)s, [encdec_backwards w] rend une instruction de la classe [class_ast].

    Axiomes : aucun. *)

From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailDecode Aizelin.Sail.SailDecAll Aizelin.Sail.SailDecCls Aizelin.Sail.SailDecHLib.
Import Defs.
Local Open Scope Z_scope.

Lemma dech_%(h)s (w: mword 32) (st: sstate) : in_set [0x%(h)s] w ->
  exists i, run (encdec_backwards w) st = Some (i, st) /\ class_ast i.
Proof.
  intros Hs. pre.
  walk_loop Hs.
Qed.
'''

if sys.argv[1] == 'lib':
    sys.stdout.write(LIB)
elif sys.argv[1] == 'junction':
    cases = ''.join("  - (* 0x%02X *) exact (dech_%02X w st Hh).\n" % (o, o) for o in HANDLED)
    imps = ' '.join('Aizelin.Sail.SailDecH_%02X' % o for o in HANDLED)
    hl = '; '.join('0x%02X' % o for o in HANDLED)
    sys.stdout.write('''(** * Jonction décodage -> classe (engendré par scripts/sail-gen-dec-handled.py)

    [decode_junction] : tout mot décode (sans changer l'état) en une instruction de la classe [class_ast].  Les 128 valeurs de l'opcode se répartissent
    entre les 117 qu'aucune instruction traitée n'utilise ([SailDecAll.ill_all]) et les 11 des instructions traitées ([SailDecH_<XX>]).

    Axiomes : aucun. *)

From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailDecode Aizelin.Sail.SailDecAll Aizelin.Sail.SailDecCls
  %s.
Import Defs.
Local Open Scope Z_scope.

Definition HAND : list Z := [%s].

Lemma op_cover : forallb (fun z => existsb (Z.eqb z) (ILL ++ HAND)) (List.map Z.of_nat (List.seq 0 128)) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma op_cases (w: mword 32) : in_set ILL w \\/ in_set HAND w.
Proof.
  pose proof (proj1 (forallb_forall _ _) op_cover (uint w mod 128)) as H.
  assert (Hin: In (uint w mod 128) (List.map Z.of_nat (List.seq 0 128))).
  { apply in_map_iff. exists (Z.to_nat (uint w mod 128)). split.
    - rewrite Z2Nat.id; [reflexivity | apply Z.mod_pos_bound; lia].
    - apply in_seq. pose proof (Z.mod_pos_bound (uint w) 128 ltac:(lia)) as B. lia. }
  specialize (H Hin). apply existsb_exists in H. destruct H as (x & Hx & He). apply Z.eqb_eq in He. subst x.
  apply in_app_or in Hx. unfold in_set. destruct Hx as [Hx | Hx]; [left | right]; exact Hx.
Qed.

Theorem decode_junction_thm : decode_junction.
Proof.
  intros w st. destruct (op_cases w) as [Hi | Hh].
  - exists (ILLEGAL w). split; [exact (ill_all w st Hi) | exact I].
  - unfold in_set, HAND in Hh. cbn in Hh.
    assert (Hh1: 0x03 = uint w mod 128 \/ 0x0F = uint w mod 128 \/ 0x13 = uint w mod 128 \/ 0x17 = uint w mod 128 \/ 0x23 = uint w mod 128 \/ 0x33 = uint w mod 128
      \/ 0x37 = uint w mod 128 \/ 0x63 = uint w mod 128 \/ 0x67 = uint w mod 128 \/ 0x6F = uint w mod 128 \/ 0x73 = uint w mod 128) by (cbn in Hh; tauto).
    clear Hh. destruct Hh1 as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]].
%s Qed.
''' % (imps, hl, ''.join("    + exact (dech_%02X w st ltac:(unfold in_set; rewrite <- E; cbn; auto)).\n" % o for o in HANDLED)))
else:
    h = sys.argv[1].upper()
    assert int(h, 16) in HANDLED
    sys.stdout.write(CELL % dict(h=h))
