(** * Jonction décodage -> classe : outils communs (engendré par scripts/sail-gen-dec-handled.py)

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
