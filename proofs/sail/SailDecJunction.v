(** * Jonction décodage -> classe (engendré par scripts/sail-gen-dec-handled.py)

    [decode_junction] : tout mot décode (sans changer l'état) en une instruction de la classe [class_ast].  Les 128 valeurs de l'opcode se répartissent
    entre les 117 qu'aucune instruction traitée n'utilise ([SailDecAll.ill_all]) et les 11 des instructions traitées ([SailDecH_<XX>]).

    Axiomes : aucun. *)

From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailDecode Aizelin.Sail.SailDecAll Aizelin.Sail.SailDecCls
  Aizelin.Sail.SailDecH_03 Aizelin.Sail.SailDecH_0F Aizelin.Sail.SailDecH_13 Aizelin.Sail.SailDecH_17 Aizelin.Sail.SailDecH_23 Aizelin.Sail.SailDecH_33 Aizelin.Sail.SailDecH_37 Aizelin.Sail.SailDecH_63 Aizelin.Sail.SailDecH_67 Aizelin.Sail.SailDecH_6F Aizelin.Sail.SailDecH_73.
Import Defs.
Local Open Scope Z_scope.

Definition HAND : list Z := [0x03; 0x0F; 0x13; 0x17; 0x23; 0x33; 0x37; 0x63; 0x67; 0x6F; 0x73].

Lemma op_cover : forallb (fun z => existsb (Z.eqb z) (ILL ++ HAND)) (List.map Z.of_nat (List.seq 0 128)) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma op_cases (w: mword 32) : in_set ILL w \/ in_set HAND w.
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
    + exact (dech_03 w st ltac:(unfold in_set; rewrite <- E; cbn; auto)).
    + exact (dech_0F w st ltac:(unfold in_set; rewrite <- E; cbn; auto)).
    + exact (dech_13 w st ltac:(unfold in_set; rewrite <- E; cbn; auto)).
    + exact (dech_17 w st ltac:(unfold in_set; rewrite <- E; cbn; auto)).
    + exact (dech_23 w st ltac:(unfold in_set; rewrite <- E; cbn; auto)).
    + exact (dech_33 w st ltac:(unfold in_set; rewrite <- E; cbn; auto)).
    + exact (dech_37 w st ltac:(unfold in_set; rewrite <- E; cbn; auto)).
    + exact (dech_63 w st ltac:(unfold in_set; rewrite <- E; cbn; auto)).
    + exact (dech_67 w st ltac:(unfold in_set; rewrite <- E; cbn; auto)).
    + exact (dech_6F w st ltac:(unfold in_set; rewrite <- E; cbn; auto)).
    + exact (dech_73 w st ltac:(unfold in_set; rewrite <- E; cbn; auto)).
 Qed.
