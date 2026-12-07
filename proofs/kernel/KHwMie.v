(** * Interruptions, palier 3 : aucun mot exécutable de l'image n'écrit [mstatus] (sauf par [x0]).

    [static_okm] : par calcul sur les octets de l'image, aucune fenêtre de 4 octets des plages exécutables
    [xs_img2] ne décode (RV32IM) en une instruction CSR sur [mstatus] (champ 0x300) autre que [csrrw _, mstatus, x0]
    ([mstb]).  [img_fetchm] : à toute adresse [a] telle que [isXAddr4 a xs_img2], les 4 octets de [img_mem] existent et
    vérifient [KernelMieRun.MstOK].  [fetchokm_of_unch] : pour une machine dont les octets exécutables n'ont pas changé
    depuis l'image ([KernelUnch.Unch img_mem xs_img2]), [KernelMieRun.FetchOKm] vaut. *)

Require Import Coq.ZArith.ZArith Coq.micromega.Lia Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.OfListWord coqutil.Word.LittleEndianList.
Require Import coqutil.Byte.
Require Import riscv.Utility.Utility riscv.Spec.Decode riscv.Spec.CSR.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.Memory.
Require Import processor.PrivPlatform processor.KernelMie processor.KernelMieRun processor.KernelUnch.
Require Import KCompile KImageStat KImageEx KImageHex KImageHex2 KReset KHwMem.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.

Local Notation word := (bits 32).

(** ** Le test booléen *)
Definition mstb (i : Instruction) : bool :=
  match i with
  | CSRInstruction (Csrrw _ rs c) => andb (Z.eqb c 768) (negb (Z.eqb rs 0))
  | CSRInstruction (Csrrs _ _ c) | CSRInstruction (Csrrc _ _ c)
  | CSRInstruction (Csrrwi _ _ c) | CSRInstruction (Csrrsi _ _ c) | CSRInstruction (Csrrci _ _ c) => Z.eqb c 768
  | _ => false
  end.

Lemma mstb_spec (i : Instruction) : mstb i = false -> MstOK i.
Proof.
  intros Hb. destruct i as [ | | | | | | | | ci | ]; try (left; intros Hm; exact Hm).
  destruct ci; cbn [mstb] in Hb; try (left; intros Hm; exact Hm).
  all: try (right; left; reflexivity).
  all: try (destruct (Z.eqb_spec csr12 768) as [E|E];
    [ subst csr12; cbn [andb negb] in Hb; destruct (Z.eqb_spec rs1 0) as [E0|E0];
      [ subst rs1; right; right; exists rd, 768; split; reflexivity | discriminate Hb ]
    | left; intros Hm; cbn [MstA] in Hm; exact (E (lookupCSR_MStatus (Hw := eq_refl) _ Hm)) ]).
  all: left; intros Hm; cbn [MstA] in Hm; apply (lookupCSR_MStatus (Hw := eq_refl)) in Hm; subst; discriminate Hb.
Qed.

(** ** Le contrôle sur les octets de l'image *)
Definition word_at (l : list byte) (a : nat) : Z :=
  le_combine [nth a l Byte.x00; nth (a + 1) l Byte.x00; nth (a + 2) l Byte.x00; nth (a + 3) l Byte.x00].

(** Les plages exécutables de [xs_img2] et, pour chacune, les débuts de fenêtres de 4 octets. *)
Definition xranges : list (Z * Z) :=
  [(0, 88); (96, 232); (256, 632); (640, 1852); (1984, 2044); (7168, 7188); (8192, 8348); (12288, 12412)].

Definition windows (r : Z * Z) : list nat := seq (Z.to_nat (fst r)) (Z.to_nat (snd r - fst r - 3)).

Definition check_m (l : list byte) : bool :=
  forallb (fun r => forallb (fun a => negb (mstb (decode RV32IM (word_at l a)))) (windows r)) xranges.

Lemma static_okm : check_m img_bytes = true.
Proof. vm_compute. reflexivity. Qed.
(** ** Les fenêtres exécutables *)
Lemma xs_img2_in x : In x xs_img2 -> exists r, In r xranges /\ fst r <= Zmod.unsigned x < snd r.
Proof.
  unfold xs_img2, xs_img. rewrite !in_app_iff.
  intros H. repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] end.
  all: match goal with H : In ?y (rangeW ?lo ?hi) |- _ =>
         exists (lo, hi); split; [cbn; tauto | exact (In_rangeW_rev lo hi y ltac:(lia) ltac:(lia) ltac:(lia) H)] end.
Qed.

Lemma unsigned_add_small (a : word) (k : Z) :
  0 <= k -> Zmod.unsigned a + k < 4294967296 -> Zmod.unsigned (Zmod.add a (Zmod.of_Z _ k)) = Zmod.unsigned a + k.
Proof.
  intros H0 H1. rewrite Zmod.unsigned_add, Zmod.unsigned_of_Z.
  pose proof (bits.unsigned_range a ltac:(lia)) as R. change (2 ^ 32) with 4294967296 in *.
  rewrite (Z.mod_small k) by lia. apply Z.mod_small. lia.
Qed.

Lemma window_of_X4 (a : word) :
  isXAddr4 a xs_img2 -> exists r, In r xranges /\ fst r <= Zmod.unsigned a /\ Zmod.unsigned a + 3 < snd r.
Proof.
  intros (H0 & _ & _ & H3).
  destruct (xs_img2_in a H0) as (r & Hr & Hb).
  destruct (xs_img2_in _ H3) as (r' & Hr' & Hb').
  assert (Hlt : Zmod.unsigned a < 12412).
  { cbn in Hr. repeat (destruct Hr as [E|Hr]; [ subst r; cbn [fst snd] in Hb; lia | ]). contradiction. }
  rewrite unsigned_add_small in Hb' by lia.
  exists r. split; [exact Hr|]. split; [lia|].
  cbn in Hr, Hr'.
  cbn in Hr'. repeat (destruct Hr as [E|Hr]; [ subst r; repeat (destruct Hr' as [E'|Hr']; [ subst r'; cbn [fst snd] in *; lia | ]); contradiction | ]). contradiction.
Qed.

Lemma check_windowm (a : word) :
  isXAddr4 a xs_img2 -> mstb (decode RV32IM (word_at img_bytes (Z.to_nat (Zmod.unsigned a)))) = false.
Proof.
  intros Hx. destruct (window_of_X4 a Hx) as (r & Hr & H1 & H2).
  pose proof static_okm as S. unfold check_m in S.
  rewrite forallb_forall in S. specialize (S r Hr). rewrite forallb_forall in S.
  specialize (S (Z.to_nat (Zmod.unsigned a))).
  rewrite Bool.negb_true_iff in S. apply S.
  unfold windows. apply in_seq. split; lia.
Qed.

(** ** Les 4 octets de l'image à une adresse exécutable *)
Lemma img_load4 (a : word) :
  Zmod.unsigned a + 3 < 65536 ->
  Map.Memory.load_bytes img_mem a 4 =
    Some [img_byte (Z.to_nat (Zmod.unsigned a)); img_byte (Z.to_nat (Zmod.unsigned a) + 1);
          img_byte (Z.to_nat (Zmod.unsigned a) + 2); img_byte (Z.to_nat (Zmod.unsigned a) + 3)].
Proof.
  intros Hb. pose proof (bits.unsigned_range a ltac:(lia)) as R.
  cbv [Map.Memory.load_bytes Map.Memory.footprint]. cbn [seq List.map].
  assert (G : forall k, (k < 4)%nat ->
            map.get img_mem (Zmod.add a (Zmod.of_Z _ (Z.of_nat k))) = Some (img_byte (Z.to_nat (Zmod.unsigned a) + k))).
  { intros k Hk. rewrite get_img_mem, unsigned_add_small by lia.
    destruct (Zmod.unsigned a + Z.of_nat k <? 65536) eqn:E; [|apply Z.ltb_ge in E; lia].
    f_equal. f_equal. lia. }
  rewrite (G 0%nat), (G 1%nat), (G 2%nat), (G 3%nat) by lia.
  rewrite Nat.add_0_r. reflexivity.
Qed.

Theorem img_fetchm (a : word) :
  isXAddr4 a xs_img2 ->
  exists v, Memory.load_bytes 4 img_mem a = Some v /\ MstOK (decode RV32IM (Zmod.unsigned v)).
Proof.
  intros Hx. destruct (window_of_X4 a Hx) as (r & Hr & H1 & H2).
  assert (Hb : Zmod.unsigned a + 3 < 65536).
  { cbn in Hr. repeat (destruct Hr as [E|Hr]; [ subst r; cbn [fst snd] in H2; lia | ]). contradiction. }
  cbv [Map.Memory.load_Z]. rewrite (img_load4 a Hb).
  eexists. split; [reflexivity|].
  apply mstb_spec.
  rewrite Zmod.unsigned_of_Z, Z.mod_small.
  - exact (check_windowm a Hx).
  - pose proof (le_combine_bound [img_byte (Z.to_nat (Zmod.unsigned a)); img_byte (Z.to_nat (Zmod.unsigned a) + 1);
          img_byte (Z.to_nat (Zmod.unsigned a) + 2); img_byte (Z.to_nat (Zmod.unsigned a) + 3)]) as B.
    cbn [length] in B. lia.
Qed.

Lemma add_of_Z0 (a : word) : Zmod.add a (Zmod.of_Z _ (Z.of_nat 0)) = a.
Proof. cbn [Z.of_nat]. rewrite Zmod.of_Z_0. apply Zmod.add_0_r. Qed.

(** Une machine dont les octets exécutables sont ceux de l'image lit une instruction qui vérifie [MstOK]. *)
Theorem fetchokm_of_unch (s : processor.PrivPlatform.MPrivMachine) : Unch img_mem xs_img2 s -> FetchOKm s.
Proof.
  destruct s as [ [ [regs pc npc m xa lg tr] mc] cs md]. intros [Hs He] Hx.
  cbn [getMachine mpbase RiscvMachine.getXAddrs RiscvMachine.getMem RiscvMachine.getPc getXAddrs getMem] in *.
  assert (Hx' : isXAddr4 pc xs_img2).
  { destruct Hx as (A & B & C & D). exact (conj (Hs _ A) (conj (Hs _ B) (conj (Hs _ C) (Hs _ D)))). }
  destruct (img_fetchm _ Hx') as (v & Hv & Hm). exists v. split; [|exact Hm].
  rewrite <- Hv. destruct Hx as (A & B & C & D).
  cbv [Map.Memory.load_Z Map.Memory.load_bytes Map.Memory.footprint]. cbn [seq List.map].
  rewrite add_of_Z0.
  change (Z.of_nat 1) with 1. change (Z.of_nat 2) with 2. change (Z.of_nat 3) with 3.
  assert (B' : In (Zmod.add pc (Zmod.of_Z _ 1)) xa) by exact B.
  assert (C' : In (Zmod.add pc (Zmod.of_Z _ 2)) xa) by exact C.
  assert (D' : In (Zmod.add pc (Zmod.of_Z _ 3)) xa) by exact D.
  rewrite (He _ A), (He _ B'), (He _ C'), (He _ D'). reflexivity.
Qed.
