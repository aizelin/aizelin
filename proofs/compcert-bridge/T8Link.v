(** * T8 : de [layout] (T8Validate.v) aux hypothèses d'adresses de T8Sim.v.

    [iaddr a0 c i] est l'adresse de l'instruction d'index [i] d'une fonction dont le code [c] commence à [a0] (chaque
    instruction réelle de l'expansion fait 4 octets, [Plabel] et [Pcfi_*] 0).  On démontre que les étiquettes de [layout] sont
    à [iaddr] de la position que donne [label_pos] (celle que CompCert utilise pour [goto_label]) et que chaque
    instruction de code développé par [expand_code] l'est à l'adresse [iaddr]. *)

From Coq Require Import ZArith List Lia.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import t8.T8Validate t8.T8Sim.
Require Import compcert.common.Values compcert.common.Globalenvs.
Require Import compcert.lib.Coqlib compcert.lib.Integers compcert.common.AST compcert.riscV.Asm.
Import ListNotations.
Local Open Scope Z_scope.

Definition sz (i: instruction) : Z := match isize i with Some n => Z.of_nat n | None => 0 end.

Fixpoint iaddr (a0: Z) (c: list instruction) (i: nat) {struct i} : Z :=
  match i with
  | O => a0
  | S j => match c with x :: r => iaddr (a0 + 4 * sz x) r j | [] => a0 end
  end.

Lemma iaddr_S a0 c i x : nth_error c i = Some x -> iaddr a0 c (S i) = iaddr a0 c i + 4 * sz x.
Proof.
  revert a0 i. induction c as [|y r IH]; intros a0 i H.
  - destruct i; discriminate.
  - destruct i; cbn [iaddr nth_error] in *.
    + inversion H. subst. reflexivity.
    + rewrite (IH (a0 + 4 * sz y) i H). reflexivity.
Qed.

Lemma label_pos_gt l c p q : label_pos l p c = Some q -> p < q.
Proof.
  revert p. induction c as [|x r IH]; intros p H; simpl in H; [discriminate|].
  destruct (is_label l x).
  - inversion H. lia.
  - apply IH in H. lia.
Qed.

Lemma layout_label c : forall pc ls p l q,
  layout pc c = Some ls -> label_pos l p c = Some q ->
  assoc ls l = Some (iaddr pc c (Z.to_nat (q - p))).
Proof.
  induction c as [|x r IH]; intros pc ls p l q HL HP; simpl in HP; [discriminate|].
  change (layout pc (x :: r)) with (bind (isize x) (fun n => bind (layout (pc + 4 * Z.of_nat n) r)
    (fun l => Some (match x with Plabel y => (y, pc) :: l | _ => l end)))) in HL.
  destruct (isize x) as [n|] eqn:Ex; [|discriminate]. cbn [bind] in HL.
  destruct (layout (pc + 4 * Z.of_nat n) r) as [l'|] eqn:Er; [|discriminate]. cbn [bind] in HL.
  pose proof (is_label_correct l x) as Hc.
  destruct (is_label l x) eqn:Eil.
  - inversion HP. subst q. subst x. simpl in Ex. inversion Ex. subst n. simpl in HL. inversion HL. subst ls.
    simpl. rewrite Pos.eqb_refl. replace (p + 1 - p) with 1 by lia. simpl. f_equal. unfold sz. simpl. lia.
  - assert (Hgt := label_pos_gt l r (p+1) q HP).
    assert (Hlt: Z.to_nat (q - p) = S (Z.to_nat (q - (p + 1)))) by lia.
    rewrite Hlt. cbn [iaddr].
    assert (Hs: sz x = Z.of_nat n) by (unfold sz; rewrite Ex; reflexivity).
    rewrite Hs.
    pose proof (IH _ _ _ _ _ Er HP) as IHr.
    destruct x; inversion HL; subst ls; simpl; try exact IHr.
    (* Plabel lbl avec lbl <> l *)
    destruct (Pos.eqb l lbl) eqn:Ey; [|exact IHr].
    apply Pos.eqb_eq in Ey. subst. exfalso. apply Hc. reflexivity.
Qed.
Lemma expand_len e pc i l : expand e pc i = Some l -> isize i = Some (length l).
Proof.
  intros H. destruct i; cbn [expand] in H; try discriminate;
  repeat match type of H with
  | context [bind ?o _] => let E := fresh "E" in destruct o eqn:E; cbn [bind] in H
  end;
  try discriminate; inversion H; reflexivity.
Qed.

Lemma expand_code_at e c : forall pc L i x,
  expand_code e pc c = Some L -> nth_error c i = Some x ->
  exists l, expand e (iaddr pc c i) x = Some l.
Proof.
  induction c as [|y r IH]; intros pc L i x H Hn.
  - destruct i; discriminate.
  - change (expand_code e pc (y :: r)) with (bind (expand e pc y) (fun l => bind (expand_code e (pc + 4 * Z.of_nat (length l)) r)
      (fun l' => Some (l ++ l')))) in H.
    destruct (expand e pc y) as [l|] eqn:Ey; [|discriminate]. cbn [bind] in H.
    destruct (expand_code e (pc + 4 * Z.of_nat (length l)) r) as [l'|] eqn:Er; [|discriminate].
    destruct i; cbn [nth_error] in Hn.
    + inversion Hn. subst. exists l. exact Ey.
    + cbn [iaddr]. unfold sz. rewrite (expand_len _ _ _ _ Ey).
      exact (IH _ _ _ _ Er Hn).
Qed.
(** * Plusieurs cycles *)

Fixpoint steps (l: list Instruction) (s: st) (P: st -> Prop) : Prop :=
  match l with
  | [] => P s
  | IInstruction i :: r => T8Sim.step i s (fun s1 => steps r s1 P)
  | _ :: _ => False
  end.

(** * Valeurs : arithmétique des mots contre celle de [Int] *)

Lemma val_addi (n imm: int) : Utility.add (ZToReg (Int.unsigned n) : W) (ZToReg (Int.signed imm)) = ZToReg (Int.unsigned (Int.add n imm)).
Proof.
  unfold Utility.add. simpl.
  change (Zmod.add (ZToReg (Int.unsigned n)) (ZToReg (Int.signed imm))) with (Zmod.add (Zmod.of_Z (2^32) (Int.unsigned n)) (Zmod.of_Z (2^32) (Int.signed imm))).
  rewrite <- Zmod.of_Z_add. change (ZToReg _) with (Zmod.of_Z (2^32) (Int.unsigned (Int.add n imm))).
  apply Zmod.of_Z_inj. apply Zbits.eqmod_mod_eq; [reflexivity|].
  change (Z.pow_pos 2 32) with Int.modulus. rewrite Int.add_unsigned.
  eapply Int.eqm_trans; [apply Int.eqm_add; [apply Int.eqm_refl | apply Int.eqm_signed_unsigned]|].
  apply Int.eqm_unsigned_repr.
Qed.

Lemma val_add (n1 n2: int) : Utility.add (ZToReg (Int.unsigned n1) : W) (ZToReg (Int.unsigned n2)) = ZToReg (Int.unsigned (Int.add n1 n2)).
Proof.
  unfold Utility.add. simpl.
  change (ZToReg (Int.unsigned n1)) with (Zmod.of_Z (2^32) (Int.unsigned n1)).
  change (ZToReg (Int.unsigned n2)) with (Zmod.of_Z (2^32) (Int.unsigned n2)).
  rewrite <- Zmod.of_Z_add. change (ZToReg _) with (Zmod.of_Z (2^32) (Int.unsigned (Int.add n1 n2))).
  apply Zmod.of_Z_inj. apply Zbits.eqmod_mod_eq; [reflexivity|].
  change (Z.pow_pos 2 32) with Int.modulus. rewrite Int.add_unsigned. apply Int.eqm_unsigned_repr.
Qed.

Lemma val_sub (n1 n2: int) : Utility.sub (ZToReg (Int.unsigned n1) : W) (ZToReg (Int.unsigned n2)) = ZToReg (Int.unsigned (Int.sub n1 n2)).
Proof.
  unfold Utility.sub. simpl.
  change (ZToReg (Int.unsigned n1)) with (Zmod.of_Z (2^32) (Int.unsigned n1)).
  change (ZToReg (Int.unsigned n2)) with (Zmod.of_Z (2^32) (Int.unsigned n2)).
  rewrite <- Zmod.of_Z_sub. change (ZToReg _) with (Zmod.of_Z (2^32) (Int.unsigned (Int.sub n1 n2))).
  apply Zmod.of_Z_inj. apply Zbits.eqmod_mod_eq; [reflexivity|].
  change (Z.pow_pos 2 32) with Int.modulus. unfold Int.sub. apply Int.eqm_unsigned_repr.
Qed.

Lemma val_and (n1 n2: int) : Utility.and (ZToReg (Int.unsigned n1) : W) (ZToReg (Int.unsigned n2)) = ZToReg (Int.unsigned (Int.and n1 n2)).
Proof.
  unfold Utility.and. simpl.
  change (ZToReg (Int.unsigned n1)) with (Zmod.of_Z (2^32) (Int.unsigned n1)).
  change (ZToReg (Int.unsigned n2)) with (Zmod.of_Z (2^32) (Int.unsigned n2)).
  change (ZToReg _) with (Zmod.of_Z (2^32) (Int.unsigned (Int.and n1 n2))).
  apply Zmod.unsigned_inj. rewrite Zmod.unsigned_and. rewrite !Zmod.unsigned_of_Z. unfold Int.and. rewrite Int.unsigned_repr_eq.
  pose proof (Int.unsigned_range n1) as H1. pose proof (Int.unsigned_range n2) as H2.
  change Int.modulus with (2^32) in *.
  rewrite (Z.mod_small (Int.unsigned n1)) by lia. rewrite (Z.mod_small (Int.unsigned n2)) by lia.
  change (Z.pow_pos 2 32) with (2^32). rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma val_or (n1 n2: int) : Utility.or (ZToReg (Int.unsigned n1) : W) (ZToReg (Int.unsigned n2)) = ZToReg (Int.unsigned (Int.or n1 n2)).
Proof.
  unfold Utility.or. simpl.
  pose proof (Int.unsigned_range n1) as H1. pose proof (Int.unsigned_range n2) as H2.
  change Int.modulus with (2^32) in *.
  change (ZToReg (Int.unsigned n1)) with (Zmod.of_Z (2^32) (Int.unsigned n1)).
  change (ZToReg (Int.unsigned n2)) with (Zmod.of_Z (2^32) (Int.unsigned n2)).
  change (ZToReg _) with (Zmod.of_Z (2^32) (Int.unsigned (Int.or n1 n2))).
  pose proof (Zmod.unsigned_range (Zmod.or (Zmod.of_Z (2^32) (Int.unsigned n1)) (Zmod.of_Z (2^32) (Int.unsigned n2)))) as R.
  apply Zmod.unsigned_inj. change (Z.pow_pos 2 32) with (2^32) in R |- *. rewrite bits.unsigned_or in R |- *. rewrite !Zmod.unsigned_of_Z in R |- *. unfold Int.or. rewrite Int.unsigned_repr_eq.
  rewrite (Z.mod_small (Int.unsigned n1)) in R |- * by lia. rewrite (Z.mod_small (Int.unsigned n2)) in R |- * by lia.
  change (Z.pow_pos 2 32) with (2^32) in R |- *. change Int.modulus with (2^32). rewrite Zmod.unsigned_of_Z. pose proof (proj2 (Z.lor_nonneg _ _) (conj (proj1 H1) (proj1 H2))) as Hn. destruct R as [R|[R|R]]; [|exfalso; lia|exfalso; lia]. symmetry; rewrite Z.mod_mod by lia; apply Z.mod_small; lia.
Qed.

Lemma val_xor (n1 n2: int) : Utility.xor (ZToReg (Int.unsigned n1) : W) (ZToReg (Int.unsigned n2)) = ZToReg (Int.unsigned (Int.xor n1 n2)).
Proof.
  unfold Utility.xor. simpl.
  pose proof (Int.unsigned_range n1) as H1. pose proof (Int.unsigned_range n2) as H2.
  change Int.modulus with (2^32) in *.
  change (ZToReg (Int.unsigned n1)) with (Zmod.of_Z (2^32) (Int.unsigned n1)).
  change (ZToReg (Int.unsigned n2)) with (Zmod.of_Z (2^32) (Int.unsigned n2)).
  change (ZToReg _) with (Zmod.of_Z (2^32) (Int.unsigned (Int.xor n1 n2))).
  pose proof (Zmod.unsigned_range (Zmod.xor (Zmod.of_Z (2^32) (Int.unsigned n1)) (Zmod.of_Z (2^32) (Int.unsigned n2)))) as R.
  apply Zmod.unsigned_inj. change (Z.pow_pos 2 32) with (2^32) in R |- *. rewrite bits.unsigned_xor in R |- *. rewrite !Zmod.unsigned_of_Z in R |- *. unfold Int.xor. rewrite Int.unsigned_repr_eq.
  rewrite (Z.mod_small (Int.unsigned n1)) in R |- * by lia. rewrite (Z.mod_small (Int.unsigned n2)) in R |- * by lia.
  change (Z.pow_pos 2 32) with (2^32) in R |- *. change Int.modulus with (2^32). rewrite Zmod.unsigned_of_Z. pose proof (proj2 (Z.lxor_nonneg _ _) (conj (fun _ => proj1 H2) (fun _ => proj1 H1))) as Hn. destruct R as [R|[R|R]]; [|exfalso; lia|exfalso; lia]. symmetry; rewrite Z.mod_mod by lia; apply Z.mod_small; lia.
Qed.


Lemma zreg_signed (imm: int) : (ZToReg (Int.signed imm) : W) = ZToReg (Int.unsigned imm).
Proof.
  apply zreg_inj. change M32 with Int.modulus. apply Zbits.eqmod_mod_eq; [reflexivity|]. apply Int.eqm_signed_unsigned.
Qed.

Lemma val_andi (n imm: int) : Utility.and (ZToReg (Int.unsigned n) : W) (ZToReg (Int.signed imm)) = ZToReg (Int.unsigned (Int.and n imm)).
Proof. rewrite zreg_signed. apply val_and. Qed.

Lemma val_ori (n imm: int) : Utility.or (ZToReg (Int.unsigned n) : W) (ZToReg (Int.signed imm)) = ZToReg (Int.unsigned (Int.or n imm)).
Proof. rewrite zreg_signed. apply val_or. Qed.

Lemma val_xori (n imm: int) : Utility.xor (ZToReg (Int.unsigned n) : W) (ZToReg (Int.signed imm)) = ZToReg (Int.unsigned (Int.xor n imm)).
Proof. rewrite zreg_signed. apply val_xor. Qed.

Lemma signed_val (n: int) : Zmod.signed (Zmod.of_Z (Z.pow_pos 2 32) (Int.unsigned n)) = Int.signed n.
Proof.
  change (Zmod.of_Z (Z.pow_pos 2 32) (Int.unsigned n)) with (ZToReg (Int.unsigned n) : W).
  rewrite <- zreg_signed.
  change (ZToReg (Int.signed n) : W) with (Zmod.of_Z (Z.pow_pos 2 32) (Int.signed n)).
  pose proof (Int.signed_range n) as H.
  unfold Int.min_signed, Int.max_signed in H. change Int.half_modulus with 2147483648 in H.
  apply Zmod.signed_of_Z_even_small.
  - reflexivity.
  - change (Z.pow_pos 2 32) with 4294967296. lia.
Qed.

Lemma val_slt (n1 n2: int) : (if Utility.signed_less_than (ZToReg (Int.unsigned n1) : W) (ZToReg (Int.unsigned n2)) then ZToReg 1 else ZToReg 0 : W)
  = ZToReg (Int.unsigned (if Int.lt n1 n2 then Int.one else Int.zero)).
Proof.
  unfold Utility.signed_less_than. simpl. rewrite !signed_val. unfold Int.lt.
  destruct (zlt (Int.signed n1) (Int.signed n2)) as [L|L].
  - apply Z.ltb_lt in L. rewrite L. reflexivity.
  - apply Z.ltb_nlt in L. rewrite L. reflexivity.
Qed.

Lemma val_sltu (n1 n2: int) : (if Utility.ltu (ZToReg (Int.unsigned n1) : W) (ZToReg (Int.unsigned n2)) then ZToReg 1 else ZToReg 0 : W)
  = ZToReg (Int.unsigned (if Int.ltu n1 n2 then Int.one else Int.zero)).
Proof.
  unfold Utility.ltu. simpl. rewrite !Zmod.unsigned_of_Z.
  pose proof (Int.unsigned_range n1) as H1. pose proof (Int.unsigned_range n2) as H2.
  change Int.modulus with (Z.pow_pos 2 32) in H1, H2. change (Z.pow_pos 2 32) with 4294967296 in *.
  rewrite (Z.mod_small (Int.unsigned n1)) by lia. rewrite (Z.mod_small (Int.unsigned n2)) by lia. unfold Int.ltu.
  destruct (zlt (Int.unsigned n1) (Int.unsigned n2)) as [L|L].
  - apply Z.ltb_lt in L. rewrite L. reflexivity.
  - apply Z.ltb_nlt in L. rewrite L. reflexivity.
Qed.

Lemma val_slti (n imm: int) : (if Utility.signed_less_than (ZToReg (Int.unsigned n) : W) (ZToReg (Int.signed imm)) then ZToReg 1 else ZToReg 0 : W)
  = ZToReg (Int.unsigned (if Int.lt n imm then Int.one else Int.zero)).
Proof. rewrite zreg_signed. apply val_slt. Qed.

Lemma val_sltiu (n imm: int) : (if Utility.ltu (ZToReg (Int.unsigned n) : W) (ZToReg (Int.signed imm)) then ZToReg 1 else ZToReg 0 : W)
  = ZToReg (Int.unsigned (if Int.ltu n imm then Int.one else Int.zero)).
Proof. rewrite zreg_signed. apply val_sltu. Qed.

Lemma shamt_val (b: int) (H: Int.ltu b Int.iwordsize = true) : Utility.regToShamt (ZToReg (Int.unsigned b) : W) = Int.unsigned b.
Proof.
  unfold Utility.regToShamt. simpl. rewrite Zmod.unsigned_of_Z.
  unfold Int.ltu in H. destruct (zlt (Int.unsigned b) (Int.unsigned Int.iwordsize)) as [L|L]; [|discriminate].
  assert (E: Int.unsigned Int.iwordsize = 32) by reflexivity. rewrite E in L.
  pose proof (Int.unsigned_range b) as Hr. change Int.modulus with (Z.pow_pos 2 32) in Hr.
  change (Z.pow_pos 2 32) with 4294967296 in *. change (Z.pow_pos 2 5) with 32.
  rewrite (Z.mod_small (Int.unsigned b)) by lia. apply Z.mod_small. lia.
Qed.

Lemma val_srl (n imm: int) (Hlt: Int.ltu imm Int.iwordsize = true) :
  Utility.srl (ZToReg (Int.unsigned n) : W) (Int.unsigned imm) = ZToReg (Int.unsigned (Int.shru n imm)).
Proof.
  unfold Utility.srl. simpl.
  change (ZToReg _) with (Zmod.of_Z (Z.pow_pos 2 32) (Int.unsigned (Int.shru n imm))).
  apply Zmod.unsigned_inj. rewrite Zmod.unsigned_sru by apply Int.unsigned_range.
  rewrite !Zmod.unsigned_of_Z. unfold Int.shru. rewrite Int.unsigned_repr_eq.
  pose proof (Int.unsigned_range n) as Hr. change Int.modulus with (Z.pow_pos 2 32) in *.
  change (Z.pow_pos 2 32) with 4294967296 in *.
  pose proof (Int.unsigned_range imm) as Hk.
  rewrite (Z.mod_small (Int.unsigned n)) by lia.
  rewrite Z.shiftr_div_pow2 by lia.
  assert (P: 1 <= 2 ^ Int.unsigned imm) by (apply Z.le_trans with (2^0); [reflexivity | apply Z.pow_le_mono_r; lia]).
  assert (Hd: 0 <= Int.unsigned n / 2 ^ Int.unsigned imm < 4294967296).
  { split.
    - apply Z.div_pos; lia.
    - eapply Z.le_lt_trans.
      + apply (Z.div_le_upper_bound _ _ (Int.unsigned n)); [lia | nia].
      + lia. }
  rewrite Z.mod_mod by lia. symmetry. apply Z.mod_small. exact Hd.
Qed.

Lemma val_sra (n imm: int) (Hlt: Int.ltu imm Int.iwordsize = true) :
  Utility.sra (ZToReg (Int.unsigned n) : W) (Int.unsigned imm) = ZToReg (Int.unsigned (Int.shr n imm)).
Proof.
  unfold Utility.sra. simpl.
  change (ZToReg _) with (Zmod.of_Z (Z.pow_pos 2 32) (Int.unsigned (Int.shr n imm))).
  apply Zmod.unsigned_inj. rewrite Zmod.unsigned_srs by apply Int.unsigned_range.
  rewrite signed_val. rewrite Zmod.unsigned_of_Z. unfold Int.shr. rewrite Int.unsigned_repr_eq.
  change Int.modulus with (Z.pow_pos 2 32). rewrite Z.mod_mod by (change (Z.pow_pos 2 32) with 4294967296; lia). reflexivity.
Qed.

Lemma val_mv (n: int) : Utility.add (ZToReg (Int.unsigned n) : W) (ZToReg 0) = ZToReg (Int.unsigned n).
Proof.
  unfold Utility.add. simpl. change (ZToReg 0) with (Zmod.of_Z (2^32) 0).
  change (ZToReg (Int.unsigned n)) with (Zmod.of_Z (2^32) (Int.unsigned n)).
  rewrite <- Zmod.of_Z_add. apply Zmod.of_Z_inj. rewrite Z.add_0_r. reflexivity.
Qed.

Lemma val_slli (n imm: int) (Hlt: Int.ltu imm Int.iwordsize = true) :
  Utility.sll (ZToReg (Int.unsigned n) : W) (Int.unsigned imm) = ZToReg (Int.unsigned (Int.shl n imm)).
Proof.
  unfold Utility.sll. simpl. unfold Zmod.slu.
  change (ZToReg (Int.unsigned n)) with (Zmod.of_Z (2^32) (Int.unsigned n)).
  change (ZToReg _) with (Zmod.of_Z (2^32) (Int.unsigned (Int.shl n imm))).
  apply Zmod.of_Z_inj. unfold Int.shl. rewrite Int.unsigned_repr_eq.
  rewrite Zmod.unsigned_of_Z. change Int.modulus with (2^32).
  pose proof (Int.unsigned_range imm) as Hr.
  rewrite Z.mod_mod by lia. rewrite !Z.shiftl_mul_pow2 by lia. rewrite Z.mul_mod_idemp_l by lia. reflexivity.
Qed.

Lemma val_sll_r (n b: int) (Hlt: Int.ltu b Int.iwordsize = true) :
  Utility.sll (ZToReg (Int.unsigned n) : W) (Utility.regToShamt (ZToReg (Int.unsigned b) : W)) = ZToReg (Int.unsigned (Int.shl n b)).
Proof. rewrite (shamt_val b Hlt). apply val_slli. exact Hlt. Qed.

Lemma val_srl_r (n b: int) (Hlt: Int.ltu b Int.iwordsize = true) :
  Utility.srl (ZToReg (Int.unsigned n) : W) (Utility.regToShamt (ZToReg (Int.unsigned b) : W)) = ZToReg (Int.unsigned (Int.shru n b)).
Proof. rewrite (shamt_val b Hlt). apply val_srl. exact Hlt. Qed.

Lemma val_sra_r (n b: int) (Hlt: Int.ltu b Int.iwordsize = true) :
  Utility.sra (ZToReg (Int.unsigned n) : W) (Utility.regToShamt (ZToReg (Int.unsigned b) : W)) = ZToReg (Int.unsigned (Int.shr n b)).
Proof. rewrite (shamt_val b Hlt). apply val_sra. exact Hlt. Qed.

Lemma val_lui (imm: int) (imm': Z) (Himm: (Int.unsigned imm * 4096) mod M32 = imm' mod M32) :
  (ZToReg imm' : W) = ZToReg (Int.unsigned (Int.shl imm (Int.repr 12))).
Proof.
  apply zreg_inj. unfold Int.shl. rewrite Int.unsigned_repr_eq.
  assert (Int.unsigned (Int.repr 12) = 12) by reflexivity. rewrite H.
  rewrite Z.shiftl_mul_pow2 by lia. change (2^12) with 4096.
  change Int.modulus with M32. rewrite Z.mod_mod by (unfold M32; lia). symmetry; exact Himm.
Qed.

(** * Relation conservée par une instruction de registres qui écrit [Vint m] dans [rd] et avance de [k] octets *)

Lemma relptr_set_int addr rs s rd m w (RP: relptr addr rs s) :
  relptr addr (rs#(IR rd) <- (Vint m)) (setr s (rnum rd) w).
Proof.
  intros r b o H. destruct (ireg_eq r rd).
  - subst. rewrite Pregmap.gss in H. discriminate.
  - rewrite Pregmap.gso in H by congruence. rewrite setr_get_other by congruence. apply RP. exact H.
Qed.

Lemma lift_alu addr (Hp: Archi.ptr64 = false) rs s rd m
  (S: srel addr rs s)
  (H4: forall b o, rs PC = Vptr b o -> addr b (Ptrofs.unsigned o + 1) = addr b (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  srel addr (nextinstr (rs#(IR rd) <- (Vint m))) (adv (setr s (rnum rd) (ZToReg (Int.unsigned m)))).
Proof.
  destruct S as (R & RP & Pr).
  apply (next_srel addr Hp rs (rs#(IR rd) <- (Vint m)) s (setr s (rnum rd) (ZToReg (Int.unsigned m)))).
  - rewrite Pregmap.gso by discriminate. reflexivity.
  - apply pc_setr.
  - apply rel_set; [exact R | reflexivity].
  - apply relptr_set_int. exact RP.
  - exact Pr.
  - exact H4.
Qed.
Lemma step_lui s rd imm P : T8Sim.step (Lui rd imm) s P = P (adv (setr s rd (ZToReg imm))).
Proof. unfold T8Sim.step, run. simpl. unfold adv, setr. destruct (rd =? 0); reflexivity. Qed.

Lemma steps_one i s Q : steps [IInstruction i] s Q = T8Sim.step i s Q.
Proof. reflexivity. Qed.

(** Une instruction sans code (étiquette, directive CFI) laisse le [pc] et les registres inchangés. *)
Lemma lift_nop addr rs s
  (S: srel addr rs s)
  (H0: forall b o, rs PC = Vptr b o -> addr b (Ptrofs.unsigned o + 1) = addr b (Ptrofs.unsigned o) /\ Ptrofs.unsigned o + 1 < M32)
  (Hp: Archi.ptr64 = false) :
  srel addr (nextinstr rs) s.
Proof.
  destruct S as (R & RP & b & o & HPC & Hpcv). destruct (H0 b o HPC) as [Ha Hb].
  split; [|split].
  - intros r n H. unfold nextinstr in H. rewrite Pregmap.gso in H by discriminate. apply R. exact H.
  - intros r b0 o0 H. unfold nextinstr in H. rewrite Pregmap.gso in H by discriminate. apply RP. exact H.
  - exists b, (Ptrofs.add o Ptrofs.one). unfold nextinstr. rewrite Pregmap.gss, HPC. simpl. split; [reflexivity|].
    rewrite (ptrofs_next_gen Hp o Hb), Ha. exact Hpcv.
Qed.

Lemma iaddr_mod4 a0 c i : a0 mod 4 = 0 -> iaddr a0 c i mod 4 = 0.
Proof.
  revert a0 c. induction i as [|i IH]; intros a0 c H; cbn [iaddr]; [exact H|].
  destruct c as [|x r]; [exact H|]. apply IH.
  replace (a0 + 4 * sz x) with (a0 + sz x * 4) by lia. rewrite (Z.mod_add a0 (sz x) 4) by lia. exact H.
Qed.

Lemma assoc_label_pos c : forall pc ls p l t,
  layout pc c = Some ls -> assoc ls l = Some t -> exists q, label_pos l p c = Some q.
Proof.
  induction c as [|x r IH]; intros pc ls p l t HL Ha.
  - simpl in HL. inversion HL. subst. simpl in Ha. discriminate.
  - change (layout pc (x :: r)) with (bind (isize x) (fun n => bind (layout (pc + 4 * Z.of_nat n) r)
      (fun l => Some (match x with Plabel y => (y, pc) :: l | _ => l end)))) in HL.
    destruct (isize x) as [n|]; [|discriminate]. cbn [bind] in HL.
    destruct (layout (pc + 4 * Z.of_nat n) r) as [l'|] eqn:Er; [|discriminate]. cbn [bind] in HL.
    inversion HL. subst ls. simpl.
    destruct (is_label l x) eqn:Eil; [eexists; reflexivity|].
    apply (IH _ l' (p + 1) l t Er). destruct x; try exact Ha.
    simpl in Ha. destruct (Pos.eqb l lbl) eqn:Ey; [|exact Ha].
    apply Pos.eqb_eq in Ey. subst. pose proof (is_label_correct lbl (Plabel lbl)) as Hc. rewrite Eil in Hc. exfalso. apply Hc. reflexivity.
Qed.

Lemma iaddr_stable c : forall a0 i, (length c <= i)%nat -> iaddr a0 c i = iaddr a0 c (length c).
Proof.
  induction c as [|x r IH]; intros a0 i H.
  - destruct i; reflexivity.
  - destruct i; [simpl in H; lia|]. cbn [iaddr length]. apply IH. simpl in H. lia.
Qed.

(** Bornes d'adresses vérifiées par calcul sur les index [0..length c]. *)
Lemma hrange_of a0 c :
  forallb (fun i => (0 <=? iaddr a0 c i) && (iaddr a0 c i <? M32)) (seq 0 (S (length c))) = true ->
  forall i, 0 <= iaddr a0 c i < M32.
Proof.
  intros H i. destruct (Nat.le_gt_cases i (length c)) as [Hi|Hi].
  - rewrite forallb_forall in H. specialize (H i). assert (Hin: In i (seq 0 (S (length c)))) by (apply in_seq; lia).
    specialize (H Hin). apply andb_true_iff in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
  - rewrite (iaddr_stable c a0 i) by lia.
    rewrite forallb_forall in H. specialize (H (length c)). assert (Hin: In (length c) (seq 0 (S (length c)))) by (apply in_seq; lia).
    specialize (H Hin). apply andb_true_iff in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.


Definition link_ok (a0: Z) (code: list instruction) (symtab: list (positive * Z)) : bool :=
  match layout a0 code with
  | None => false
  | Some ls =>
      match expand_code (mkenv (assoc symtab) (assoc ls)) a0 code with
      | None => false
      | Some _ =>
          (a0 mod 4 =? 0) && (Z.of_nat (length code) <? M32) &&
          forallb (fun i => (0 <=? iaddr a0 code i) && (iaddr a0 code i <? M32)) (seq 0 (S (length code)))
      end
  end.

Lemma link_ok_sound a0 code symtab : link_ok a0 code symtab = true ->
  exists ls L, layout a0 code = Some ls /\
    expand_code (mkenv (assoc symtab) (assoc ls)) a0 code = Some L /\
    a0 mod 4 = 0 /\ Z.of_nat (length code) < M32 /\ (forall i, 0 <= iaddr a0 code i < M32).
Proof.
  unfold link_ok. destruct (layout a0 code) as [ls|] eqn:E1; [|discriminate].
  destruct (expand_code (mkenv (assoc symtab) (assoc ls)) a0 code) as [L|] eqn:E2; [|discriminate].
  intros H. apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  apply Z.eqb_eq in H1. apply Z.ltb_lt in H2.
  exists ls, L. split; [reflexivity|]. split; [exact E2|]. split; [exact H1|]. split; [exact H2|]. apply hrange_of. exact H3.
Qed.

Definition cw_bne (x y: W) : bool := negb (Zmod.eqb x y).

Lemma step_bne s a b imm P
  (Hal: cw_bne (getr s a) (getr s b) = true -> Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
  T8Sim.step (Bne a b imm) s P =
  if cw_bne (getr s a) (getr s b)
  then P (mkst (regs s) (Utility.add (pc s) (ZToReg imm)) (Utility.add (pc s) (ZToReg imm)))
  else P (adv s).
Proof.
  unfold T8Sim.step, run. simpl.
  assert (E4: Zmod.unsigned (4 : Zmod (Z.pow_pos 2 32)) = 4) by reflexivity.
  unfold cw_bne in *.
  change (getr (start s) a) with (getr s a). change (getr (start s) b) with (getr s b).
  unfold when.
  destruct (negb (Zmod.eqb (getr s a) (getr s b))) eqn:E.
  - assert (Hal' := Hal). unfold Utility.add in Hal'. simpl in Hal'.
    specialize (Hal' eq_refl). simpl in E. rewrite E. rewrite E4, Hal'. simpl. reflexivity.
  - simpl in E. rewrite E. simpl. reflexivity.
Qed.

Lemma hg_bne (a b: int) : cw_bne (ZToReg (Int.unsigned a) : W) (ZToReg (Int.unsigned b)) = Int.cmpu Cne a b.
Proof. unfold cw_bne. rewrite eqb_int. reflexivity. Qed.

Definition cw_blt (x y: W) : bool := Zmod.signed x <? Zmod.signed y.

Lemma step_blt s a b imm P
  (Hal: cw_blt (getr s a) (getr s b) = true -> Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
  T8Sim.step (Blt a b imm) s P =
  if cw_blt (getr s a) (getr s b)
  then P (mkst (regs s) (Utility.add (pc s) (ZToReg imm)) (Utility.add (pc s) (ZToReg imm)))
  else P (adv s).
Proof.
  unfold T8Sim.step, run. simpl.
  assert (E4: Zmod.unsigned (4 : Zmod (Z.pow_pos 2 32)) = 4) by reflexivity.
  unfold cw_blt in *.
  change (getr (start s) a) with (getr s a). change (getr (start s) b) with (getr s b).
  unfold when.
  destruct (Zmod.signed (getr s a) <? Zmod.signed (getr s b)) eqn:E.
  - assert (Hal' := Hal). unfold Utility.add in Hal'. simpl in Hal'.
    specialize (Hal' eq_refl). simpl in E. rewrite E. rewrite E4, Hal'. simpl. reflexivity.
  - simpl in E. rewrite E. simpl. reflexivity.
Qed.

Lemma hg_blt (a b: int) : cw_blt (ZToReg (Int.unsigned a) : W) (ZToReg (Int.unsigned b)) = Int.cmp Clt a b.
Proof. unfold cw_blt. simpl. rewrite !signed_val. unfold Int.lt. destruct (zlt (Int.signed a) (Int.signed b)) as [L|L]; [apply Z.ltb_lt in L; rewrite L | apply Z.ltb_nlt in L; rewrite L]; reflexivity. Qed.

Definition cw_bge (x y: W) : bool := negb (Zmod.signed x <? Zmod.signed y).

Lemma step_bge s a b imm P
  (Hal: cw_bge (getr s a) (getr s b) = true -> Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
  T8Sim.step (Bge a b imm) s P =
  if cw_bge (getr s a) (getr s b)
  then P (mkst (regs s) (Utility.add (pc s) (ZToReg imm)) (Utility.add (pc s) (ZToReg imm)))
  else P (adv s).
Proof.
  unfold T8Sim.step, run. simpl.
  assert (E4: Zmod.unsigned (4 : Zmod (Z.pow_pos 2 32)) = 4) by reflexivity.
  unfold cw_bge in *.
  change (getr (start s) a) with (getr s a). change (getr (start s) b) with (getr s b).
  unfold when.
  destruct (negb (Zmod.signed (getr s a) <? Zmod.signed (getr s b))) eqn:E.
  - assert (Hal' := Hal). unfold Utility.add in Hal'. simpl in Hal'.
    specialize (Hal' eq_refl). simpl in E. rewrite E. rewrite E4, Hal'. simpl. reflexivity.
  - simpl in E. rewrite E. simpl. reflexivity.
Qed.

Lemma hg_bge (a b: int) : cw_bge (ZToReg (Int.unsigned a) : W) (ZToReg (Int.unsigned b)) = Int.cmp Cge a b.
Proof. unfold cw_bge. simpl. rewrite !signed_val. unfold Int.lt. destruct (zlt (Int.signed a) (Int.signed b)) as [L|L]; [apply Z.ltb_lt in L; rewrite L | apply Z.ltb_nlt in L; rewrite L]; reflexivity. Qed.

Definition cw_bltu (x y: W) : bool := Zmod.unsigned x <? Zmod.unsigned y.

Lemma step_bltu s a b imm P
  (Hal: cw_bltu (getr s a) (getr s b) = true -> Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
  T8Sim.step (Bltu a b imm) s P =
  if cw_bltu (getr s a) (getr s b)
  then P (mkst (regs s) (Utility.add (pc s) (ZToReg imm)) (Utility.add (pc s) (ZToReg imm)))
  else P (adv s).
Proof.
  unfold T8Sim.step, run. simpl.
  assert (E4: Zmod.unsigned (4 : Zmod (Z.pow_pos 2 32)) = 4) by reflexivity.
  unfold cw_bltu in *.
  change (getr (start s) a) with (getr s a). change (getr (start s) b) with (getr s b).
  unfold when.
  destruct (Zmod.unsigned (getr s a) <? Zmod.unsigned (getr s b)) eqn:E.
  - assert (Hal' := Hal). unfold Utility.add in Hal'. simpl in Hal'.
    specialize (Hal' eq_refl). simpl in E. rewrite E. rewrite E4, Hal'. simpl. reflexivity.
  - simpl in E. rewrite E. simpl. reflexivity.
Qed.

Lemma hg_bltu (a b: int) : cw_bltu (ZToReg (Int.unsigned a) : W) (ZToReg (Int.unsigned b)) = Int.cmpu Clt a b.
Proof. unfold cw_bltu. simpl. rewrite !Zmod.unsigned_of_Z. pose proof (Int.unsigned_range a) as H1. pose proof (Int.unsigned_range b) as H2. change Int.modulus with (Z.pow_pos 2 32) in H1, H2. change (Z.pow_pos 2 32) with 4294967296 in *. rewrite (Z.mod_small (Int.unsigned a)) by lia. rewrite (Z.mod_small (Int.unsigned b)) by lia. unfold Int.ltu. destruct (zlt (Int.unsigned a) (Int.unsigned b)) as [L|L]; [apply Z.ltb_lt in L; rewrite L | apply Z.ltb_nlt in L; rewrite L]; reflexivity. Qed.

Definition cw_bgeu (x y: W) : bool := negb (Zmod.unsigned x <? Zmod.unsigned y).

Lemma step_bgeu s a b imm P
  (Hal: cw_bgeu (getr s a) (getr s b) = true -> Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
  T8Sim.step (Bgeu a b imm) s P =
  if cw_bgeu (getr s a) (getr s b)
  then P (mkst (regs s) (Utility.add (pc s) (ZToReg imm)) (Utility.add (pc s) (ZToReg imm)))
  else P (adv s).
Proof.
  unfold T8Sim.step, run. simpl.
  assert (E4: Zmod.unsigned (4 : Zmod (Z.pow_pos 2 32)) = 4) by reflexivity.
  unfold cw_bgeu in *.
  change (getr (start s) a) with (getr s a). change (getr (start s) b) with (getr s b).
  unfold when.
  destruct (negb (Zmod.unsigned (getr s a) <? Zmod.unsigned (getr s b))) eqn:E.
  - assert (Hal' := Hal). unfold Utility.add in Hal'. simpl in Hal'.
    specialize (Hal' eq_refl). simpl in E. rewrite E. rewrite E4, Hal'. simpl. reflexivity.
  - simpl in E. rewrite E. simpl. reflexivity.
Qed.

Lemma hg_bgeu (a b: int) : cw_bgeu (ZToReg (Int.unsigned a) : W) (ZToReg (Int.unsigned b)) = Int.cmpu Cge a b.
Proof. unfold cw_bgeu. simpl. rewrite !Zmod.unsigned_of_Z. pose proof (Int.unsigned_range a) as H1. pose proof (Int.unsigned_range b) as H2. change Int.modulus with (Z.pow_pos 2 32) in H1, H2. change (Z.pow_pos 2 32) with 4294967296 in *. rewrite (Z.mod_small (Int.unsigned a)) by lia. rewrite (Z.mod_small (Int.unsigned b)) by lia. unfold Int.ltu. destruct (zlt (Int.unsigned a) (Int.unsigned b)) as [L|L]; [apply Z.ltb_lt in L; rewrite L | apply Z.ltb_nlt in L; rewrite L]; reflexivity. Qed.

Section Branch.
Variables (mk: Z -> Z -> Z -> InstructionI) (cwb: W -> W -> bool) (ci: int -> int -> bool) (ins: ireg0 -> ireg0 -> label -> instruction).
Hypothesis Hstep : forall s a b imm P,
  (cwb (getr s a) (getr s b) = true -> Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) ->
  T8Sim.step (mk a b imm) s P =
  (if cwb (getr s a) (getr s b)
   then P (mkst (regs s) (Utility.add (pc s) (ZToReg imm)) (Utility.add (pc s) (ZToReg imm)))
   else P (adv s)).
Hypothesis HG : forall a b, cwb (ZToReg (Int.unsigned a) : W) (ZToReg (Int.unsigned b)) = ci a b.
Hypothesis Hex : forall ge f rs m a b l n1 n2, rs##a = Vint n1 -> rs##b = Vint n2 ->
  exec_instr ge f (ins a b l) rs m = eval_branch f l rs m (Some (ci n1 n2)).

Lemma sim_branch addr bf (Hp: Archi.ptr64 = false) ge f m rs s s1 s2 l pos o a b T
  (S: srel addr rs s) (HPC: rs PC = Vptr bf o) (H1: rs##s1 = Vint a) (H2: rs##s2 = Vint b)
  (Hl: label_pos l 0 (fn_code f) = Some pos) (Hpos: 0 <= pos < M32) (HT: addr bf pos = T) (HT0: 0 <= T < M32)
  (Hal: ci a b = true -> T mod 4 = 0)
  (H4: addr bf (Ptrofs.unsigned o + 1) = addr bf (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (ins s1 s2 l) rs m = Next rs' m /\
    (forall Q, T8Sim.step (mk (r0num s1) (r0num s2) (T - addr bf (Ptrofs.unsigned o))) s Q = Q s') /\
    srel addr rs' s' /\ (forall w, rdb s' w = rdb s w).
Proof.
  pose proof S as S0. destruct S as (R & RP & b' & o' & HPC' & Hpcs).
  rewrite HPC in HPC'. inversion HPC'. subst b' o'. clear HPC'.
  assert (G: cwb (getr s (r0num s1)) (getr s (r0num s2)) = ci a b).
  { rewrite (rel_get0 rs s R s1 a H1), (rel_get0 rs s R s2 b H2). apply HG. }
  destruct (ci a b) eqn:Eab.
  - exists (rs#PC <- (Vptr bf (Ptrofs.repr pos))), (mkst (regs s) (ZToReg T) (ZToReg T)).
    split; [|split; [|split]].
    + rewrite (Hex ge f rs m s1 s2 l a b H1 H2), Eab.
      unfold eval_branch, goto_label. rewrite Hl, HPC. reflexivity.
    + intros Q.
      assert (E: Utility.add (pc s) (ZToReg (T - addr bf (Ptrofs.unsigned o))) = ZToReg T).
      { rewrite Hpcs. unfold Utility.add. simpl.
        change (ZToReg _) with (Zmod.of_Z (2^32) (addr bf (Ptrofs.unsigned o))).
        change (ZToReg (T - _)) with (Zmod.of_Z (2^32) (T - addr bf (Ptrofs.unsigned o))).
        rewrite <- Zmod.of_Z_add. f_equal. lia. }
      rewrite Hstep.
      * rewrite G, E. reflexivity.
      * intros _. rewrite E. change (ZToReg T) with (Zmod.of_Z (2^32) T). rewrite Zmod.unsigned_of_Z.
        rewrite (Z.mod_small T (2^32)) by (unfold M32 in HT0; change (2^32) with 4294967296; lia).
        exact (Hal eq_refl).
    + split; [|split].
      * intros r n H. rewrite Pregmap.gso in H by discriminate. apply R. exact H.
      * intros r b0 o0 H. rewrite Pregmap.gso in H by discriminate. apply RP. exact H.
      * exists bf, (Ptrofs.repr pos). rewrite Pregmap.gss. split; [reflexivity|]. simpl.
        rewrite (ptrofs_uns_repr Hp pos Hpos). rewrite HT. reflexivity.
    + intros w. reflexivity.
  - exists (nextinstr rs), (adv s). split; [|split; [|split]].
    + rewrite (Hex ge f rs m s1 s2 l a b H1 H2), Eab. reflexivity.
    + intros Q. rewrite Hstep.
      * rewrite G. reflexivity.
      * intros Hc. rewrite G in Hc. discriminate.
    + apply (next_srel addr Hp rs rs s s); try assumption; try reflexivity.
      * destruct S0 as (_ & _ & Pr). exact Pr.
      * intros b1 o1 H1'. rewrite HPC in H1'. inversion H1'. subst. exact H4.
    + intros w. apply rdb_adv.
Qed.
End Branch.

Lemma sim_bne addr bf (Hp: Archi.ptr64 = false) ge f m rs s s1 s2 l pos o a b T
  (S: srel addr rs s) (HPC: rs PC = Vptr bf o) (H1: rs##s1 = Vint a) (H2: rs##s2 = Vint b)
  (Hl: label_pos l 0 (fn_code f) = Some pos) (Hpos: 0 <= pos < M32) (HT: addr bf pos = T) (HT0: 0 <= T < M32)
  (Hal: Int.cmpu Cne a b = true -> T mod 4 = 0)
  (H4: addr bf (Ptrofs.unsigned o + 1) = addr bf (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Pbnew s1 s2 l) rs m = Next rs' m /\
    (forall Q, T8Sim.step (Bne (r0num s1) (r0num s2) (T - addr bf (Ptrofs.unsigned o))) s Q = Q s') /\
    srel addr rs' s' /\ (forall w, rdb s' w = rdb s w).
Proof.
  assert (HexX: forall ge f rs m a b l n1 n2, rs##a = Vint n1 -> rs##b = Vint n2 ->
    exec_instr ge f (Pbnew a b l) rs m = eval_branch f l rs m (Some (Int.cmpu Cne n1 n2))).
  { intros ge0 f0 rs0 m0 a0 b0 l0 n1 n2 E1 E2. simpl. rewrite E1, E2. reflexivity. }
  exact (sim_branch Bne cw_bne (Int.cmpu Cne) Pbnew step_bne hg_bne HexX addr bf Hp ge f m rs s s1 s2 l pos o a b T S HPC H1 H2 Hl Hpos HT HT0 Hal H4).
Qed.

Lemma sim_blt addr bf (Hp: Archi.ptr64 = false) ge f m rs s s1 s2 l pos o a b T
  (S: srel addr rs s) (HPC: rs PC = Vptr bf o) (H1: rs##s1 = Vint a) (H2: rs##s2 = Vint b)
  (Hl: label_pos l 0 (fn_code f) = Some pos) (Hpos: 0 <= pos < M32) (HT: addr bf pos = T) (HT0: 0 <= T < M32)
  (Hal: Int.cmp Clt a b = true -> T mod 4 = 0)
  (H4: addr bf (Ptrofs.unsigned o + 1) = addr bf (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Pbltw s1 s2 l) rs m = Next rs' m /\
    (forall Q, T8Sim.step (Blt (r0num s1) (r0num s2) (T - addr bf (Ptrofs.unsigned o))) s Q = Q s') /\
    srel addr rs' s' /\ (forall w, rdb s' w = rdb s w).
Proof.
  assert (HexX: forall ge f rs m a b l n1 n2, rs##a = Vint n1 -> rs##b = Vint n2 ->
    exec_instr ge f (Pbltw a b l) rs m = eval_branch f l rs m (Some (Int.cmp Clt n1 n2))).
  { intros ge0 f0 rs0 m0 a0 b0 l0 n1 n2 E1 E2. simpl. rewrite E1, E2. reflexivity. }
  exact (sim_branch Blt cw_blt (Int.cmp Clt) Pbltw step_blt hg_blt HexX addr bf Hp ge f m rs s s1 s2 l pos o a b T S HPC H1 H2 Hl Hpos HT HT0 Hal H4).
Qed.

Lemma sim_bge addr bf (Hp: Archi.ptr64 = false) ge f m rs s s1 s2 l pos o a b T
  (S: srel addr rs s) (HPC: rs PC = Vptr bf o) (H1: rs##s1 = Vint a) (H2: rs##s2 = Vint b)
  (Hl: label_pos l 0 (fn_code f) = Some pos) (Hpos: 0 <= pos < M32) (HT: addr bf pos = T) (HT0: 0 <= T < M32)
  (Hal: Int.cmp Cge a b = true -> T mod 4 = 0)
  (H4: addr bf (Ptrofs.unsigned o + 1) = addr bf (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Pbgew s1 s2 l) rs m = Next rs' m /\
    (forall Q, T8Sim.step (Bge (r0num s1) (r0num s2) (T - addr bf (Ptrofs.unsigned o))) s Q = Q s') /\
    srel addr rs' s' /\ (forall w, rdb s' w = rdb s w).
Proof.
  assert (HexX: forall ge f rs m a b l n1 n2, rs##a = Vint n1 -> rs##b = Vint n2 ->
    exec_instr ge f (Pbgew a b l) rs m = eval_branch f l rs m (Some (Int.cmp Cge n1 n2))).
  { intros ge0 f0 rs0 m0 a0 b0 l0 n1 n2 E1 E2. simpl. rewrite E1, E2. reflexivity. }
  exact (sim_branch Bge cw_bge (Int.cmp Cge) Pbgew step_bge hg_bge HexX addr bf Hp ge f m rs s s1 s2 l pos o a b T S HPC H1 H2 Hl Hpos HT HT0 Hal H4).
Qed.

Lemma sim_bltu addr bf (Hp: Archi.ptr64 = false) ge f m rs s s1 s2 l pos o a b T
  (S: srel addr rs s) (HPC: rs PC = Vptr bf o) (H1: rs##s1 = Vint a) (H2: rs##s2 = Vint b)
  (Hl: label_pos l 0 (fn_code f) = Some pos) (Hpos: 0 <= pos < M32) (HT: addr bf pos = T) (HT0: 0 <= T < M32)
  (Hal: Int.cmpu Clt a b = true -> T mod 4 = 0)
  (H4: addr bf (Ptrofs.unsigned o + 1) = addr bf (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Pbltuw s1 s2 l) rs m = Next rs' m /\
    (forall Q, T8Sim.step (Bltu (r0num s1) (r0num s2) (T - addr bf (Ptrofs.unsigned o))) s Q = Q s') /\
    srel addr rs' s' /\ (forall w, rdb s' w = rdb s w).
Proof.
  assert (HexX: forall ge f rs m a b l n1 n2, rs##a = Vint n1 -> rs##b = Vint n2 ->
    exec_instr ge f (Pbltuw a b l) rs m = eval_branch f l rs m (Some (Int.cmpu Clt n1 n2))).
  { intros ge0 f0 rs0 m0 a0 b0 l0 n1 n2 E1 E2. simpl. rewrite E1, E2. reflexivity. }
  exact (sim_branch Bltu cw_bltu (Int.cmpu Clt) Pbltuw step_bltu hg_bltu HexX addr bf Hp ge f m rs s s1 s2 l pos o a b T S HPC H1 H2 Hl Hpos HT HT0 Hal H4).
Qed.

Lemma sim_bgeu addr bf (Hp: Archi.ptr64 = false) ge f m rs s s1 s2 l pos o a b T
  (S: srel addr rs s) (HPC: rs PC = Vptr bf o) (H1: rs##s1 = Vint a) (H2: rs##s2 = Vint b)
  (Hl: label_pos l 0 (fn_code f) = Some pos) (Hpos: 0 <= pos < M32) (HT: addr bf pos = T) (HT0: 0 <= T < M32)
  (Hal: Int.cmpu Cge a b = true -> T mod 4 = 0)
  (H4: addr bf (Ptrofs.unsigned o + 1) = addr bf (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Pbgeuw s1 s2 l) rs m = Next rs' m /\
    (forall Q, T8Sim.step (Bgeu (r0num s1) (r0num s2) (T - addr bf (Ptrofs.unsigned o))) s Q = Q s') /\
    srel addr rs' s' /\ (forall w, rdb s' w = rdb s w).
Proof.
  assert (HexX: forall ge f rs m a b l n1 n2, rs##a = Vint n1 -> rs##b = Vint n2 ->
    exec_instr ge f (Pbgeuw a b l) rs m = eval_branch f l rs m (Some (Int.cmpu Cge n1 n2))).
  { intros ge0 f0 rs0 m0 a0 b0 l0 n1 n2 E1 E2. simpl. rewrite E1, E2. reflexivity. }
  exact (sim_branch Bgeu cw_bgeu (Int.cmpu Cge) Pbgeuw step_bgeu hg_bgeu HexX addr bf Hp ge f m rs s s1 s2 l pos o a b T S HPC H1 H2 Hl Hpos HT HT0 Hal H4).
Qed.

(** * Répartition par instruction *)

(** Adresse plate d'un décalage [i] du bloc [b] : pour le bloc de code [bf], [iaddr] ; pour les autres blocs, [symaddr]
    (placement des données et des autres fonctions dans l'image liée, hypothèse du lien avec la table de symboles). *)
Definition laddr (bf: block) (a0: Z) (code: list instruction) (symaddr: block -> Z -> Z) (b: block) (i: Z) : Z :=
  if eq_block b bf then iaddr a0 code (Z.to_nat i) else symaddr b i.

(** Opérandes que la simulation sait traiter pour chaque forme (le reste : [False], donc non couvert). *)
Definition ops_ok (ge: genv) (addr: block -> Z -> Z) (symtab: list (positive * Z)) (rs: regset) (ins: instruction) : Prop :=
  match ins with
  | Pmv _ s1 => exists n, rs (IR s1) = Vint n
  | Paddiw _ s1 _ => exists n, rs##s1 = Vint n
  | Paddw _ a b => (exists n, rs##a = Vint n) /\ (exists n, rs##b = Vint n)
  | Pslliw _ s1 imm | Psrliw _ s1 imm | Psraiw _ s1 imm => (exists n, rs##s1 = Vint n) /\ Int.ltu imm Int.iwordsize = true
  | Psllw _ a b | Psrlw _ a b | Psraw _ a b => (exists n, rs##a = Vint n) /\ (exists n2, rs##b = Vint n2 /\ Int.ltu n2 Int.iwordsize = true)
  | Pandiw _ s1 _ | Poriw _ s1 _ | Pxoriw _ s1 _ | Psltiw _ s1 _ | Psltiuw _ s1 _ => exists n, rs##s1 = Vint n
  | Psubw _ a b | Pandw _ a b | Porw _ a b | Pxorw _ a b | Psltw _ a b | Psltuw _ a b => (exists n, rs##a = Vint n) /\ (exists n, rs##b = Vint n)
  | Pluiw _ _ => True
  | Pbeqw a b _ | Pbnew a b _ | Pbltw a b _ | Pbgew a b _ | Pbltuw a b _ | Pbgeuw a b _ => (exists n, rs##a = Vint n) /\ (exists n, rs##b = Vint n)
  | Pj_l _ => True
  | Pjal_s sy _ => exists bs a, Genv.find_symbol ge sy = Some bs /\ assoc symtab sy = Some a /\ addr bs 0 = a /\ 0 <= a < M32 /\ a mod 4 = 0
  | Ploadsymbol _ sy o => exists bs a, Genv.find_symbol ge sy = Some bs /\ assoc symtab sy = Some a /\
      (forall z, addr bs z = a + z) /\ Ptrofs.intval o = Ptrofs.unsigned o /\ Ptrofs.unsigned o < 2147483648
  | Plabel _ | Pcfi_rel_offset _ => True
  | _ => False
  end.

Lemma label_pos_le l c : forall p q, label_pos l p c = Some q -> q <= p + Z.of_nat (length c).
Proof.
  induction c as [|x r IH]; intros p q H; simpl in H; [discriminate|].
  destruct (is_label l x).
  - inversion H. subst. simpl. lia.
  - apply IH in H. simpl. lia.
Qed.
Lemma s32_small x : 0 <= x < 2147483648 -> T8Validate.s32 x = x.
Proof.
  intros H. unfold T8Validate.s32. rewrite Z.mod_small by lia.
  destruct (x >=? 2147483648) eqn:E; [apply Z.geb_le in E; lia | reflexivity].
Qed.
Section Link.
Variables (ge: genv) (f: function) (bf: block) (a0: Z) (symtab ls: list (positive * Z)) (L: list Instruction)
          (symaddr: block -> Z -> Z) (m: Memory.Mem.mem).
Variable Hp : Archi.ptr64 = false.
Variable Hlay : layout a0 (fn_code f) = Some ls.
Variable Hexp : expand_code (mkenv (assoc symtab) (assoc ls)) a0 (fn_code f) = Some L.
Variable Ha0 : a0 mod 4 = 0.
Variable Hrange : forall i, 0 <= iaddr a0 (fn_code f) i < M32.
Variable Hlen : Z.of_nat (length (fn_code f)) < M32.
Local Notation addr := (laddr bf a0 (fn_code f) symaddr).
Local Notation env := (mkenv (assoc symtab) (assoc ls)).

Lemma addr_bf i : 0 <= i -> addr bf i = iaddr a0 (fn_code f) (Z.to_nat i).
Proof. intros _. unfold laddr. destruct (eq_block bf bf); [reflexivity | congruence]. Qed.

Lemma nextaddr o ins :
  nth_error (fn_code f) (Z.to_nat (Ptrofs.unsigned o)) = Some ins ->
  addr bf (Ptrofs.unsigned o + 1) = addr bf (Ptrofs.unsigned o) + 4 * sz ins /\ Ptrofs.unsigned o + 1 < M32.
Proof.
  intros Hi. pose proof (Ptrofs.unsigned_range o) as R0.
  assert (Hk: Ptrofs.unsigned o >= 0) by lia.
  rewrite (addr_bf (Ptrofs.unsigned o + 1) ltac:(lia)), (addr_bf (Ptrofs.unsigned o) ltac:(lia)).
  replace (Z.to_nat (Ptrofs.unsigned o + 1)) with (S (Z.to_nat (Ptrofs.unsigned o))) by lia.
  split; [apply iaddr_S; exact Hi|].
  assert (Hs: (Z.to_nat (Ptrofs.unsigned o) < length (fn_code f))%nat) by (apply nth_error_Some; rewrite Hi; discriminate).
  apply Nat2Z.inj_lt in Hs. rewrite Z2Nat.id in Hs by lia. lia.
Qed.

Lemma step_add s rd a b P : T8Sim.step (Decode.Add rd a b) s P = P (adv (setr s rd (Utility.add (getr s a) (getr s b)))).
Proof. unfold T8Sim.step, run. simpl. unfold adv, setr. destruct (rd =? 0); reflexivity. Qed.

Lemma step_sub s rd a b P : T8Sim.step (Decode.Sub rd a b) s P = P (adv (setr s rd (Utility.sub (getr s a) (getr s b)))).
Proof. unfold T8Sim.step, run. simpl. unfold adv, setr. destruct (rd =? 0); reflexivity. Qed.

Lemma step_and s rd a b P : T8Sim.step (Decode.And rd a b) s P = P (adv (setr s rd (Utility.and (getr s a) (getr s b)))).
Proof. unfold T8Sim.step, run. simpl. unfold adv, setr. destruct (rd =? 0); reflexivity. Qed.

Lemma step_or s rd a b P : T8Sim.step (Decode.Or rd a b) s P = P (adv (setr s rd (Utility.or (getr s a) (getr s b)))).
Proof. unfold T8Sim.step, run. simpl. unfold adv, setr. destruct (rd =? 0); reflexivity. Qed.

Lemma step_xor s rd a b P : T8Sim.step (Decode.Xor rd a b) s P = P (adv (setr s rd (Utility.xor (getr s a) (getr s b)))).
Proof. unfold T8Sim.step, run. simpl. unfold adv, setr. destruct (rd =? 0); reflexivity. Qed.

Lemma step_andi s rd a imm P : T8Sim.step (Decode.Andi rd a imm) s P = P (adv (setr s rd (Utility.and (getr s a) (ZToReg imm)))).
Proof. unfold T8Sim.step, run. simpl. unfold adv, setr. destruct (rd =? 0); reflexivity. Qed.

Lemma step_ori s rd a imm P : T8Sim.step (Decode.Ori rd a imm) s P = P (adv (setr s rd (Utility.or (getr s a) (ZToReg imm)))).
Proof. unfold T8Sim.step, run. simpl. unfold adv, setr. destruct (rd =? 0); reflexivity. Qed.

Lemma step_xori s rd a imm P : T8Sim.step (Decode.Xori rd a imm) s P = P (adv (setr s rd (Utility.xor (getr s a) (ZToReg imm)))).
Proof. unfold T8Sim.step, run. simpl. unfold adv, setr. destruct (rd =? 0); reflexivity. Qed.

Lemma step_slt s rd a b P : T8Sim.step (Decode.Slt rd a b) s P = P (adv (setr s rd (if Utility.signed_less_than (getr s a) (getr s b) then ZToReg 1 else ZToReg 0))).
Proof. unfold T8Sim.step, run. simpl. unfold adv, setr. destruct (rd =? 0); reflexivity. Qed.

Lemma step_sltu s rd a b P : T8Sim.step (Decode.Sltu rd a b) s P = P (adv (setr s rd (if Utility.ltu (getr s a) (getr s b) then ZToReg 1 else ZToReg 0))).
Proof. unfold T8Sim.step, run. simpl. unfold adv, setr. destruct (rd =? 0); reflexivity. Qed.

Lemma step_slti s rd a imm P : T8Sim.step (Decode.Slti rd a imm) s P = P (adv (setr s rd (if Utility.signed_less_than (getr s a) (ZToReg imm) then ZToReg 1 else ZToReg 0))).
Proof. unfold T8Sim.step, run. simpl. unfold adv, setr. destruct (rd =? 0); reflexivity. Qed.

Lemma step_sltiu s rd a imm P : T8Sim.step (Decode.Sltiu rd a imm) s P = P (adv (setr s rd (if Utility.ltu (getr s a) (ZToReg imm) then ZToReg 1 else ZToReg 0))).
Proof. unfold T8Sim.step, run. simpl. unfold adv, setr. destruct (rd =? 0); reflexivity. Qed.

Lemma step_srli s rd a sh P : T8Sim.step (Srli rd a sh) s P = P (adv (setr s rd (Utility.srl (getr s a) sh))).
Proof. unfold T8Sim.step, run. simpl. unfold adv, setr. destruct (rd =? 0); reflexivity. Qed.

Lemma step_srai s rd a sh P : T8Sim.step (Srai rd a sh) s P = P (adv (setr s rd (Utility.sra (getr s a) sh))).
Proof. unfold T8Sim.step, run. simpl. unfold adv, setr. destruct (rd =? 0); reflexivity. Qed.

Lemma step_sll s rd a b P : T8Sim.step (Decode.Sll rd a b) s P = P (adv (setr s rd (Utility.sll (getr s a) (Utility.regToShamt (getr s b))))).
Proof. unfold T8Sim.step, run. simpl. unfold adv, setr. destruct (rd =? 0); reflexivity. Qed.

Lemma step_srl s rd a b P : T8Sim.step (Decode.Srl rd a b) s P = P (adv (setr s rd (Utility.srl (getr s a) (Utility.regToShamt (getr s b))))).
Proof. unfold T8Sim.step, run. simpl. unfold adv, setr. destruct (rd =? 0); reflexivity. Qed.

Lemma step_sra s rd a b P : T8Sim.step (Decode.Sra rd a b) s P = P (adv (setr s rd (Utility.sra (getr s a) (Utility.regToShamt (getr s b))))).
Proof. unfold T8Sim.step, run. simpl. unfold adv, setr. destruct (rd =? 0); reflexivity. Qed.

Lemma step_slli s rd a sh P : T8Sim.step (Slli rd a sh) s P = P (adv (setr s rd (Utility.sll (getr s a) sh))).
Proof. unfold T8Sim.step, run. simpl. unfold adv, setr. destruct (rd =? 0); reflexivity. Qed.
Lemma sim_instr rs s o ins l
  (S: srel addr rs s) (HPC: rs PC = Vptr bf o)
  (Hi: nth_error (fn_code f) (Z.to_nat (Ptrofs.unsigned o)) = Some ins)
  (Hl: expand env (addr bf (Ptrofs.unsigned o)) ins = Some l)
  (Hops: ops_ok ge addr symtab rs ins) :
  exists rs' s', exec_instr ge f ins rs m = Next rs' m /\ (forall Q, steps l s Q = Q s') /\ srel addr rs' s' /\
    (forall w, rdb s' w = rdb s w).
Proof.
  destruct (nextaddr o ins Hi) as [Hn1 Hn2].
  pose proof S as S0. destruct S as (R & RP & Pr).
  assert (H4g: sz ins = 1 -> forall b o', rs PC = Vptr b o' ->
    addr b (Ptrofs.unsigned o' + 1) = addr b (Ptrofs.unsigned o') + 4 /\ Ptrofs.unsigned o' + 1 < M32).
  { intros Hsz b o' H. rewrite HPC in H. inversion H. subst. split; [|exact Hn2]. rewrite Hn1, Hsz. lia. }
  assert (H0g: sz ins = 0 -> forall b o', rs PC = Vptr b o' ->
    addr b (Ptrofs.unsigned o' + 1) = addr b (Ptrofs.unsigned o') /\ Ptrofs.unsigned o' + 1 < M32).
  { intros Hsz b o' H. rewrite HPC in H. inversion H. subst. split; [|exact Hn2]. rewrite Hn1, Hsz. lia. }
  destruct ins; simpl in Hops; cbn [expand] in Hl; try (exfalso; exact Hops); try discriminate.
  - (* Pmv *)
    destruct Hops as [n Hn]. inversion Hl. subst l.
    exists (nextinstr (rs#(IR rd) <- (Vint n))), (adv (setr s (rnum rd) (ZToReg (Int.unsigned n)))).
    split; [|split; [|split]].
    + simpl. rewrite Hn. reflexivity.
    + intros Q. rewrite steps_one, step_addi, (R _ n Hn), val_mv. reflexivity.
    + apply lift_alu; [exact Hp | exact S0 | apply H4g; reflexivity].
    + intros w. rewrite rdb_adv, rdb_setr; [reflexivity | pose proof (rnum_small rd); unfold MB; lia].
  - (* Paddiw *)
    destruct Hops as [n Hn]. inversion Hl. subst l.
    exists (nextinstr (rs#(IR rd) <- (Vint (Int.add n imm)))), (adv (setr s (rnum rd) (ZToReg (Int.unsigned (Int.add n imm))))).
    split; [|split; [|split]].
    + simpl. rewrite Hn. reflexivity.
    + intros Q. rewrite steps_one, step_addi, (rel_get0 rs s R _ n Hn), val_addi. reflexivity.
    + apply lift_alu; [exact Hp | exact S0 | apply H4g; reflexivity].
    + intros w. rewrite rdb_adv, rdb_setr; [reflexivity | pose proof (rnum_small rd); unfold MB; lia].
  - (* Psltiw *)
    destruct Hops as [n Hn]. inversion Hl. subst l.
    exists (nextinstr (rs#(IR rd) <- (Vint (if Int.lt n imm then Int.one else Int.zero)))), (adv (setr s (rnum rd) (ZToReg (Int.unsigned (if Int.lt n imm then Int.one else Int.zero))))).
    split; [|split; [|split]].
    + simpl. rewrite Hn. unfold Val.cmp, Val.cmp_bool, Val.of_optbool, Int.cmp, Val.of_bool. destruct (Int.lt n imm); reflexivity.
    + intros Q. rewrite steps_one, step_slti, (rel_get0 rs s R _ n Hn), val_slti. reflexivity.
    + apply lift_alu; [exact Hp | exact S0 | apply H4g; reflexivity].
    + intros w. rewrite rdb_adv, rdb_setr; [reflexivity | pose proof (rnum_small rd); unfold MB; lia].
  - (* Psltiuw *)
    destruct Hops as [n Hn]. inversion Hl. subst l.
    exists (nextinstr (rs#(IR rd) <- (Vint (if Int.ltu n imm then Int.one else Int.zero)))), (adv (setr s (rnum rd) (ZToReg (Int.unsigned (if Int.ltu n imm then Int.one else Int.zero))))).
    split; [|split; [|split]].
    + simpl. rewrite Hn. unfold Val.cmpu, Val.cmpu_bool, Val.of_optbool, Int.cmpu, Val.of_bool. destruct (Int.ltu n imm); reflexivity.
    + intros Q. rewrite steps_one, step_sltiu, (rel_get0 rs s R _ n Hn), val_sltiu. reflexivity.
    + apply lift_alu; [exact Hp | exact S0 | apply H4g; reflexivity].
    + intros w. rewrite rdb_adv, rdb_setr; [reflexivity | pose proof (rnum_small rd); unfold MB; lia].
  - (* Pandiw *)
    destruct Hops as [n Hn]. inversion Hl. subst l.
    exists (nextinstr (rs#(IR rd) <- (Vint (Int.and n imm)))), (adv (setr s (rnum rd) (ZToReg (Int.unsigned (Int.and n imm))))).
    split; [|split; [|split]].
    + simpl. rewrite Hn. reflexivity.
    + intros Q. rewrite steps_one, step_andi, (rel_get0 rs s R _ n Hn), val_andi. reflexivity.
    + apply lift_alu; [exact Hp | exact S0 | apply H4g; reflexivity].
    + intros w. rewrite rdb_adv, rdb_setr; [reflexivity | pose proof (rnum_small rd); unfold MB; lia].
  - (* Poriw *)
    destruct Hops as [n Hn]. inversion Hl. subst l.
    exists (nextinstr (rs#(IR rd) <- (Vint (Int.or n imm)))), (adv (setr s (rnum rd) (ZToReg (Int.unsigned (Int.or n imm))))).
    split; [|split; [|split]].
    + simpl. rewrite Hn. reflexivity.
    + intros Q. rewrite steps_one, step_ori, (rel_get0 rs s R _ n Hn), val_ori. reflexivity.
    + apply lift_alu; [exact Hp | exact S0 | apply H4g; reflexivity].
    + intros w. rewrite rdb_adv, rdb_setr; [reflexivity | pose proof (rnum_small rd); unfold MB; lia].
  - (* Pxoriw *)
    destruct Hops as [n Hn]. inversion Hl. subst l.
    exists (nextinstr (rs#(IR rd) <- (Vint (Int.xor n imm)))), (adv (setr s (rnum rd) (ZToReg (Int.unsigned (Int.xor n imm))))).
    split; [|split; [|split]].
    + simpl. rewrite Hn. reflexivity.
    + intros Q. rewrite steps_one, step_xori, (rel_get0 rs s R _ n Hn), val_xori. reflexivity.
    + apply lift_alu; [exact Hp | exact S0 | apply H4g; reflexivity].
    + intros w. rewrite rdb_adv, rdb_setr; [reflexivity | pose proof (rnum_small rd); unfold MB; lia].
  - (* Pslliw *)
    destruct Hops as [[n Hn] Hlt]. inversion Hl. subst l.
    exists (nextinstr (rs#(IR rd) <- (Vint (Int.shl n imm)))), (adv (setr s (rnum rd) (ZToReg (Int.unsigned (Int.shl n imm))))).
    split; [|split; [|split]].
    + simpl. rewrite Hn. simpl. rewrite Hlt. reflexivity.
    + intros Q. rewrite steps_one, step_slli, (rel_get0 rs s R _ n Hn), val_slli by exact Hlt. reflexivity.
    + apply lift_alu; [exact Hp | exact S0 | apply H4g; reflexivity].
    + intros w. rewrite rdb_adv, rdb_setr; [reflexivity | pose proof (rnum_small rd); unfold MB; lia].
  - (* Psrliw *)
    destruct Hops as [[n Hn] Hlt]. inversion Hl. subst l.
    exists (nextinstr (rs#(IR rd) <- (Vint (Int.shru n imm)))), (adv (setr s (rnum rd) (ZToReg (Int.unsigned (Int.shru n imm))))).
    split; [|split; [|split]].
    + simpl. rewrite Hn. simpl. rewrite Hlt. reflexivity.
    + intros Q. rewrite steps_one, step_srli, (rel_get0 rs s R _ n Hn), val_srl by exact Hlt. reflexivity.
    + apply lift_alu; [exact Hp | exact S0 | apply H4g; reflexivity].
    + intros w. rewrite rdb_adv, rdb_setr; [reflexivity | pose proof (rnum_small rd); unfold MB; lia].
  - (* Psraiw *)
    destruct Hops as [[n Hn] Hlt]. inversion Hl. subst l.
    exists (nextinstr (rs#(IR rd) <- (Vint (Int.shr n imm)))), (adv (setr s (rnum rd) (ZToReg (Int.unsigned (Int.shr n imm))))).
    split; [|split; [|split]].
    + simpl. rewrite Hn. simpl. rewrite Hlt. reflexivity.
    + intros Q. rewrite steps_one, step_srai, (rel_get0 rs s R _ n Hn), val_sra by exact Hlt. reflexivity.
    + apply lift_alu; [exact Hp | exact S0 | apply H4g; reflexivity].
    + intros w. rewrite rdb_adv, rdb_setr; [reflexivity | pose proof (rnum_small rd); unfold MB; lia].
  - (* Pluiw *)
    inversion Hl. subst l.
    destruct (expand_lui env (addr bf (Ptrofs.unsigned o)) rd imm) as [_ Hm].
    exists (nextinstr (rs#(IR rd) <- (Vint (Int.shl imm (Int.repr 12))))), (adv (setr s (rnum rd) (ZToReg (Int.unsigned (Int.shl imm (Int.repr 12)))))).
    split; [|split; [|split]].
    + simpl. reflexivity.
    + intros Q. rewrite steps_one, step_lui, (val_lui imm _ Hm). reflexivity.
    + apply lift_alu; [exact Hp | exact S0 | apply H4g; reflexivity].
    + intros w. rewrite rdb_adv, rdb_setr; [reflexivity | pose proof (rnum_small rd); unfold MB; lia].
  - (* Paddw *)
    destruct Hops as [[n1 H1] [n2 H2]]. inversion Hl. subst l.
    exists (nextinstr (rs#(IR rd) <- (Vint (Int.add n1 n2)))), (adv (setr s (rnum rd) (ZToReg (Int.unsigned (Int.add n1 n2))))).
    split; [|split; [|split]].
    + simpl. rewrite H1, H2. reflexivity.
    + intros Q. rewrite steps_one, step_add, (rel_get0 rs s R _ n1 H1), (rel_get0 rs s R _ n2 H2), val_add. reflexivity.
    + apply lift_alu; [exact Hp | exact S0 | apply H4g; reflexivity].
    + intros w. rewrite rdb_adv, rdb_setr; [reflexivity | pose proof (rnum_small rd); unfold MB; lia].
  - (* Psubw *)
    destruct Hops as [[n1 H1] [n2 H2]]. inversion Hl. subst l.
    exists (nextinstr (rs#(IR rd) <- (Vint (Int.sub n1 n2)))), (adv (setr s (rnum rd) (ZToReg (Int.unsigned (Int.sub n1 n2))))).
    split; [|split; [|split]].
    + simpl. rewrite H1, H2. reflexivity.
    + intros Q. rewrite steps_one, step_sub, (rel_get0 rs s R _ n1 H1), (rel_get0 rs s R _ n2 H2), val_sub. reflexivity.
    + apply lift_alu; [exact Hp | exact S0 | apply H4g; reflexivity].
    + intros w. rewrite rdb_adv, rdb_setr; [reflexivity | pose proof (rnum_small rd); unfold MB; lia].
  - (* Psltw *)
    destruct Hops as [[n1 H1] [n2 H2]]. inversion Hl. subst l.
    exists (nextinstr (rs#(IR rd) <- (Vint (if Int.lt n1 n2 then Int.one else Int.zero)))), (adv (setr s (rnum rd) (ZToReg (Int.unsigned (if Int.lt n1 n2 then Int.one else Int.zero))))).
    split; [|split; [|split]].
    + simpl. rewrite H1, H2. unfold Val.cmp, Val.cmp_bool, Val.of_optbool, Int.cmp, Val.of_bool. destruct (Int.lt n1 n2); reflexivity.
    + intros Q. rewrite steps_one, step_slt, (rel_get0 rs s R _ n1 H1), (rel_get0 rs s R _ n2 H2), val_slt. reflexivity.
    + apply lift_alu; [exact Hp | exact S0 | apply H4g; reflexivity].
    + intros w. rewrite rdb_adv, rdb_setr; [reflexivity | pose proof (rnum_small rd); unfold MB; lia].
  - (* Psltuw *)
    destruct Hops as [[n1 H1] [n2 H2]]. inversion Hl. subst l.
    exists (nextinstr (rs#(IR rd) <- (Vint (if Int.ltu n1 n2 then Int.one else Int.zero)))), (adv (setr s (rnum rd) (ZToReg (Int.unsigned (if Int.ltu n1 n2 then Int.one else Int.zero))))).
    split; [|split; [|split]].
    + simpl. rewrite H1, H2. unfold Val.cmpu, Val.cmpu_bool, Val.of_optbool, Int.cmpu, Val.of_bool. destruct (Int.ltu n1 n2); reflexivity.
    + intros Q. rewrite steps_one, step_sltu, (rel_get0 rs s R _ n1 H1), (rel_get0 rs s R _ n2 H2), val_sltu. reflexivity.
    + apply lift_alu; [exact Hp | exact S0 | apply H4g; reflexivity].
    + intros w. rewrite rdb_adv, rdb_setr; [reflexivity | pose proof (rnum_small rd); unfold MB; lia].
  - (* Pandw *)
    destruct Hops as [[n1 H1] [n2 H2]]. inversion Hl. subst l.
    exists (nextinstr (rs#(IR rd) <- (Vint (Int.and n1 n2)))), (adv (setr s (rnum rd) (ZToReg (Int.unsigned (Int.and n1 n2))))).
    split; [|split; [|split]].
    + simpl. rewrite H1, H2. reflexivity.
    + intros Q. rewrite steps_one, step_and, (rel_get0 rs s R _ n1 H1), (rel_get0 rs s R _ n2 H2), val_and. reflexivity.
    + apply lift_alu; [exact Hp | exact S0 | apply H4g; reflexivity].
    + intros w. rewrite rdb_adv, rdb_setr; [reflexivity | pose proof (rnum_small rd); unfold MB; lia].
  - (* Porw *)
    destruct Hops as [[n1 H1] [n2 H2]]. inversion Hl. subst l.
    exists (nextinstr (rs#(IR rd) <- (Vint (Int.or n1 n2)))), (adv (setr s (rnum rd) (ZToReg (Int.unsigned (Int.or n1 n2))))).
    split; [|split; [|split]].
    + simpl. rewrite H1, H2. reflexivity.
    + intros Q. rewrite steps_one, step_or, (rel_get0 rs s R _ n1 H1), (rel_get0 rs s R _ n2 H2), val_or. reflexivity.
    + apply lift_alu; [exact Hp | exact S0 | apply H4g; reflexivity].
    + intros w. rewrite rdb_adv, rdb_setr; [reflexivity | pose proof (rnum_small rd); unfold MB; lia].
  - (* Pxorw *)
    destruct Hops as [[n1 H1] [n2 H2]]. inversion Hl. subst l.
    exists (nextinstr (rs#(IR rd) <- (Vint (Int.xor n1 n2)))), (adv (setr s (rnum rd) (ZToReg (Int.unsigned (Int.xor n1 n2))))).
    split; [|split; [|split]].
    + simpl. rewrite H1, H2. reflexivity.
    + intros Q. rewrite steps_one, step_xor, (rel_get0 rs s R _ n1 H1), (rel_get0 rs s R _ n2 H2), val_xor. reflexivity.
    + apply lift_alu; [exact Hp | exact S0 | apply H4g; reflexivity].
    + intros w. rewrite rdb_adv, rdb_setr; [reflexivity | pose proof (rnum_small rd); unfold MB; lia].
  - (* Psllw *)
    destruct Hops as [[n1 H1] [n2 [H2 Hlt]]]. inversion Hl. subst l.
    exists (nextinstr (rs#(IR rd) <- (Vint (Int.shl n1 n2)))), (adv (setr s (rnum rd) (ZToReg (Int.unsigned (Int.shl n1 n2))))).
    split; [|split; [|split]].
    + simpl. rewrite H1, H2. simpl. rewrite Hlt. reflexivity.
    + intros Q. rewrite steps_one, step_sll, (rel_get0 rs s R _ n1 H1), (rel_get0 rs s R _ n2 H2), val_sll_r by exact Hlt. reflexivity.
    + apply lift_alu; [exact Hp | exact S0 | apply H4g; reflexivity].
    + intros w. rewrite rdb_adv, rdb_setr; [reflexivity | pose proof (rnum_small rd); unfold MB; lia].
  - (* Psrlw *)
    destruct Hops as [[n1 H1] [n2 [H2 Hlt]]]. inversion Hl. subst l.
    exists (nextinstr (rs#(IR rd) <- (Vint (Int.shru n1 n2)))), (adv (setr s (rnum rd) (ZToReg (Int.unsigned (Int.shru n1 n2))))).
    split; [|split; [|split]].
    + simpl. rewrite H1, H2. simpl. rewrite Hlt. reflexivity.
    + intros Q. rewrite steps_one, step_srl, (rel_get0 rs s R _ n1 H1), (rel_get0 rs s R _ n2 H2), val_srl_r by exact Hlt. reflexivity.
    + apply lift_alu; [exact Hp | exact S0 | apply H4g; reflexivity].
    + intros w. rewrite rdb_adv, rdb_setr; [reflexivity | pose proof (rnum_small rd); unfold MB; lia].
  - (* Psraw *)
    destruct Hops as [[n1 H1] [n2 [H2 Hlt]]]. inversion Hl. subst l.
    exists (nextinstr (rs#(IR rd) <- (Vint (Int.shr n1 n2)))), (adv (setr s (rnum rd) (ZToReg (Int.unsigned (Int.shr n1 n2))))).
    split; [|split; [|split]].
    + simpl. rewrite H1, H2. simpl. rewrite Hlt. reflexivity.
    + intros Q. rewrite steps_one, step_sra, (rel_get0 rs s R _ n1 H1), (rel_get0 rs s R _ n2 H2), val_sra_r by exact Hlt. reflexivity.
    + apply lift_alu; [exact Hp | exact S0 | apply H4g; reflexivity].
    + intros w. rewrite rdb_adv, rdb_setr; [reflexivity | pose proof (rnum_small rd); unfold MB; lia].
  - (* Pj_l *)
    lazymatch goal with |- context [Pj_l ?x] => remember x as lbl end.
    cbn in Hl. destruct (assoc ls lbl) as [t|] eqn:Et; [|discriminate]. cbn [bind] in Hl. inversion Hl. subst l.
    destruct (assoc_label_pos _ _ _ 0 _ _ Hlay Et) as [q Hq].
    pose proof (layout_label _ _ _ 0 _ _ Hlay Hq) as Ht. rewrite Et in Ht. inversion Ht. subst t. clear Ht.
    pose proof (label_pos_gt _ _ _ _ Hq) as Hq0. pose proof (label_pos_le _ _ _ _ Hq) as Hq1.
    assert (HT: addr bf q = iaddr a0 (fn_code f) (Z.to_nat (q - 0))) by (rewrite (addr_bf q ltac:(lia)); f_equal; f_equal; lia).
    assert (HT0 := Hrange (Z.to_nat (q - 0))).
    assert (Hal: iaddr a0 (fn_code f) (Z.to_nat (q - 0)) mod 4 = 0) by (apply iaddr_mod4; exact Ha0).
    destruct (sim_j addr bf Hp ge f m rs s lbl q o _ S0 HPC Hq ltac:(lia) HT HT0 Hal) as (Hex & Hst & Hs).
    exists (rs#PC <- (Vptr bf (Ptrofs.repr q))), (mkst (regs s) (ZToReg (iaddr a0 (fn_code f) (Z.to_nat (q - 0)))) (ZToReg (iaddr a0 (fn_code f) (Z.to_nat (q - 0))))).
    split; [exact Hex | split; [intros Q; rewrite steps_one; apply Hst | split; [exact Hs | intros w; reflexivity]]].
  - (* Pjal_s *)
    lazymatch goal with |- context [Pjal_s ?x ?y] => remember x as sy_; remember y as sg_ end.
    destruct Hops as (bs & a & Hsym & Hsa & Haddr & Hr & Hal).
    cbn in Hl. rewrite Hsa in Hl. cbn [bind] in Hl. inversion Hl. subst l.
    assert (HT0: 0 <= addr bs 0 < M32) by (rewrite Haddr; exact Hr).
    assert (Hal': addr bs 0 mod 4 = 0) by (rewrite Haddr; exact Hal).
    destruct (sim_call addr Hp ge f m rs s sy_ sg_ o bf bs S0 HPC Hsym HT0 Hal' (H4g eq_refl bf o HPC)) as (Hex & Hst & Hs).
    rewrite Haddr in Hst.
    eexists _, _. split; [exact Hex | split; [intros Q; rewrite steps_one; apply Hst | split; [rewrite Haddr in Hs; exact Hs | intros w; rewrite rdb_mkst, rdb_setr; [reflexivity | pose proof (rnum_small X1); unfold MB; lia]]]].  - (* Pbeqw *)
    lazymatch goal with |- context [Pbeqw ?x ?y ?z] => remember x as ra; remember y as rb; remember z as lbl end.
    destruct Hops as [[n1 H1] [n2 H2]].
    cbn in Hl. destruct (assoc ls lbl) as [t|] eqn:Et; [|discriminate]. cbn [bind] in Hl. inversion Hl. subst l.
    destruct (assoc_label_pos _ _ _ 0 _ _ Hlay Et) as [q Hq].
    pose proof (layout_label _ _ _ 0 _ _ Hlay Hq) as Ht. rewrite Et in Ht. inversion Ht. subst t. clear Ht.
    pose proof (label_pos_gt _ _ _ _ Hq) as Hq0. pose proof (label_pos_le _ _ _ _ Hq) as Hq1.
    assert (HT: addr bf q = iaddr a0 (fn_code f) (Z.to_nat (q - 0))) by (rewrite (addr_bf q ltac:(lia)); f_equal; f_equal; lia).
    assert (HT0 := Hrange (Z.to_nat (q - 0))).
    assert (Hal: iaddr a0 (fn_code f) (Z.to_nat (q - 0)) mod 4 = 0) by (apply iaddr_mod4; exact Ha0).
    destruct (sim_beq addr bf Hp ge f m rs s ra rb lbl q o n1 n2 _ S0 HPC H1 H2 Hq ltac:(lia) HT HT0 (fun _ => Hal)
      (H4g eq_refl bf o HPC)) as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', s'. split; [exact Hex | split; [intros Q; rewrite steps_one; apply Hst | split; [exact Hs | exact Hr]]].
  - (* Pbnew *)
    lazymatch goal with |- context [Pbnew ?x ?y ?z] => remember x as ra; remember y as rb; remember z as lbl end.
    destruct Hops as [[n1 H1] [n2 H2]].
    cbn in Hl. destruct (assoc ls lbl) as [t|] eqn:Et; [|discriminate]. cbn [bind] in Hl. inversion Hl. subst l.
    destruct (assoc_label_pos _ _ _ 0 _ _ Hlay Et) as [q Hq].
    pose proof (layout_label _ _ _ 0 _ _ Hlay Hq) as Ht. rewrite Et in Ht. inversion Ht. subst t. clear Ht.
    pose proof (label_pos_gt _ _ _ _ Hq) as Hq0. pose proof (label_pos_le _ _ _ _ Hq) as Hq1.
    assert (HT: addr bf q = iaddr a0 (fn_code f) (Z.to_nat (q - 0))) by (rewrite (addr_bf q ltac:(lia)); f_equal; f_equal; lia).
    assert (HT0 := Hrange (Z.to_nat (q - 0))).
    assert (Hal: iaddr a0 (fn_code f) (Z.to_nat (q - 0)) mod 4 = 0) by (apply iaddr_mod4; exact Ha0).
    destruct (sim_bne addr bf Hp ge f m rs s ra rb lbl q o n1 n2 _ S0 HPC H1 H2 Hq ltac:(lia) HT HT0 (fun _ => Hal)
      (H4g eq_refl bf o HPC)) as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', s'. split; [exact Hex | split; [intros Q; rewrite steps_one; apply Hst | split; [exact Hs | exact Hr]]].
  - (* Pbltw *)
    lazymatch goal with |- context [Pbltw ?x ?y ?z] => remember x as ra; remember y as rb; remember z as lbl end.
    destruct Hops as [[n1 H1] [n2 H2]].
    cbn in Hl. destruct (assoc ls lbl) as [t|] eqn:Et; [|discriminate]. cbn [bind] in Hl. inversion Hl. subst l.
    destruct (assoc_label_pos _ _ _ 0 _ _ Hlay Et) as [q Hq].
    pose proof (layout_label _ _ _ 0 _ _ Hlay Hq) as Ht. rewrite Et in Ht. inversion Ht. subst t. clear Ht.
    pose proof (label_pos_gt _ _ _ _ Hq) as Hq0. pose proof (label_pos_le _ _ _ _ Hq) as Hq1.
    assert (HT: addr bf q = iaddr a0 (fn_code f) (Z.to_nat (q - 0))) by (rewrite (addr_bf q ltac:(lia)); f_equal; f_equal; lia).
    assert (HT0 := Hrange (Z.to_nat (q - 0))).
    assert (Hal: iaddr a0 (fn_code f) (Z.to_nat (q - 0)) mod 4 = 0) by (apply iaddr_mod4; exact Ha0).
    destruct (sim_blt addr bf Hp ge f m rs s ra rb lbl q o n1 n2 _ S0 HPC H1 H2 Hq ltac:(lia) HT HT0 (fun _ => Hal)
      (H4g eq_refl bf o HPC)) as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', s'. split; [exact Hex | split; [intros Q; rewrite steps_one; apply Hst | split; [exact Hs | exact Hr]]].
  - (* Pbltuw *)
    lazymatch goal with |- context [Pbltuw ?x ?y ?z] => remember x as ra; remember y as rb; remember z as lbl end.
    destruct Hops as [[n1 H1] [n2 H2]].
    cbn in Hl. destruct (assoc ls lbl) as [t|] eqn:Et; [|discriminate]. cbn [bind] in Hl. inversion Hl. subst l.
    destruct (assoc_label_pos _ _ _ 0 _ _ Hlay Et) as [q Hq].
    pose proof (layout_label _ _ _ 0 _ _ Hlay Hq) as Ht. rewrite Et in Ht. inversion Ht. subst t. clear Ht.
    pose proof (label_pos_gt _ _ _ _ Hq) as Hq0. pose proof (label_pos_le _ _ _ _ Hq) as Hq1.
    assert (HT: addr bf q = iaddr a0 (fn_code f) (Z.to_nat (q - 0))) by (rewrite (addr_bf q ltac:(lia)); f_equal; f_equal; lia).
    assert (HT0 := Hrange (Z.to_nat (q - 0))).
    assert (Hal: iaddr a0 (fn_code f) (Z.to_nat (q - 0)) mod 4 = 0) by (apply iaddr_mod4; exact Ha0).
    destruct (sim_bltu addr bf Hp ge f m rs s ra rb lbl q o n1 n2 _ S0 HPC H1 H2 Hq ltac:(lia) HT HT0 (fun _ => Hal)
      (H4g eq_refl bf o HPC)) as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', s'. split; [exact Hex | split; [intros Q; rewrite steps_one; apply Hst | split; [exact Hs | exact Hr]]].
  - (* Pbgew *)
    lazymatch goal with |- context [Pbgew ?x ?y ?z] => remember x as ra; remember y as rb; remember z as lbl end.
    destruct Hops as [[n1 H1] [n2 H2]].
    cbn in Hl. destruct (assoc ls lbl) as [t|] eqn:Et; [|discriminate]. cbn [bind] in Hl. inversion Hl. subst l.
    destruct (assoc_label_pos _ _ _ 0 _ _ Hlay Et) as [q Hq].
    pose proof (layout_label _ _ _ 0 _ _ Hlay Hq) as Ht. rewrite Et in Ht. inversion Ht. subst t. clear Ht.
    pose proof (label_pos_gt _ _ _ _ Hq) as Hq0. pose proof (label_pos_le _ _ _ _ Hq) as Hq1.
    assert (HT: addr bf q = iaddr a0 (fn_code f) (Z.to_nat (q - 0))) by (rewrite (addr_bf q ltac:(lia)); f_equal; f_equal; lia).
    assert (HT0 := Hrange (Z.to_nat (q - 0))).
    assert (Hal: iaddr a0 (fn_code f) (Z.to_nat (q - 0)) mod 4 = 0) by (apply iaddr_mod4; exact Ha0).
    destruct (sim_bge addr bf Hp ge f m rs s ra rb lbl q o n1 n2 _ S0 HPC H1 H2 Hq ltac:(lia) HT HT0 (fun _ => Hal)
      (H4g eq_refl bf o HPC)) as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', s'. split; [exact Hex | split; [intros Q; rewrite steps_one; apply Hst | split; [exact Hs | exact Hr]]].
  - (* Pbgeuw *)
    lazymatch goal with |- context [Pbgeuw ?x ?y ?z] => remember x as ra; remember y as rb; remember z as lbl end.
    destruct Hops as [[n1 H1] [n2 H2]].
    cbn in Hl. destruct (assoc ls lbl) as [t|] eqn:Et; [|discriminate]. cbn [bind] in Hl. inversion Hl. subst l.
    destruct (assoc_label_pos _ _ _ 0 _ _ Hlay Et) as [q Hq].
    pose proof (layout_label _ _ _ 0 _ _ Hlay Hq) as Ht. rewrite Et in Ht. inversion Ht. subst t. clear Ht.
    pose proof (label_pos_gt _ _ _ _ Hq) as Hq0. pose proof (label_pos_le _ _ _ _ Hq) as Hq1.
    assert (HT: addr bf q = iaddr a0 (fn_code f) (Z.to_nat (q - 0))) by (rewrite (addr_bf q ltac:(lia)); f_equal; f_equal; lia).
    assert (HT0 := Hrange (Z.to_nat (q - 0))).
    assert (Hal: iaddr a0 (fn_code f) (Z.to_nat (q - 0)) mod 4 = 0) by (apply iaddr_mod4; exact Ha0).
    destruct (sim_bgeu addr bf Hp ge f m rs s ra rb lbl q o n1 n2 _ S0 HPC H1 H2 Hq ltac:(lia) HT HT0 (fun _ => Hal)
      (H4g eq_refl bf o HPC)) as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', s'. split; [exact Hex | split; [intros Q; rewrite steps_one; apply Hst | split; [exact Hs | exact Hr]]].
  - (* Plabel *)
    inversion Hl. subst l. exists (nextinstr rs), s. split; [|split; [|split]].
    + simpl. reflexivity.
    + intros Q. reflexivity.
    + apply lift_nop; [exact S0 | apply H0g; reflexivity | exact Hp].
    + intros w. reflexivity.
  - (* Ploadsymbol *)
    lazymatch goal with |- context [Ploadsymbol ?x ?y ?z] => remember x as rd_; remember y as sy_; remember z as of_ end.
    destruct Hops as (bs & a & Hsym & Hsa & Hdata & Hint & Hlt).
    destruct (expand_lla env (addr bf (Ptrofs.unsigned o)) rd_ sy_ of_ a Hsa) as [E Hsum]. change (syms env sy_) with (assoc symtab sy_) in Hl. rewrite Hsa in Hl. cbn [bind] in Hl. inversion Hl. subst l. clear E.
    destruct (nextaddr o (Ploadsymbol rd_ sy_ of_) Hi) as [Hn1' Hn2'].
    assert (H8: addr bf (Ptrofs.unsigned o + 1) = addr bf (Ptrofs.unsigned o) + 8 /\ Ptrofs.unsigned o + 1 < M32).
    { split; [|exact Hn2']. rewrite Hn1'. unfold sz. simpl. lia. }
    set (d := a + T8Validate.s32 (Ptrofs.intval of_) - addr bf (Ptrofs.unsigned o)) in *.
    set (hi := (d + 2048) / 4096 * 4096) in *.
    assert (Htarget: addr bf (Ptrofs.unsigned o) + hi + (d - hi) = addr bs (Ptrofs.unsigned of_)).
    { pose proof (Ptrofs.unsigned_range of_) as Hr0. rewrite (Hdata (Ptrofs.unsigned of_)). subst d. rewrite Hint, s32_small by lia. lia. }
    destruct (sim_lla addr Hp ge f m rs s rd_ sy_ of_ o bf bs hi (d - hi) S0 HPC Hsym Htarget H8)
      as (Hex & Hst & Hs).
    eexists _, _. split; [exact Hex | split; [intros Q; cbn [steps]; exact (Hst Q) | split; [exact Hs | intros w; unfold lla_s; rewrite rdb_adv; rewrite rdb_setr by (pose proof (rnum_small rd_); unfold MB; lia); rewrite rdb_adv; rewrite rdb_setr by (pose proof (rnum_small rd_); unfold MB; lia); reflexivity]]].  - (* Pcfi_rel_offset *)
    inversion Hl. subst l. exists (nextinstr rs), s. split; [|split; [|split]].
    + simpl. reflexivity.
    + intros Q. reflexivity.
    + apply lift_nop; [exact S0 | apply H0g; reflexivity | exact Hp].
    + intros w. reflexivity.
Qed.

End Link.