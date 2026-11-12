(** * T8 : simulation des formes entières RV32IM restantes (hors programmes d'origine) contre riscv-coq.

    Pour chaque instruction d'opérandes entiers [Vint], le pas de CompCert ([Asm.exec_instr]) et l'exécution de son expansion
    ([T8Validate.expand]) par riscv-coq donnent des états en relation ([srel]) ; la mémoire n'est pas touchée.  Quand CompCert
    rend [Vundef] (décalage hors de [0, 32), division par zéro), le registre destination n'est relié à rien : la relation
    [srel] ne contraint que les valeurs [Vint] et [Vptr]. *)

From Coq Require Import ZArith List Lia.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8Step.
Require Import compcert.lib.Coqlib compcert.lib.Integers compcert.common.AST compcert.common.Values
  compcert.common.Memdata compcert.common.Globalenvs compcert.common.Memory compcert.riscV.Asm.
Import ListNotations.
Local Open Scope Z_scope.

(** * Outils *)

Lemma w_eq (x: W) (z: Z) : Zmod.unsigned x mod M32 = z mod M32 -> x = ZToReg z.
Proof.
  intros H. rewrite <- (Zmod.of_Z_unsigned x). apply zreg_inj. exact H.
Qed.

Lemma unsigned_zreg_int (n: int) : Zmod.unsigned (ZToReg (Int.unsigned n) : W) = Int.unsigned n.
Proof.
  rewrite unsigned_zreg. pose proof (Int.unsigned_range n). change Int.modulus with 4294967296 in H.
  apply Z.mod_small. exact H.
Qed.

Lemma uint_mod (n: int) : Int.unsigned n mod M32 = Int.unsigned n.
Proof. pose proof (Int.unsigned_range n). change Int.modulus with M32 in H. unfold M32 in *. apply Z.mod_small. exact H. Qed.

Lemma uint_repr_mod (z: Z) : Int.unsigned (Int.repr z) = z mod M32.
Proof. rewrite Int.unsigned_repr_eq. reflexivity. Qed.

(** Une valeur de CompCert qui n'est ni un entier ni un pointeur ne contraint pas la relation. *)
Lemma lift_val addr (Hp: Archi.ptr64 = false) rs s rd (v: val) (w: W)
  (S: srel addr rs s)
  (Hi: forall n, v = Vint n -> w = ZToReg (Int.unsigned n))
  (Hq: forall b o, v <> Vptr b o)
  (H4: forall b o, rs PC = Vptr b o -> addr b (Ptrofs.unsigned o + 1) = addr b (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  srel addr (nextinstr (rs#(IR rd) <- v)) (adv (setr s (rnum rd) w)).
Proof.
  destruct S as (R & RP & Pr).
  apply (next_srel addr Hp rs (rs#(IR rd) <- v) s (setr s (rnum rd) w)).
  - rewrite Pregmap.gso by discriminate. reflexivity.
  - apply pc_setr.
  - intros r n H. destruct (ireg_eq r rd).
    + subst. rewrite Pregmap.gss in H. rewrite (Hi n H). apply setr_get_same.
    + rewrite Pregmap.gso in H by congruence. rewrite setr_get_other by congruence. apply R. exact H.
  - intros r b o H. destruct (ireg_eq r rd).
    + subst. rewrite Pregmap.gss in H. exfalso. exact (Hq b o H).
    + rewrite Pregmap.gso in H by congruence. rewrite setr_get_other by congruence. apply RP. exact H.
  - exact Pr.
  - exact H4.
Qed.

(** Conclusion commune des instructions qui écrivent un registre sans toucher à la mémoire. *)
Lemma sim_alu addr (Hp: Archi.ptr64 = false) ge f m rs s ins rd (mk: InstructionI) (v: val) (w: W)
  (S: srel addr rs s)
  (Hex: exec_instr ge f ins rs m = Next (nextinstr (rs#(IR rd) <- v)) m)
  (Hst: forall Q, T8Sim.step mk s Q = Q (adv (setr s (rnum rd) w)))
  (Hi: forall n, v = Vint n -> w = ZToReg (Int.unsigned n))
  (Hq: forall b o, v <> Vptr b o)
  (H4: forall b o, rs PC = Vptr b o -> addr b (Ptrofs.unsigned o + 1) = addr b (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f ins rs m = Next rs' m /\ (forall Q, steps [IInstruction mk] s Q = Q s') /\ srel addr rs' s' /\
    (forall w', rdb s' w' = rdb s w').
Proof.
  exists (nextinstr (rs#(IR rd) <- v)), (adv (setr s (rnum rd) w)).
  split; [exact Hex|]. split; [intros Q; rewrite steps_one; apply Hst|]. split.
  - exact (lift_val addr Hp rs s rd v w S Hi Hq H4).
  - intros w'. rewrite rdb_adv, rdb_setr; [reflexivity | pose proof (rnum_small rd); unfold MB; lia].
Qed.

(** Tactique des pas riscv-coq : un pas d'instruction à trois registres ou à immédiat. *)
Ltac step_tac := unfold T8Sim.step, run; simpl; unfold adv, setr; match goal with |- context [?x =? 0] => destruct (x =? 0) end; reflexivity.

(** * Valeurs : le mot de riscv-coq est le mot de CompCert *)

Lemma val_sub (n1 n2: int) : Utility.sub (ZToReg (Int.unsigned n1) : W) (ZToReg (Int.unsigned n2)) = ZToReg (Int.unsigned (Int.sub n1 n2)).
Proof.
  apply w_eq. unfold Utility.sub. simpl. rewrite Zmod.unsigned_sub, !Zmod.unsigned_of_Z.
  unfold Int.sub. rewrite uint_repr_mod. change (2^32) with M32. rewrite !uint_mod.
  rewrite !Z.mod_mod by (unfold M32; lia). reflexivity.
Qed.

Lemma val_and (n1 n2: int) : Utility.and (ZToReg (Int.unsigned n1) : W) (ZToReg (Int.unsigned n2)) = ZToReg (Int.unsigned (Int.and n1 n2)).
Proof.
  apply w_eq. unfold Utility.and. simpl. change (Z.pow_pos 2 32) with (2^32). rewrite bits.unsigned_and, !Zmod.unsigned_of_Z.
  unfold Int.and. rewrite uint_repr_mod. change (2^32) with M32. rewrite !uint_mod.
  rewrite Z.mod_mod by (unfold M32; lia). reflexivity.
Qed.

Lemma val_or (n1 n2: int) : Utility.or (ZToReg (Int.unsigned n1) : W) (ZToReg (Int.unsigned n2)) = ZToReg (Int.unsigned (Int.or n1 n2)).
Proof.
  apply w_eq. unfold Utility.or. simpl. change (Z.pow_pos 2 32) with (2^32). rewrite bits.unsigned_or, !Zmod.unsigned_of_Z.
  unfold Int.or. rewrite uint_repr_mod. change (2^32) with M32. rewrite !uint_mod.
  rewrite Z.mod_mod by (unfold M32; lia). reflexivity.
Qed.

Lemma val_xor (n1 n2: int) : Utility.xor (ZToReg (Int.unsigned n1) : W) (ZToReg (Int.unsigned n2)) = ZToReg (Int.unsigned (Int.xor n1 n2)).
Proof.
  apply w_eq. unfold Utility.xor. simpl. change (Z.pow_pos 2 32) with (2^32). rewrite bits.unsigned_xor, !Zmod.unsigned_of_Z.
  unfold Int.xor. rewrite uint_repr_mod. change (2^32) with M32. rewrite !uint_mod.
  rewrite Z.mod_mod by (unfold M32; lia). reflexivity.
Qed.

Lemma zreg_signed (i: int) : (ZToReg (Int.signed i) : W) = ZToReg (Int.unsigned i).
Proof.
  apply zreg_inj. pose proof (Int.eqm_signed_unsigned i) as E. unfold Int.eqm, Zbits.eqmod in E. destruct E as [k Hk].
  change Int.modulus with M32 in Hk. rewrite Hk. replace (k * M32 + Int.unsigned i) with (Int.unsigned i + k * M32) by lia.
  rewrite Z.mod_add by (unfold M32; lia). reflexivity.
Qed.

Lemma sim_subw addr (Hp: Archi.ptr64 = false) ge f m rs s rd r1 r2 n1 n2
  (S: srel addr rs s) (H1: rs##r1 = Vint n1) (H2: rs##r2 = Vint n2)
  (H4: forall b o, rs PC = Vptr b o -> addr b (Ptrofs.unsigned o + 1) = addr b (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Psubw rd r1 r2) rs m = Next rs' m /\
    (forall Q, steps [IInstruction (Sub (rnum rd) (r0num r1) (r0num r2))] s Q = Q s') /\ srel addr rs' s' /\ (forall w', rdb s' w' = rdb s w').
Proof.
  pose proof S as S0. destruct S0 as (R & _ & _).
  refine (sim_alu addr Hp ge f m rs s _ rd _ (Vint (Int.sub n1 n2)) (Utility.sub (getr s (r0num r1)) (getr s (r0num r2))) S _ _ _ _ H4).
  - cbn [exec_instr]. rewrite H1, H2. reflexivity.
  - intros Q. step_tac.
  - intros n E. injection E as <-. rewrite (rel_get0 rs s R r1 n1 H1), (rel_get0 rs s R r2 n2 H2). apply val_sub.
  - intros b o. discriminate.
Qed.

Lemma sim_andw addr (Hp: Archi.ptr64 = false) ge f m rs s rd r1 r2 n1 n2
  (S: srel addr rs s) (H1: rs##r1 = Vint n1) (H2: rs##r2 = Vint n2)
  (H4: forall b o, rs PC = Vptr b o -> addr b (Ptrofs.unsigned o + 1) = addr b (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Pandw rd r1 r2) rs m = Next rs' m /\
    (forall Q, steps [IInstruction (And (rnum rd) (r0num r1) (r0num r2))] s Q = Q s') /\ srel addr rs' s' /\ (forall w', rdb s' w' = rdb s w').
Proof.
  pose proof S as S0. destruct S0 as (R & _ & _).
  refine (sim_alu addr Hp ge f m rs s _ rd _ (Vint (Int.and n1 n2)) (Utility.and (getr s (r0num r1)) (getr s (r0num r2))) S _ _ _ _ H4).
  - cbn [exec_instr]. rewrite H1, H2. reflexivity.
  - intros Q. step_tac.
  - intros n E. injection E as <-. rewrite (rel_get0 rs s R r1 n1 H1), (rel_get0 rs s R r2 n2 H2). apply val_and.
  - intros b o. discriminate.
Qed.

Lemma sim_orw addr (Hp: Archi.ptr64 = false) ge f m rs s rd r1 r2 n1 n2
  (S: srel addr rs s) (H1: rs##r1 = Vint n1) (H2: rs##r2 = Vint n2)
  (H4: forall b o, rs PC = Vptr b o -> addr b (Ptrofs.unsigned o + 1) = addr b (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Porw rd r1 r2) rs m = Next rs' m /\
    (forall Q, steps [IInstruction (Or (rnum rd) (r0num r1) (r0num r2))] s Q = Q s') /\ srel addr rs' s' /\ (forall w', rdb s' w' = rdb s w').
Proof.
  pose proof S as S0. destruct S0 as (R & _ & _).
  refine (sim_alu addr Hp ge f m rs s _ rd _ (Vint (Int.or n1 n2)) (Utility.or (getr s (r0num r1)) (getr s (r0num r2))) S _ _ _ _ H4).
  - cbn [exec_instr]. rewrite H1, H2. reflexivity.
  - intros Q. step_tac.
  - intros n E. injection E as <-. rewrite (rel_get0 rs s R r1 n1 H1), (rel_get0 rs s R r2 n2 H2). apply val_or.
  - intros b o. discriminate.
Qed.

Lemma sim_xorw addr (Hp: Archi.ptr64 = false) ge f m rs s rd r1 r2 n1 n2
  (S: srel addr rs s) (H1: rs##r1 = Vint n1) (H2: rs##r2 = Vint n2)
  (H4: forall b o, rs PC = Vptr b o -> addr b (Ptrofs.unsigned o + 1) = addr b (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Pxorw rd r1 r2) rs m = Next rs' m /\
    (forall Q, steps [IInstruction (Xor (rnum rd) (r0num r1) (r0num r2))] s Q = Q s') /\ srel addr rs' s' /\ (forall w', rdb s' w' = rdb s w').
Proof.
  pose proof S as S0. destruct S0 as (R & _ & _).
  refine (sim_alu addr Hp ge f m rs s _ rd _ (Vint (Int.xor n1 n2)) (Utility.xor (getr s (r0num r1)) (getr s (r0num r2))) S _ _ _ _ H4).
  - cbn [exec_instr]. rewrite H1, H2. reflexivity.
  - intros Q. step_tac.
  - intros n E. injection E as <-. rewrite (rel_get0 rs s R r1 n1 H1), (rel_get0 rs s R r2 n2 H2). apply val_xor.
  - intros b o. discriminate.
Qed.

Lemma sim_andiw addr (Hp: Archi.ptr64 = false) ge f m rs s rd r1 imm n1
  (S: srel addr rs s) (H1: rs##r1 = Vint n1)
  (H4: forall b o, rs PC = Vptr b o -> addr b (Ptrofs.unsigned o + 1) = addr b (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Pandiw rd r1 imm) rs m = Next rs' m /\
    (forall Q, steps [IInstruction (Andi (rnum rd) (r0num r1) (Int.signed imm))] s Q = Q s') /\ srel addr rs' s' /\ (forall w', rdb s' w' = rdb s w').
Proof.
  pose proof S as S0. destruct S0 as (R & _ & _).
  refine (sim_alu addr Hp ge f m rs s _ rd _ (Vint (Int.and n1 imm)) (Utility.and (getr s (r0num r1)) (ZToReg (Int.signed imm))) S _ _ _ _ H4).
  - cbn [exec_instr]. rewrite H1. reflexivity.
  - intros Q. step_tac.
  - intros n E. injection E as <-. rewrite (rel_get0 rs s R r1 n1 H1), zreg_signed. apply val_and.
  - intros b o. discriminate.
Qed.

Lemma sim_oriw addr (Hp: Archi.ptr64 = false) ge f m rs s rd r1 imm n1
  (S: srel addr rs s) (H1: rs##r1 = Vint n1)
  (H4: forall b o, rs PC = Vptr b o -> addr b (Ptrofs.unsigned o + 1) = addr b (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Poriw rd r1 imm) rs m = Next rs' m /\
    (forall Q, steps [IInstruction (Ori (rnum rd) (r0num r1) (Int.signed imm))] s Q = Q s') /\ srel addr rs' s' /\ (forall w', rdb s' w' = rdb s w').
Proof.
  pose proof S as S0. destruct S0 as (R & _ & _).
  refine (sim_alu addr Hp ge f m rs s _ rd _ (Vint (Int.or n1 imm)) (Utility.or (getr s (r0num r1)) (ZToReg (Int.signed imm))) S _ _ _ _ H4).
  - cbn [exec_instr]. rewrite H1. reflexivity.
  - intros Q. step_tac.
  - intros n E. injection E as <-. rewrite (rel_get0 rs s R r1 n1 H1), zreg_signed. apply val_or.
  - intros b o. discriminate.
Qed.

Lemma sim_xoriw addr (Hp: Archi.ptr64 = false) ge f m rs s rd r1 imm n1
  (S: srel addr rs s) (H1: rs##r1 = Vint n1)
  (H4: forall b o, rs PC = Vptr b o -> addr b (Ptrofs.unsigned o + 1) = addr b (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Pxoriw rd r1 imm) rs m = Next rs' m /\
    (forall Q, steps [IInstruction (Xori (rnum rd) (r0num r1) (Int.signed imm))] s Q = Q s') /\ srel addr rs' s' /\ (forall w', rdb s' w' = rdb s w').
Proof.
  pose proof S as S0. destruct S0 as (R & _ & _).
  refine (sim_alu addr Hp ge f m rs s _ rd _ (Vint (Int.xor n1 imm)) (Utility.xor (getr s (r0num r1)) (ZToReg (Int.signed imm))) S _ _ _ _ H4).
  - cbn [exec_instr]. rewrite H1. reflexivity.
  - intros Q. step_tac.
  - intros n E. injection E as <-. rewrite (rel_get0 rs s R r1 n1 H1), zreg_signed. apply val_xor.
  - intros b o. discriminate.
Qed.

(** * Lot 2 : comparaisons et décalages *)

Lemma signed_zreg_int (n: int) : Zmod.signed (ZToReg (Int.unsigned n) : W) = Int.signed n.
Proof.
  unfold Zmod.signed. change (Z.pow_pos 2 32) with 4294967296. rewrite unsigned_zreg_int.
  unfold Int.signed. pose proof (Int.unsigned_range n). change Int.modulus with 4294967296 in *.
  change Int.half_modulus with 2147483648. change (2^32) with 4294967296.
  rewrite Z.double_spec. rewrite (Z.abs_eq (Int.unsigned n)) by lia. change (Z.abs 4294967296) with 4294967296.
  destruct (zlt (Int.unsigned n) 2147483648) as [L|L].
  - rewrite (proj2 (Z.ltb_lt (2 * Int.unsigned n) 4294967296)) by lia. reflexivity.
  - rewrite (proj2 (Z.ltb_nlt (2 * Int.unsigned n) 4294967296)) by lia. reflexivity.
Qed.

Lemma signed_of_int (n: int) : Zmod.signed (Zmod.of_Z (2^32) (Int.unsigned n)) = Int.signed n.
Proof. exact (signed_zreg_int n). Qed.

Lemma val_slt (n1 n2: int) : (if Utility.signed_less_than (ZToReg (Int.unsigned n1) : W) (ZToReg (Int.unsigned n2)) then ZToReg 1 else ZToReg 0 : W)
  = ZToReg (Int.unsigned (if Int.lt n1 n2 then Int.one else Int.zero)).
Proof.
  unfold Utility.signed_less_than. simpl. change (Z.pow_pos 2 32) with (2^32). rewrite !signed_of_int. unfold Int.lt.
  destruct (zlt (Int.signed n1) (Int.signed n2)) as [L|L].
  - rewrite (proj2 (Z.ltb_lt _ _) L), Int.unsigned_one. reflexivity.
  - rewrite (proj2 (Z.ltb_nlt _ _) L), Int.unsigned_zero. reflexivity.
Qed.

Lemma val_sltu (n1 n2: int) : (if Utility.ltu (ZToReg (Int.unsigned n1) : W) (ZToReg (Int.unsigned n2)) then ZToReg 1 else ZToReg 0 : W)
  = ZToReg (Int.unsigned (if Int.ltu n1 n2 then Int.one else Int.zero)).
Proof.
  unfold Utility.ltu. simpl. change (Z.pow_pos 2 32) with (2^32). rewrite !Zmod.unsigned_of_Z. change (2^32) with M32 in *. rewrite !uint_mod. unfold Int.ltu.
  destruct (zlt (Int.unsigned n1) (Int.unsigned n2)) as [L|L].
  - rewrite (proj2 (Z.ltb_lt _ _) L), Int.unsigned_one. reflexivity.
  - rewrite (proj2 (Z.ltb_nlt _ _) L), Int.unsigned_zero. reflexivity.
Qed.

Lemma val_srl_i (n imm: int) (Hlt: Int.ltu imm Int.iwordsize = true) :
  Utility.srl (ZToReg (Int.unsigned n) : W) (Int.unsigned imm) = ZToReg (Int.unsigned (Int.shru n imm)).
Proof.
  apply w_eq. unfold Utility.srl. simpl. change (Z.pow_pos 2 32) with (2^32). unfold Zmod.sru. rewrite Zmod.unsigned_of_Z, Zmod.unsigned_of_Z.
  unfold Int.shru. rewrite uint_repr_mod. change (2^32) with M32. rewrite uint_mod.
  rewrite !Z.mod_mod by (unfold M32; lia). reflexivity.
Qed.

Lemma val_sra_i (n imm: int) (Hlt: Int.ltu imm Int.iwordsize = true) :
  Utility.sra (ZToReg (Int.unsigned n) : W) (Int.unsigned imm) = ZToReg (Int.unsigned (Int.shr n imm)).
Proof.
  apply w_eq. unfold Utility.sra. simpl. change (Z.pow_pos 2 32) with (2^32). unfold Zmod.srs. rewrite Zmod.unsigned_of_Z.
  unfold Int.shr. rewrite uint_repr_mod. change (Z.pow_pos 2 32) with (2^32). rewrite signed_of_int. change (2^32) with M32.
  rewrite !Z.mod_mod by (unfold M32; lia). reflexivity.
Qed.

Lemma shamt_of (n2: int) (Hlt: Int.ltu n2 Int.iwordsize = true) : Utility.regToShamt (ZToReg (Int.unsigned n2) : W) = Int.unsigned n2.
Proof.
  unfold Utility.regToShamt. simpl. change (Z.pow_pos 2 32) with (2^32). rewrite Zmod.unsigned_of_Z. change (2^32) with M32. rewrite uint_mod.
  unfold Int.ltu in Hlt. destruct (zlt (Int.unsigned n2) (Int.unsigned Int.iwordsize)) as [L|L]; [|discriminate].
  change (Int.unsigned Int.iwordsize) with 32 in L. change (Z.log2 32) with 5. change (2^5) with 32.
  apply Z.mod_small. pose proof (Int.unsigned_range n2). lia.
Qed.

Lemma sim_slt addr (Hp: Archi.ptr64 = false) ge f m rs s rd r1 r2 n1 n2
  (S: srel addr rs s) (H1: rs##r1 = Vint n1) (H2: rs##r2 = Vint n2)
  (H4: forall b o, rs PC = Vptr b o -> addr b (Ptrofs.unsigned o + 1) = addr b (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Psltw rd r1 r2) rs m = Next rs' m /\
    (forall Q, steps [IInstruction (Slt (rnum rd) (r0num r1) (r0num r2))] s Q = Q s') /\ srel addr rs' s' /\ (forall w', rdb s' w' = rdb s w').
Proof.
  pose proof S as S0. destruct S0 as (R & _ & _).
  refine (sim_alu addr Hp ge f m rs s _ rd _ (Val.of_bool (Int.lt n1 n2)) (if Utility.signed_less_than (getr s (r0num r1)) (getr s (r0num r2)) then ZToReg 1 else ZToReg 0) S _ _ _ _ H4).
  - cbn [exec_instr]. rewrite H1, H2. reflexivity.
  - intros Q. step_tac.
  - intros n E. rewrite (rel_get0 rs s R r1 n1 H1), (rel_get0 rs s R r2 n2 H2). pose proof (val_slt n1 n2) as V.
    revert E; destruct (Int.lt n1 n2) eqn:Ex; unfold Val.of_bool, Vtrue, Vfalse; intro E; injection E as <-; try (rewrite Ex in V); exact V.
  - intros b o. unfold Val.of_bool. destruct (Int.lt n1 n2); discriminate.
Qed.

Lemma sim_sltu addr (Hp: Archi.ptr64 = false) ge f m rs s rd r1 r2 n1 n2
  (S: srel addr rs s) (H1: rs##r1 = Vint n1) (H2: rs##r2 = Vint n2)
  (H4: forall b o, rs PC = Vptr b o -> addr b (Ptrofs.unsigned o + 1) = addr b (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Psltuw rd r1 r2) rs m = Next rs' m /\
    (forall Q, steps [IInstruction (Sltu (rnum rd) (r0num r1) (r0num r2))] s Q = Q s') /\ srel addr rs' s' /\ (forall w', rdb s' w' = rdb s w').
Proof.
  pose proof S as S0. destruct S0 as (R & _ & _).
  refine (sim_alu addr Hp ge f m rs s _ rd _ (Val.of_bool (Int.ltu n1 n2)) (if Utility.ltu (getr s (r0num r1)) (getr s (r0num r2)) then ZToReg 1 else ZToReg 0) S _ _ _ _ H4).
  - cbn [exec_instr]. rewrite H1, H2. reflexivity.
  - intros Q. step_tac.
  - intros n E. rewrite (rel_get0 rs s R r1 n1 H1), (rel_get0 rs s R r2 n2 H2). pose proof (val_sltu n1 n2) as V.
    revert E; destruct (Int.ltu n1 n2) eqn:Ex; unfold Val.of_bool, Vtrue, Vfalse; intro E; injection E as <-; try (rewrite Ex in V); exact V.
  - intros b o. unfold Val.of_bool. destruct (Int.ltu n1 n2); discriminate.
Qed.

Lemma sim_sltiw addr (Hp: Archi.ptr64 = false) ge f m rs s rd r1 imm n1
  (S: srel addr rs s) (H1: rs##r1 = Vint n1)
  (H4: forall b o, rs PC = Vptr b o -> addr b (Ptrofs.unsigned o + 1) = addr b (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Psltiw rd r1 imm) rs m = Next rs' m /\
    (forall Q, steps [IInstruction (Slti (rnum rd) (r0num r1) (Int.signed imm))] s Q = Q s') /\ srel addr rs' s' /\ (forall w', rdb s' w' = rdb s w').
Proof.
  pose proof S as S0. destruct S0 as (R & _ & _).
  refine (sim_alu addr Hp ge f m rs s _ rd _ (Val.of_bool (Int.lt n1 imm)) (if Utility.signed_less_than (getr s (r0num r1)) (ZToReg (Int.signed imm)) then ZToReg 1 else ZToReg 0) S _ _ _ _ H4).
  - cbn [exec_instr]. rewrite H1. reflexivity.
  - intros Q. step_tac.
  - intros n E. rewrite (rel_get0 rs s R r1 n1 H1), zreg_signed. pose proof (val_slt n1 imm) as V.
    revert E; destruct (Int.lt n1 imm) eqn:Ex; unfold Val.of_bool, Vtrue, Vfalse; intro E; injection E as <-; try (rewrite Ex in V); exact V.
  - intros b o. unfold Val.of_bool. destruct (Int.lt n1 imm); discriminate.
Qed.

Lemma sim_sltiuw addr (Hp: Archi.ptr64 = false) ge f m rs s rd r1 imm n1
  (S: srel addr rs s) (H1: rs##r1 = Vint n1)
  (H4: forall b o, rs PC = Vptr b o -> addr b (Ptrofs.unsigned o + 1) = addr b (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Psltiuw rd r1 imm) rs m = Next rs' m /\
    (forall Q, steps [IInstruction (Sltiu (rnum rd) (r0num r1) (Int.signed imm))] s Q = Q s') /\ srel addr rs' s' /\ (forall w', rdb s' w' = rdb s w').
Proof.
  pose proof S as S0. destruct S0 as (R & _ & _).
  refine (sim_alu addr Hp ge f m rs s _ rd _ (Val.of_bool (Int.ltu n1 imm)) (if Utility.ltu (getr s (r0num r1)) (ZToReg (Int.signed imm)) then ZToReg 1 else ZToReg 0) S _ _ _ _ H4).
  - cbn [exec_instr]. rewrite H1. reflexivity.
  - intros Q. step_tac.
  - intros n E. rewrite (rel_get0 rs s R r1 n1 H1), zreg_signed. pose proof (val_sltu n1 imm) as V.
    revert E; destruct (Int.ltu n1 imm) eqn:Ex; unfold Val.of_bool, Vtrue, Vfalse; intro E; injection E as <-; try (rewrite Ex in V); exact V.
  - intros b o. unfold Val.of_bool. destruct (Int.ltu n1 imm); discriminate.
Qed.

Lemma sim_sllw addr (Hp: Archi.ptr64 = false) ge f m rs s rd r1 r2 n1 n2
  (S: srel addr rs s) (H1: rs##r1 = Vint n1) (H2: rs##r2 = Vint n2)
  (H4: forall b o, rs PC = Vptr b o -> addr b (Ptrofs.unsigned o + 1) = addr b (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Psllw rd r1 r2) rs m = Next rs' m /\
    (forall Q, steps [IInstruction (Sll (rnum rd) (r0num r1) (r0num r2))] s Q = Q s') /\ srel addr rs' s' /\ (forall w', rdb s' w' = rdb s w').
Proof.
  pose proof S as S0. destruct S0 as (R & _ & _).
  refine (sim_alu addr Hp ge f m rs s _ rd _ (Val.shl (Vint n1) (Vint n2)) (Utility.sll (getr s (r0num r1)) (Utility.regToShamt (getr s (r0num r2)))) S _ _ _ _ H4).
  - cbn [exec_instr]. rewrite H1, H2. reflexivity.
  - intros Q. step_tac.
  - intros n E. cbn [Val.shl] in E. revert E. destruct (Int.ltu n2 Int.iwordsize) eqn:Hl; [|intro E; discriminate]. intro E. injection E as <-.
    rewrite (rel_get0 rs s R r1 n1 H1), (rel_get0 rs s R r2 n2 H2), (shamt_of n2 Hl). apply val_slli; exact Hl.
  - intros b o. cbn [Val.shl]. destruct (Int.ltu n2 Int.iwordsize); discriminate.
Qed.

Lemma sim_srlw addr (Hp: Archi.ptr64 = false) ge f m rs s rd r1 r2 n1 n2
  (S: srel addr rs s) (H1: rs##r1 = Vint n1) (H2: rs##r2 = Vint n2)
  (H4: forall b o, rs PC = Vptr b o -> addr b (Ptrofs.unsigned o + 1) = addr b (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Psrlw rd r1 r2) rs m = Next rs' m /\
    (forall Q, steps [IInstruction (Srl (rnum rd) (r0num r1) (r0num r2))] s Q = Q s') /\ srel addr rs' s' /\ (forall w', rdb s' w' = rdb s w').
Proof.
  pose proof S as S0. destruct S0 as (R & _ & _).
  refine (sim_alu addr Hp ge f m rs s _ rd _ (Val.shru (Vint n1) (Vint n2)) (Utility.srl (getr s (r0num r1)) (Utility.regToShamt (getr s (r0num r2)))) S _ _ _ _ H4).
  - cbn [exec_instr]. rewrite H1, H2. reflexivity.
  - intros Q. step_tac.
  - intros n E. cbn [Val.shru] in E. revert E. destruct (Int.ltu n2 Int.iwordsize) eqn:Hl; [|intro E; discriminate]. intro E. injection E as <-.
    rewrite (rel_get0 rs s R r1 n1 H1), (rel_get0 rs s R r2 n2 H2), (shamt_of n2 Hl). apply val_srl_i; exact Hl.
  - intros b o. cbn [Val.shru]. destruct (Int.ltu n2 Int.iwordsize); discriminate.
Qed.

Lemma sim_sraw addr (Hp: Archi.ptr64 = false) ge f m rs s rd r1 r2 n1 n2
  (S: srel addr rs s) (H1: rs##r1 = Vint n1) (H2: rs##r2 = Vint n2)
  (H4: forall b o, rs PC = Vptr b o -> addr b (Ptrofs.unsigned o + 1) = addr b (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Psraw rd r1 r2) rs m = Next rs' m /\
    (forall Q, steps [IInstruction (Sra (rnum rd) (r0num r1) (r0num r2))] s Q = Q s') /\ srel addr rs' s' /\ (forall w', rdb s' w' = rdb s w').
Proof.
  pose proof S as S0. destruct S0 as (R & _ & _).
  refine (sim_alu addr Hp ge f m rs s _ rd _ (Val.shr (Vint n1) (Vint n2)) (Utility.sra (getr s (r0num r1)) (Utility.regToShamt (getr s (r0num r2)))) S _ _ _ _ H4).
  - cbn [exec_instr]. rewrite H1, H2. reflexivity.
  - intros Q. step_tac.
  - intros n E. cbn [Val.shr] in E. revert E. destruct (Int.ltu n2 Int.iwordsize) eqn:Hl; [|intro E; discriminate]. intro E. injection E as <-.
    rewrite (rel_get0 rs s R r1 n1 H1), (rel_get0 rs s R r2 n2 H2), (shamt_of n2 Hl). apply val_sra_i; exact Hl.
  - intros b o. cbn [Val.shr]. destruct (Int.ltu n2 Int.iwordsize); discriminate.
Qed.

Lemma sim_srliw addr (Hp: Archi.ptr64 = false) ge f m rs s rd r1 imm n1
  (S: srel addr rs s) (H1: rs##r1 = Vint n1) (Hlt: Int.ltu imm Int.iwordsize = true)
  (H4: forall b o, rs PC = Vptr b o -> addr b (Ptrofs.unsigned o + 1) = addr b (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Psrliw rd r1 imm) rs m = Next rs' m /\
    (forall Q, steps [IInstruction (Srli (rnum rd) (r0num r1) (Int.unsigned imm))] s Q = Q s') /\ srel addr rs' s' /\ (forall w', rdb s' w' = rdb s w').
Proof.
  pose proof S as S0. destruct S0 as (R & _ & _).
  refine (sim_alu addr Hp ge f m rs s _ rd _ (Vint (Int.shru n1 imm)) (Utility.srl (getr s (r0num r1)) (Int.unsigned imm)) S _ _ _ _ H4).
  - cbn [exec_instr]. rewrite H1. simpl. rewrite Hlt. reflexivity.
  - intros Q. step_tac.
  - intros n E. injection E as <-. rewrite (rel_get0 rs s R r1 n1 H1). apply val_srl_i; exact Hlt.
  - intros b o. discriminate.
Qed.

Lemma sim_sraiw addr (Hp: Archi.ptr64 = false) ge f m rs s rd r1 imm n1
  (S: srel addr rs s) (H1: rs##r1 = Vint n1) (Hlt: Int.ltu imm Int.iwordsize = true)
  (H4: forall b o, rs PC = Vptr b o -> addr b (Ptrofs.unsigned o + 1) = addr b (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Psraiw rd r1 imm) rs m = Next rs' m /\
    (forall Q, steps [IInstruction (Srai (rnum rd) (r0num r1) (Int.unsigned imm))] s Q = Q s') /\ srel addr rs' s' /\ (forall w', rdb s' w' = rdb s w').
Proof.
  pose proof S as S0. destruct S0 as (R & _ & _).
  refine (sim_alu addr Hp ge f m rs s _ rd _ (Vint (Int.shr n1 imm)) (Utility.sra (getr s (r0num r1)) (Int.unsigned imm)) S _ _ _ _ H4).
  - cbn [exec_instr]. rewrite H1. simpl. rewrite Hlt. reflexivity.
  - intros Q. step_tac.
  - intros n E. injection E as <-. rewrite (rel_get0 rs s R r1 n1 H1). apply val_sra_i; exact Hlt.
  - intros b o. discriminate.
Qed.

(** * Lot 3 : répartition par instruction *)

Definition ops_forms (rs: regset) (ins: instruction) : Prop :=
  match ins with
  | Psubw _ a b => (exists n, rs##a = Vint n) /\ (exists n, rs##b = Vint n)
  | Pandw _ a b => (exists n, rs##a = Vint n) /\ (exists n, rs##b = Vint n)
  | Porw _ a b => (exists n, rs##a = Vint n) /\ (exists n, rs##b = Vint n)
  | Pxorw _ a b => (exists n, rs##a = Vint n) /\ (exists n, rs##b = Vint n)
  | Psltw _ a b => (exists n, rs##a = Vint n) /\ (exists n, rs##b = Vint n)
  | Psltuw _ a b => (exists n, rs##a = Vint n) /\ (exists n, rs##b = Vint n)
  | Psllw _ a b => (exists n, rs##a = Vint n) /\ (exists n, rs##b = Vint n)
  | Psrlw _ a b => (exists n, rs##a = Vint n) /\ (exists n, rs##b = Vint n)
  | Psraw _ a b => (exists n, rs##a = Vint n) /\ (exists n, rs##b = Vint n)
  | Pandiw _ a _ => exists n, rs##a = Vint n
  | Poriw _ a _ => exists n, rs##a = Vint n
  | Pxoriw _ a _ => exists n, rs##a = Vint n
  | Psltiw _ a _ => exists n, rs##a = Vint n
  | Psltiuw _ a _ => exists n, rs##a = Vint n
  | Psrliw _ a imm => (exists n, rs##a = Vint n) /\ Int.ltu imm Int.iwordsize = true
  | Psraiw _ a imm => (exists n, rs##a = Vint n) /\ Int.ltu imm Int.iwordsize = true
  | _ => False
  end.

Section Forms.
Variables (ge: genv) (f: function) (bf: block) (a0: Z) (symtab ls: list (positive * Z))
          (symaddr: block -> Z -> Z) (m: Memory.Mem.mem).
Variable Hp : Archi.ptr64 = false.
Variable Hbe : Archi.big_endian = false.
Variable Hlay : layout a0 (fn_code f) = Some ls.
Variable Ha0 : a0 mod 4 = 0.
Variable Hrange : forall i, 0 <= iaddr a0 (fn_code f) i < M32.
Variable Hlen : Z.of_nat (length (fn_code f)) < M32.
Local Notation addr := (laddr bf a0 (fn_code f) symaddr).
Local Notation env := (mkenv (assoc symtab) (assoc ls)).

Lemma sim_instr_forms rs s o ins l
  (S: srel addr rs s) (M: mrel addr m s) (HPC: rs PC = Vptr bf o)
  (Hi: nth_error (fn_code f) (Z.to_nat (Ptrofs.unsigned o)) = Some ins)
  (Hl: expand env (addr bf (Ptrofs.unsigned o)) ins = Some l)
  (Hops: ops_forms rs ins) :
  exists rs' m' s', exec_instr ge f ins rs m = Next rs' m' /\ (forall Q, steps l s Q = Q s') /\
    srel addr rs' s' /\ mrel addr m' s'.
Proof.
  destruct (nextaddr f bf a0 symaddr Hlen o ins Hi) as [Hn1 Hn2].
  assert (H4: forall b0 o0, rs PC = Vptr b0 o0 -> addr b0 (Ptrofs.unsigned o0 + 1) = addr b0 (Ptrofs.unsigned o0) + 4 /\ Ptrofs.unsigned o0 + 1 < M32).
  { intros b0 o0 H. rewrite HPC in H. inversion H. subst. split; [|exact Hn2]. rewrite Hn1. unfold sz. destruct ins; simpl in Hops |- *; try contradiction; reflexivity. }
  destruct ins; simpl in Hops; cbn [expand] in Hl; try (exfalso; exact Hops); try discriminate.
  - (* Psltiw *)
    destruct Hops as [n1 H1]. inversion Hl. subst l.
    destruct (sim_sltiw addr Hp ge f m rs s rd rs0 imm n1 S H1 H4) as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', m, s'. split; [exact Hex | split; [exact Hst | split; [exact Hs | eapply mrel_rdb; eassumption]]].
  - (* Psltiuw *)
    destruct Hops as [n1 H1]. inversion Hl. subst l.
    destruct (sim_sltiuw addr Hp ge f m rs s rd rs0 imm n1 S H1 H4) as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', m, s'. split; [exact Hex | split; [exact Hst | split; [exact Hs | eapply mrel_rdb; eassumption]]].
  - (* Pandiw *)
    destruct Hops as [n1 H1]. inversion Hl. subst l.
    destruct (sim_andiw addr Hp ge f m rs s rd rs0 imm n1 S H1 H4) as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', m, s'. split; [exact Hex | split; [exact Hst | split; [exact Hs | eapply mrel_rdb; eassumption]]].
  - (* Poriw *)
    destruct Hops as [n1 H1]. inversion Hl. subst l.
    destruct (sim_oriw addr Hp ge f m rs s rd rs0 imm n1 S H1 H4) as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', m, s'. split; [exact Hex | split; [exact Hst | split; [exact Hs | eapply mrel_rdb; eassumption]]].
  - (* Pxoriw *)
    destruct Hops as [n1 H1]. inversion Hl. subst l.
    destruct (sim_xoriw addr Hp ge f m rs s rd rs0 imm n1 S H1 H4) as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', m, s'. split; [exact Hex | split; [exact Hst | split; [exact Hs | eapply mrel_rdb; eassumption]]].
  - (* Psrliw *)
    destruct Hops as [[n1 H1] Hlt]. inversion Hl. subst l.
    destruct (sim_srliw addr Hp ge f m rs s rd rs0 imm n1 S H1 Hlt H4) as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', m, s'. split; [exact Hex | split; [exact Hst | split; [exact Hs | eapply mrel_rdb; eassumption]]].
  - (* Psraiw *)
    destruct Hops as [[n1 H1] Hlt]. inversion Hl. subst l.
    destruct (sim_sraiw addr Hp ge f m rs s rd rs0 imm n1 S H1 Hlt H4) as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', m, s'. split; [exact Hex | split; [exact Hst | split; [exact Hs | eapply mrel_rdb; eassumption]]].
  - (* Psubw *)
    destruct Hops as [[n1 H1] [n2 H2]]. inversion Hl. subst l.
    destruct (sim_subw addr Hp ge f m rs s rd rs1 rs2 n1 n2 S H1 H2 H4) as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', m, s'. split; [exact Hex | split; [exact Hst | split; [exact Hs | eapply mrel_rdb; eassumption]]].
  - (* Psltw *)
    destruct Hops as [[n1 H1] [n2 H2]]. inversion Hl. subst l.
    destruct (sim_slt addr Hp ge f m rs s rd rs1 rs2 n1 n2 S H1 H2 H4) as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', m, s'. split; [exact Hex | split; [exact Hst | split; [exact Hs | eapply mrel_rdb; eassumption]]].
  - (* Psltuw *)
    destruct Hops as [[n1 H1] [n2 H2]]. inversion Hl. subst l.
    destruct (sim_sltu addr Hp ge f m rs s rd rs1 rs2 n1 n2 S H1 H2 H4) as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', m, s'. split; [exact Hex | split; [exact Hst | split; [exact Hs | eapply mrel_rdb; eassumption]]].
  - (* Pandw *)
    destruct Hops as [[n1 H1] [n2 H2]]. inversion Hl. subst l.
    destruct (sim_andw addr Hp ge f m rs s rd rs1 rs2 n1 n2 S H1 H2 H4) as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', m, s'. split; [exact Hex | split; [exact Hst | split; [exact Hs | eapply mrel_rdb; eassumption]]].
  - (* Porw *)
    destruct Hops as [[n1 H1] [n2 H2]]. inversion Hl. subst l.
    destruct (sim_orw addr Hp ge f m rs s rd rs1 rs2 n1 n2 S H1 H2 H4) as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', m, s'. split; [exact Hex | split; [exact Hst | split; [exact Hs | eapply mrel_rdb; eassumption]]].
  - (* Pxorw *)
    destruct Hops as [[n1 H1] [n2 H2]]. inversion Hl. subst l.
    destruct (sim_xorw addr Hp ge f m rs s rd rs1 rs2 n1 n2 S H1 H2 H4) as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', m, s'. split; [exact Hex | split; [exact Hst | split; [exact Hs | eapply mrel_rdb; eassumption]]].
  - (* Psllw *)
    destruct Hops as [[n1 H1] [n2 H2]]. inversion Hl. subst l.
    destruct (sim_sllw addr Hp ge f m rs s rd rs1 rs2 n1 n2 S H1 H2 H4) as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', m, s'. split; [exact Hex | split; [exact Hst | split; [exact Hs | eapply mrel_rdb; eassumption]]].
  - (* Psrlw *)
    destruct Hops as [[n1 H1] [n2 H2]]. inversion Hl. subst l.
    destruct (sim_srlw addr Hp ge f m rs s rd rs1 rs2 n1 n2 S H1 H2 H4) as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', m, s'. split; [exact Hex | split; [exact Hst | split; [exact Hs | eapply mrel_rdb; eassumption]]].
  - (* Psraw *)
    destruct Hops as [[n1 H1] [n2 H2]]. inversion Hl. subst l.
    destruct (sim_sraw addr Hp ge f m rs s rd rs1 rs2 n1 n2 S H1 H2 H4) as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', m, s'. split; [exact Hex | split; [exact Hst | split; [exact Hs | eapply mrel_rdb; eassumption]]].
Qed.

End Forms.
