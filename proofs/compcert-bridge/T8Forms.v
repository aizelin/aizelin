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
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8Step t8.T8Run t8.T8Ext.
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


(** * Branchements conditionnels : bne, blt, bltu, bge, bgeu *)


Lemma step_bne s a b imm P
  (Hal: Utility.reg_eqb (getr s a) (getr s b) = false ->
        Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
  T8Sim.step (Bne a b imm) s P =
  if Utility.reg_eqb (getr s a) (getr s b)
  then P (adv s)
  else P (mkst (regs s) (Utility.add (pc s) (ZToReg imm)) (Utility.add (pc s) (ZToReg imm))).
Proof.
  unfold T8Sim.step, run. simpl.
  assert (E4: Zmod.unsigned (4 : Zmod (Z.pow_pos 2 32)) = 4) by reflexivity.
  unfold Utility.reg_eqb in *. simpl in *.
  change (getr (start s) a) with (getr s a). change (getr (start s) b) with (getr s b).
  unfold when.
  lazymatch goal with |- context [Zmod.eqb ?x ?y] => destruct (Zmod.eqb x y) eqn:E end.
  - simpl in E. rewrite E. simpl. reflexivity.
  - assert (Hal' := Hal). unfold Utility.add in Hal'. simpl in Hal'.
    assert (E': Zmod.eqb (getr s a) (getr s b) = false) by exact E.
    specialize (Hal' E'). simpl in E. rewrite E. rewrite E4, Hal'. simpl. reflexivity.
Qed.


Lemma step_blt s a b imm P
  (Hal: Utility.signed_less_than (getr s a) (getr s b) = true ->
        Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
  T8Sim.step (Blt a b imm) s P =
  if Utility.signed_less_than (getr s a) (getr s b)
  then P (mkst (regs s) (Utility.add (pc s) (ZToReg imm)) (Utility.add (pc s) (ZToReg imm)))
  else P (adv s).
Proof.
  unfold T8Sim.step, run. simpl.
  assert (E4: Zmod.unsigned (4 : Zmod (Z.pow_pos 2 32)) = 4) by reflexivity.
  unfold Utility.signed_less_than in *. simpl in *.
  change (getr (start s) a) with (getr s a). change (getr (start s) b) with (getr s b).
  unfold when.
  lazymatch goal with |- context [Z.ltb ?x ?y] => destruct (Z.ltb x y) eqn:E end.
  - assert (Hal' := Hal). unfold Utility.add in Hal'. simpl in Hal'.
    specialize (Hal' eq_refl). rewrite E4, Hal'. simpl. reflexivity.
  - simpl. reflexivity.
Qed.

Lemma step_bltu s a b imm P
  (Hal: Utility.ltu (getr s a) (getr s b) = true ->
        Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
  T8Sim.step (Bltu a b imm) s P =
  if Utility.ltu (getr s a) (getr s b)
  then P (mkst (regs s) (Utility.add (pc s) (ZToReg imm)) (Utility.add (pc s) (ZToReg imm)))
  else P (adv s).
Proof.
  unfold T8Sim.step, run. simpl.
  assert (E4: Zmod.unsigned (4 : Zmod (Z.pow_pos 2 32)) = 4) by reflexivity.
  unfold Utility.ltu in *. simpl in *.
  change (getr (start s) a) with (getr s a). change (getr (start s) b) with (getr s b).
  unfold when.
  lazymatch goal with |- context [Z.ltb ?x ?y] => destruct (Z.ltb x y) eqn:E end.
  - assert (Hal' := Hal). unfold Utility.add in Hal'. simpl in Hal'.
    specialize (Hal' eq_refl). rewrite E4, Hal'. simpl. reflexivity.
  - simpl. reflexivity.
Qed.

Lemma step_bge s a b imm P
  (Hal: negb (Utility.signed_less_than (getr s a) (getr s b)) = true ->
        Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
  T8Sim.step (Bge a b imm) s P =
  if negb (Utility.signed_less_than (getr s a) (getr s b))
  then P (mkst (regs s) (Utility.add (pc s) (ZToReg imm)) (Utility.add (pc s) (ZToReg imm)))
  else P (adv s).
Proof.
  unfold T8Sim.step, run. simpl.
  assert (E4: Zmod.unsigned (4 : Zmod (Z.pow_pos 2 32)) = 4) by reflexivity.
  unfold Utility.signed_less_than in *. simpl in *.
  change (getr (start s) a) with (getr s a). change (getr (start s) b) with (getr s b).
  unfold when.
  lazymatch goal with |- context [Z.ltb ?x ?y] => destruct (Z.ltb x y) eqn:E end.
  - simpl. reflexivity.
  - assert (Hal' := Hal). unfold Utility.add in Hal'. simpl in Hal'.
    specialize (Hal' eq_refl). rewrite E4, Hal'. simpl. reflexivity.
Qed.

Lemma step_bgeu s a b imm P
  (Hal: negb (Utility.ltu (getr s a) (getr s b)) = true ->
        Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
  T8Sim.step (Bgeu a b imm) s P =
  if negb (Utility.ltu (getr s a) (getr s b))
  then P (mkst (regs s) (Utility.add (pc s) (ZToReg imm)) (Utility.add (pc s) (ZToReg imm)))
  else P (adv s).
Proof.
  unfold T8Sim.step, run. simpl.
  assert (E4: Zmod.unsigned (4 : Zmod (Z.pow_pos 2 32)) = 4) by reflexivity.
  unfold Utility.ltu in *. simpl in *.
  change (getr (start s) a) with (getr s a). change (getr (start s) b) with (getr s b).
  unfold when.
  lazymatch goal with |- context [Z.ltb ?x ?y] => destruct (Z.ltb x y) eqn:E end.
  - simpl. reflexivity.
  - assert (Hal' := Hal). unfold Utility.add in Hal'. simpl in Hal'.
    specialize (Hal' eq_refl). rewrite E4, Hal'. simpl. reflexivity.
Qed.


Lemma sim_br_gen addr bf (Hp: Archi.ptr64 = false) ge f m rs s ins l pos o T
  (mk: Z -> Z -> Z -> InstructionI) (rs1 rs2: ireg0) (cb: bool)
  (S: srel addr rs s) (HPC: rs PC = Vptr bf o)
  (Hl: label_pos l 0 (fn_code f) = Some pos) (Hpos: 0 <= pos < M32) (HT: addr bf pos = T) (HT0: 0 <= T < M32)
  (Hal: cb = true -> T mod 4 = 0)
  (H4: addr bf (Ptrofs.unsigned o + 1) = addr bf (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32)
  (Hex1: cb = true -> exec_instr ge f ins rs m = Next (rs#PC <- (Vptr bf (Ptrofs.repr pos))) m)
  (Hex0: cb = false -> exec_instr ge f ins rs m = Next (nextinstr rs) m)
  (Hstep: forall P, (cb = true -> Zmod.unsigned (Utility.add (pc s) (ZToReg (T - addr bf (Ptrofs.unsigned o)))) mod 4 = 0) ->
     T8Sim.step (mk (r0num rs1) (r0num rs2) (T - addr bf (Ptrofs.unsigned o))) s P =
     if cb then P (mkst (regs s) (Utility.add (pc s) (ZToReg (T - addr bf (Ptrofs.unsigned o)))) (Utility.add (pc s) (ZToReg (T - addr bf (Ptrofs.unsigned o)))))
     else P (adv s)) :
  exists rs' s', exec_instr ge f ins rs m = Next rs' m /\
    (forall Q, T8Sim.step (mk (r0num rs1) (r0num rs2) (T - addr bf (Ptrofs.unsigned o))) s Q = Q s') /\
    srel addr rs' s' /\ (forall w, rdb s' w = rdb s w).
Proof.
  pose proof S as S0. destruct S as (R & RP & b' & o' & HPC' & Hpcs).
  rewrite HPC in HPC'. inversion HPC'. subst b' o'. clear HPC'.
  destruct cb eqn:Ecb.
  - exists (rs#PC <- (Vptr bf (Ptrofs.repr pos))), (mkst (regs s) (ZToReg T) (ZToReg T)).
    split; [|split; [|split]].
    + apply Hex1. reflexivity.
    + intros Q.
      assert (E: Utility.add (pc s) (ZToReg (T - addr bf (Ptrofs.unsigned o))) = ZToReg T).
      { rewrite Hpcs. unfold Utility.add. simpl.
        change (ZToReg _) with (Zmod.of_Z (2^32) (addr bf (Ptrofs.unsigned o))).
        change (ZToReg (T - _)) with (Zmod.of_Z (2^32) (T - addr bf (Ptrofs.unsigned o))).
        rewrite <- Zmod.of_Z_add. f_equal. lia. }
      rewrite Hstep.
      * rewrite E. reflexivity.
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
    + apply Hex0. reflexivity.
    + intros Q. rewrite Hstep by (intros Hc; discriminate). reflexivity.
    + apply (next_srel addr Hp rs rs s s); try assumption; try reflexivity.
      * destruct S0 as (_ & _ & Pr). exact Pr.
      * intros b1 o1 H1'. rewrite HPC in H1'. inversion H1'. subst. exact H4.
    + intros w. apply rdb_adv.
Qed.


Lemma slt_bool (n1 n2: int) : Utility.signed_less_than (ZToReg (Int.unsigned n1) : W) (ZToReg (Int.unsigned n2)) = Int.lt n1 n2.
Proof.
  unfold Utility.signed_less_than. simpl. change (Z.pow_pos 2 32) with (2^32). rewrite !signed_of_int. unfold Int.lt.
  destruct (zlt (Int.signed n1) (Int.signed n2)) as [L|L].
  - apply Z.ltb_lt. exact L.
  - apply Z.ltb_nlt. exact L.
Qed.

Lemma ltu_bool (n1 n2: int) : Utility.ltu (ZToReg (Int.unsigned n1) : W) (ZToReg (Int.unsigned n2)) = Int.ltu n1 n2.
Proof.
  unfold Utility.ltu. simpl. change (Z.pow_pos 2 32) with (2^32). rewrite !Zmod.unsigned_of_Z. change (2^32) with M32. rewrite !uint_mod. unfold Int.ltu.
  destruct (zlt (Int.unsigned n1) (Int.unsigned n2)) as [L|L].
  - apply Z.ltb_lt. exact L.
  - apply Z.ltb_nlt. exact L.
Qed.

Lemma sim_bne addr bf (Hp: Archi.ptr64 = false) ge f m rs s s1 s2 l pos o a b T
  (S: srel addr rs s) (HPC: rs PC = Vptr bf o) (H1: rs##s1 = Vint a) (H2: rs##s2 = Vint b)
  (Hl: label_pos l 0 (fn_code f) = Some pos) (Hpos: 0 <= pos < M32) (HT: addr bf pos = T) (HT0: 0 <= T < M32)
  (Hal: negb (Int.eq a b) = true -> T mod 4 = 0)
  (H4: addr bf (Ptrofs.unsigned o + 1) = addr bf (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Pbnew s1 s2 l) rs m = Next rs' m /\
    (forall Q, T8Sim.step (Bne (r0num s1) (r0num s2) (T - addr bf (Ptrofs.unsigned o))) s Q = Q s') /\
    srel addr rs' s' /\ (forall w, rdb s' w = rdb s w).
Proof.
  pose proof S as S0. destruct S0 as (R & _ & _).
  assert (G: Utility.reg_eqb (getr s (r0num s1)) (getr s (r0num s2)) = Int.eq a b).
  { rewrite (rel_get0 rs s R s1 a H1), (rel_get0 rs s R s2 b H2). apply (eqb_int a b). }
  refine (sim_br_gen addr bf Hp ge f m rs s (Pbnew s1 s2 l) l pos o T Bne s1 s2 (negb (Int.eq a b)) S HPC Hl Hpos HT HT0 Hal H4 _ _ _).
  - intros E. cbn [exec_instr]. rewrite H1, H2. simpl. unfold Int.cmp, Int.cmpu. rewrite E.
    unfold eval_branch, goto_label. rewrite Hl, HPC. reflexivity.
  - intros E. cbn [exec_instr]. rewrite H1, H2. simpl. unfold Int.cmp, Int.cmpu. rewrite E. reflexivity.
  - intros P Hal'. rewrite step_bne.
    + rewrite G. destruct (Int.eq a b); reflexivity.
    + intros Hc. apply Hal'. rewrite G in Hc. first [exact Hc | (rewrite Hc; reflexivity)].
Qed.

Lemma sim_blt addr bf (Hp: Archi.ptr64 = false) ge f m rs s s1 s2 l pos o a b T
  (S: srel addr rs s) (HPC: rs PC = Vptr bf o) (H1: rs##s1 = Vint a) (H2: rs##s2 = Vint b)
  (Hl: label_pos l 0 (fn_code f) = Some pos) (Hpos: 0 <= pos < M32) (HT: addr bf pos = T) (HT0: 0 <= T < M32)
  (Hal: Int.lt a b = true -> T mod 4 = 0)
  (H4: addr bf (Ptrofs.unsigned o + 1) = addr bf (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Pbltw s1 s2 l) rs m = Next rs' m /\
    (forall Q, T8Sim.step (Blt (r0num s1) (r0num s2) (T - addr bf (Ptrofs.unsigned o))) s Q = Q s') /\
    srel addr rs' s' /\ (forall w, rdb s' w = rdb s w).
Proof.
  pose proof S as S0. destruct S0 as (R & _ & _).
  assert (G: Utility.signed_less_than (getr s (r0num s1)) (getr s (r0num s2)) = Int.lt a b).
  { rewrite (rel_get0 rs s R s1 a H1), (rel_get0 rs s R s2 b H2). apply (slt_bool a b). }
  refine (sim_br_gen addr bf Hp ge f m rs s (Pbltw s1 s2 l) l pos o T Blt s1 s2 (Int.lt a b) S HPC Hl Hpos HT HT0 Hal H4 _ _ _).
  - intros E. cbn [exec_instr]. rewrite H1, H2. simpl. unfold Int.cmp, Int.cmpu. rewrite E.
    unfold eval_branch, goto_label. rewrite Hl, HPC. reflexivity.
  - intros E. cbn [exec_instr]. rewrite H1, H2. simpl. unfold Int.cmp, Int.cmpu. rewrite E. reflexivity.
  - intros P Hal'. rewrite step_blt.
    + rewrite G. reflexivity.
    + intros Hc. apply Hal'. rewrite G in Hc. first [exact Hc | (rewrite Hc; reflexivity)].
Qed.

Lemma sim_bltu addr bf (Hp: Archi.ptr64 = false) ge f m rs s s1 s2 l pos o a b T
  (S: srel addr rs s) (HPC: rs PC = Vptr bf o) (H1: rs##s1 = Vint a) (H2: rs##s2 = Vint b)
  (Hl: label_pos l 0 (fn_code f) = Some pos) (Hpos: 0 <= pos < M32) (HT: addr bf pos = T) (HT0: 0 <= T < M32)
  (Hal: Int.ltu a b = true -> T mod 4 = 0)
  (H4: addr bf (Ptrofs.unsigned o + 1) = addr bf (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Pbltuw s1 s2 l) rs m = Next rs' m /\
    (forall Q, T8Sim.step (Bltu (r0num s1) (r0num s2) (T - addr bf (Ptrofs.unsigned o))) s Q = Q s') /\
    srel addr rs' s' /\ (forall w, rdb s' w = rdb s w).
Proof.
  pose proof S as S0. destruct S0 as (R & _ & _).
  assert (G: Utility.ltu (getr s (r0num s1)) (getr s (r0num s2)) = Int.ltu a b).
  { rewrite (rel_get0 rs s R s1 a H1), (rel_get0 rs s R s2 b H2). apply (ltu_bool a b). }
  refine (sim_br_gen addr bf Hp ge f m rs s (Pbltuw s1 s2 l) l pos o T Bltu s1 s2 (Int.ltu a b) S HPC Hl Hpos HT HT0 Hal H4 _ _ _).
  - intros E. cbn [exec_instr]. rewrite H1, H2. simpl. unfold Int.cmp, Int.cmpu. rewrite E.
    unfold eval_branch, goto_label. rewrite Hl, HPC. reflexivity.
  - intros E. cbn [exec_instr]. rewrite H1, H2. simpl. unfold Int.cmp, Int.cmpu. rewrite E. reflexivity.
  - intros P Hal'. rewrite step_bltu.
    + rewrite G. reflexivity.
    + intros Hc. apply Hal'. rewrite G in Hc. first [exact Hc | (rewrite Hc; reflexivity)].
Qed.

Lemma sim_bge addr bf (Hp: Archi.ptr64 = false) ge f m rs s s1 s2 l pos o a b T
  (S: srel addr rs s) (HPC: rs PC = Vptr bf o) (H1: rs##s1 = Vint a) (H2: rs##s2 = Vint b)
  (Hl: label_pos l 0 (fn_code f) = Some pos) (Hpos: 0 <= pos < M32) (HT: addr bf pos = T) (HT0: 0 <= T < M32)
  (Hal: negb (Int.lt a b) = true -> T mod 4 = 0)
  (H4: addr bf (Ptrofs.unsigned o + 1) = addr bf (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Pbgew s1 s2 l) rs m = Next rs' m /\
    (forall Q, T8Sim.step (Bge (r0num s1) (r0num s2) (T - addr bf (Ptrofs.unsigned o))) s Q = Q s') /\
    srel addr rs' s' /\ (forall w, rdb s' w = rdb s w).
Proof.
  pose proof S as S0. destruct S0 as (R & _ & _).
  assert (G: Utility.signed_less_than (getr s (r0num s1)) (getr s (r0num s2)) = Int.lt a b).
  { rewrite (rel_get0 rs s R s1 a H1), (rel_get0 rs s R s2 b H2). apply (slt_bool a b). }
  refine (sim_br_gen addr bf Hp ge f m rs s (Pbgew s1 s2 l) l pos o T Bge s1 s2 (negb (Int.lt a b)) S HPC Hl Hpos HT HT0 Hal H4 _ _ _).
  - intros E. cbn [exec_instr]. rewrite H1, H2. simpl. unfold Int.cmp, Int.cmpu. rewrite E.
    unfold eval_branch, goto_label. rewrite Hl, HPC. reflexivity.
  - intros E. cbn [exec_instr]. rewrite H1, H2. simpl. unfold Int.cmp, Int.cmpu. rewrite E. reflexivity.
  - intros P Hal'. rewrite step_bge.
    + rewrite G. reflexivity.
    + intros Hc. apply Hal'. rewrite G in Hc. first [exact Hc | (rewrite Hc; reflexivity)].
Qed.

Lemma sim_bgeu addr bf (Hp: Archi.ptr64 = false) ge f m rs s s1 s2 l pos o a b T
  (S: srel addr rs s) (HPC: rs PC = Vptr bf o) (H1: rs##s1 = Vint a) (H2: rs##s2 = Vint b)
  (Hl: label_pos l 0 (fn_code f) = Some pos) (Hpos: 0 <= pos < M32) (HT: addr bf pos = T) (HT0: 0 <= T < M32)
  (Hal: negb (Int.ltu a b) = true -> T mod 4 = 0)
  (H4: addr bf (Ptrofs.unsigned o + 1) = addr bf (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Pbgeuw s1 s2 l) rs m = Next rs' m /\
    (forall Q, T8Sim.step (Bgeu (r0num s1) (r0num s2) (T - addr bf (Ptrofs.unsigned o))) s Q = Q s') /\
    srel addr rs' s' /\ (forall w, rdb s' w = rdb s w).
Proof.
  pose proof S as S0. destruct S0 as (R & _ & _).
  assert (G: Utility.ltu (getr s (r0num s1)) (getr s (r0num s2)) = Int.ltu a b).
  { rewrite (rel_get0 rs s R s1 a H1), (rel_get0 rs s R s2 b H2). apply (ltu_bool a b). }
  refine (sim_br_gen addr bf Hp ge f m rs s (Pbgeuw s1 s2 l) l pos o T Bgeu s1 s2 (negb (Int.ltu a b)) S HPC Hl Hpos HT HT0 Hal H4 _ _ _).
  - intros E. cbn [exec_instr]. rewrite H1, H2. simpl. unfold Int.cmp, Int.cmpu. rewrite E.
    unfold eval_branch, goto_label. rewrite Hl, HPC. reflexivity.
  - intros E. cbn [exec_instr]. rewrite H1, H2. simpl. unfold Int.cmp, Int.cmpu. rewrite E. reflexivity.
  - intros P Hal'. rewrite step_bgeu.
    + rewrite G. reflexivity.
    + intros Hc. apply Hal'. rewrite G in Hc. first [exact Hc | (rewrite Hc; reflexivity)].
Qed.


(** * Sauts par registre et par symbole : jr, jalr, tail ; fence *)

Lemma step_jalr1 s rs1 P
  (Hal: Zmod.unsigned (getr s rs1) mod 4 = 0) :
  T8Sim.step (Jalr 1 rs1 0) s P =
  P (mkst (regs (setr s (rnum X1) (Utility.add (pc s) (ZToReg 4)))) (getr s rs1) (getr s rs1)).
Proof.
  assert (Hev: Zmod.unsigned (getr s rs1) mod 2 = 0).
  { pose proof (Z.mod_divide (Zmod.unsigned (getr s rs1)) 4 ltac:(lia)) as D1.
    pose proof (Z.mod_divide (Zmod.unsigned (getr s rs1)) 2 ltac:(lia)) as D2.
    apply D2. apply D1 in Hal. destruct Hal as [k Hk]. exists (2 * k). lia. }
  unfold T8Sim.step, run. simpl.
  change (getr (start s) rs1) with (getr s rs1).
  lazymatch goal with |- context [Zmod.and ?a ?b] =>
    assert (Hm: Zmod.and a b = getr s rs1) by (change (Zmod.and a b) with (Utility.and (Utility.add (getr s rs1) (ZToReg 0)) (Utility.lnot (ZToReg 1)));
      rewrite add_zero_r; exact (and_lnot1 (getr s rs1) Hev));
    rewrite Hm end.
  assert (E4: Zmod.unsigned (4 : Zmod (Z.pow_pos 2 32)) = 4) by reflexivity.
  simpl in Hal. rewrite E4, Hal. simpl. reflexivity.
Qed.

Lemma sim_jr addr (Hp: Archi.ptr64 = false) ge f m rs s r sg b o
  (S: srel addr rs s) (Hr: rs (IR r) = Vptr b o)
  (Hrng: 0 <= addr b (Ptrofs.unsigned o) < M32) (Hal: addr b (Ptrofs.unsigned o) mod 4 = 0) :
  exec_instr ge f (Pj_r r sg) rs m = Next (rs#PC <- (Vptr b o)) m /\
  (forall Q, T8Sim.step (Jalr 0 (rnum r) 0) s Q =
     Q (mkst (regs s) (ZToReg (addr b (Ptrofs.unsigned o))) (ZToReg (addr b (Ptrofs.unsigned o))))) /\
  srel addr (rs#PC <- (Vptr b o)) (mkst (regs s) (ZToReg (addr b (Ptrofs.unsigned o))) (ZToReg (addr b (Ptrofs.unsigned o)))).
Proof.
  destruct S as (R & RP & Pr).
  assert (G: getr s (rnum r) = ZToReg (addr b (Ptrofs.unsigned o))) by exact (RP r b o Hr).
  split; [|split].
  - simpl. rewrite Hr. reflexivity.
  - intros Q. rewrite step_jalr0.
    + rewrite G. reflexivity.
    + rewrite G, unsigned_zreg. rewrite (Z.mod_small (addr b (Ptrofs.unsigned o)) 4294967296) by (unfold M32 in Hrng; lia). exact Hal.
  - split; [|split].
    + intros r' n H. rewrite Pregmap.gso in H by discriminate. rewrite getr_pc_indep. apply R. exact H.
    + intros r' b' o' H. rewrite Pregmap.gso in H by discriminate. rewrite getr_pc_indep. apply RP. exact H.
    + exists b, o. rewrite Pregmap.gss. split; reflexivity.
Qed.

Lemma sim_jalr addr (Hp: Archi.ptr64 = false) ge f m rs s r sg bf o b o'
  (S: srel addr rs s) (HPC: rs PC = Vptr bf o) (Hr: rs (IR r) = Vptr b o')
  (Hrng: 0 <= addr b (Ptrofs.unsigned o') < M32) (Hal: addr b (Ptrofs.unsigned o') mod 4 = 0)
  (H4: addr bf (Ptrofs.unsigned o + 1) = addr bf (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exec_instr ge f (Pjal_r r sg) rs m = Next (rs#PC <- (Vptr b o') # (IR X1) <- (Vptr bf (Ptrofs.add o Ptrofs.one))) m /\
  (forall Q, T8Sim.step (Jalr 1 (rnum r) 0) s Q =
     Q (mkst (regs (setr s (rnum X1) (Utility.add (pc s) (ZToReg 4)))) (ZToReg (addr b (Ptrofs.unsigned o'))) (ZToReg (addr b (Ptrofs.unsigned o'))))) /\
  srel addr (rs#PC <- (Vptr b o') # (IR X1) <- (Vptr bf (Ptrofs.add o Ptrofs.one)))
       (mkst (regs (setr s (rnum X1) (Utility.add (pc s) (ZToReg 4)))) (ZToReg (addr b (Ptrofs.unsigned o'))) (ZToReg (addr b (Ptrofs.unsigned o')))).
Proof.
  destruct S as (R & RP & b0 & o0 & HPC' & Hpcs).
  rewrite HPC in HPC'. inversion HPC'. subst b0 o0. clear HPC'.
  destruct H4 as [Ha Hb].
  assert (G: getr s (rnum r) = ZToReg (addr b (Ptrofs.unsigned o'))) by exact (RP r b o' Hr).
  assert (Hra: Utility.add (pc s) (ZToReg 4) = ZToReg (addr bf (Ptrofs.unsigned (Ptrofs.add o Ptrofs.one)))).
  { rewrite (ptrofs_next_gen Hp o Hb), Ha, Hpcs. unfold Utility.add. simpl.
    change (ZToReg _) with (Zmod.of_Z (2^32) (addr bf (Ptrofs.unsigned o))).
    change (ZToReg 4) with (Zmod.of_Z (2^32) 4). rewrite <- Zmod.of_Z_add. reflexivity. }
  split; [|split].
  - simpl. rewrite Hr, HPC. simpl. reflexivity.
  - intros Q. rewrite step_jalr1.
    + rewrite G. reflexivity.
    + rewrite G, unsigned_zreg. rewrite (Z.mod_small (addr b (Ptrofs.unsigned o')) 4294967296) by (unfold M32 in Hrng; lia). exact Hal.
  - split; [|split].
    + intros r' n H. destruct (ireg_eq r' X1).
      * subst. rewrite Pregmap.gss in H. discriminate.
      * rewrite Pregmap.gso in H by congruence. rewrite Pregmap.gso in H by discriminate.
        rewrite getr_pc_indep. rewrite setr_get_other by congruence. apply R. exact H.
    + intros r' b1 o1 H. destruct (ireg_eq r' X1).
      * subst. rewrite Pregmap.gss in H. inversion H. subst. rewrite getr_pc_indep. rewrite setr_get_same. exact Hra.
      * rewrite Pregmap.gso in H by congruence. rewrite Pregmap.gso in H by discriminate.
        rewrite getr_pc_indep. rewrite setr_get_other by congruence. apply RP. exact H.
    + exists b, o'. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gss. split; reflexivity.
Qed.

Lemma sim_tail addr (Hp: Archi.ptr64 = false) ge f m rs s sy sg o bf bs
  (S: srel addr rs s) (HPC: rs PC = Vptr bf o) (Hsym: Genv.find_symbol ge sy = Some bs)
  (HT0: 0 <= addr bs 0 < M32) (Hal: addr bs 0 mod 4 = 0) :
  exec_instr ge f (Pj_s sy sg) rs m = Next (rs#PC <- (Vptr bs Ptrofs.zero) # (IR X31) <- Vundef) m /\
  (forall Q, T8Sim.step (Jal 0 (addr bs 0 - addr bf (Ptrofs.unsigned o))) s Q =
     Q (mkst (regs s) (ZToReg (addr bs 0)) (ZToReg (addr bs 0)))) /\
  srel addr (rs#PC <- (Vptr bs Ptrofs.zero) # (IR X31) <- Vundef) (mkst (regs s) (ZToReg (addr bs 0)) (ZToReg (addr bs 0))).
Proof.
  destruct S as (R & RP & b' & o' & HPC' & Hpcs).
  rewrite HPC in HPC'. inversion HPC'. subst b' o'. clear HPC'.
  assert (E: Utility.add (pc s) (ZToReg (addr bs 0 - addr bf (Ptrofs.unsigned o))) = ZToReg (addr bs 0)).
  { rewrite Hpcs. unfold Utility.add. simpl.
    change (ZToReg _) with (Zmod.of_Z (2^32) (addr bf (Ptrofs.unsigned o))).
    change (ZToReg (addr bs 0 - _)) with (Zmod.of_Z (2^32) (addr bs 0 - addr bf (Ptrofs.unsigned o))).
    rewrite <- Zmod.of_Z_add. f_equal. lia. }
  split; [|split].
  - simpl. unfold Genv.symbol_address. rewrite Hsym. simpl. reflexivity.
  - intros Q. rewrite step_jal.
    + rewrite E. reflexivity.
    + rewrite E. change (ZToReg (addr bs 0)) with (Zmod.of_Z (2^32) (addr bs 0)). rewrite Zmod.unsigned_of_Z.
      rewrite (Z.mod_small (addr bs 0) (2^32)) by (unfold M32 in HT0; change (2^32) with 4294967296; lia).
      exact Hal.
  - split; [|split].
    + intros r' n H. destruct (ireg_eq r' X31).
      * subst. rewrite Pregmap.gss in H. discriminate.
      * rewrite Pregmap.gso in H by congruence. rewrite Pregmap.gso in H by discriminate.
        rewrite getr_pc_indep. apply R. exact H.
    + intros r' b1 o1 H. destruct (ireg_eq r' X31).
      * subst. rewrite Pregmap.gss in H. discriminate.
      * rewrite Pregmap.gso in H by congruence. rewrite Pregmap.gso in H by discriminate.
        rewrite getr_pc_indep. apply RP. exact H.
    + exists bs, Ptrofs.zero. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gss. split; [reflexivity|]. simpl.
      rewrite Ptrofs.unsigned_zero. reflexivity.
Qed.

(** [Pfence] n'est pas modélisée par la sémantique de CompCert (« not generated directly by Asmgen ») : le pas est bloqué.
    Le théorème de CompCert ne dit donc rien de cette instruction, que T8 ne relie pas à riscv-coq. *)
Lemma exec_fence_stuck ge f rs m : exec_instr ge f Pfence rs m = Stuck.
Proof. reflexivity. Qed.

(** * Lot 3 : répartition par instruction *)

Definition ops_forms (ge: genv) (addr: block -> Z -> Z) (symtab: list (positive * Z)) (rs: regset) (ins: instruction) : Prop :=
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
  | Pbnew a b _ => (exists n, rs##a = Vint n) /\ (exists n, rs##b = Vint n)
  | Pbltw a b _ => (exists n, rs##a = Vint n) /\ (exists n, rs##b = Vint n)
  | Pbltuw a b _ => (exists n, rs##a = Vint n) /\ (exists n, rs##b = Vint n)
  | Pbgew a b _ => (exists n, rs##a = Vint n) /\ (exists n, rs##b = Vint n)
  | Pbgeuw a b _ => (exists n, rs##a = Vint n) /\ (exists n, rs##b = Vint n)
  | Pj_s sy _ => exists bs a, Genv.find_symbol ge sy = Some bs /\ assoc symtab sy = Some a /\ addr bs 0 = a /\ 0 <= a < M32 /\ a mod 4 = 0
  | Pj_r r _ | Pjal_r r _ => exists b o, rs (IR r) = Vptr b o /\ 0 <= addr b (Ptrofs.unsigned o) < M32 /\ addr b (Ptrofs.unsigned o) mod 4 = 0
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
  (Hops: ops_forms ge addr symtab rs ins) :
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
  - (* Pj_s *)
    lazymatch goal with |- context [Pj_s ?x ?y] => remember x as sy_; remember y as sg_ end.
    destruct Hops as (bs & a & Hsym & Hsa & Haddr & Hr & Hal0).
    cbn in Hl. rewrite Hsa in Hl. cbn [bind] in Hl. inversion Hl. subst l.
    assert (HT0: 0 <= addr bs 0 < M32) by (rewrite Haddr; exact Hr).
    assert (Hal': addr bs 0 mod 4 = 0) by (rewrite Haddr; exact Hal0).
    destruct (sim_tail addr Hp ge f m rs s sy_ sg_ o bf bs S HPC Hsym HT0 Hal') as (Hex & Hst & Hs).
    rewrite Haddr in Hst. rewrite Haddr in Hs.
    eexists _, m, _. split; [exact Hex | split; [intros Q; rewrite steps_one; apply Hst | split; [exact Hs |]]].
    apply (mrel_rdb addr m s _ (fun w => rdb_mkst s _ _ w) M).
  - (* Pj_r *)
    destruct Hops as (b & o1 & Hr & Hrng & Hal0). inversion Hl. subst l.
    destruct (sim_jr addr Hp ge f m rs s r sg b o1 S Hr Hrng Hal0) as (Hex & Hst & Hs).
    eexists _, m, _. split; [exact Hex | split; [intros Q; rewrite steps_one; apply Hst | split; [exact Hs |]]].
    apply (mrel_rdb addr m s _ (fun w => rdb_mkst s _ _ w) M).
  - (* Pjal_r *)
    destruct Hops as (b & o1 & Hr & Hrng & Hal0). inversion Hl. subst l.
    destruct (sim_jalr addr Hp ge f m rs s r sg bf o b o1 S HPC Hr Hrng Hal0 (H4 bf o HPC)) as (Hex & Hst & Hs).
    eexists _, m, _. split; [exact Hex | split; [intros Q; rewrite steps_one; apply Hst | split; [exact Hs |]]].
    eapply mrel_rdb; [|exact M]. intros w. rewrite rdb_mkst. apply rdb_setr. pose proof (rnum_small X1). unfold MB. lia.
  - (* Pbnew *)
    lazymatch goal with |- context [Pbnew ?x ?y ?z] => remember x as ra; remember y as rb; remember z as lbl end.
    destruct Hops as [[n1 H1] [n2 H2]].
    cbn in Hl. destruct (assoc ls lbl) as [tt|] eqn:Et; [|discriminate]. cbn [bind] in Hl. inversion Hl. subst l.
    destruct (assoc_label_pos _ _ _ 0 _ _ Hlay Et) as [qq Hq].
    pose proof (layout_label _ _ _ 0 _ _ Hlay Hq) as Ht. rewrite Et in Ht. inversion Ht. subst tt. clear Ht.
    pose proof (label_pos_gt _ _ _ _ Hq) as Hq0. pose proof (label_pos_le _ _ _ _ Hq) as Hq1.
    assert (HT: addr bf qq = iaddr a0 (fn_code f) (Z.to_nat (qq - 0))) by (rewrite (addr_bf f bf a0 symaddr qq ltac:(lia)); f_equal; f_equal; lia).
    assert (HT0 := Hrange (Z.to_nat (qq - 0))).
    assert (Hal: iaddr a0 (fn_code f) (Z.to_nat (qq - 0)) mod 4 = 0) by (apply iaddr_mod4; exact Ha0).
    destruct (sim_bne addr bf Hp ge f m rs s ra rb lbl qq o n1 n2 _ S HPC H1 H2 Hq ltac:(lia) HT HT0 (fun _ => Hal) (H4 bf o HPC))
      as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', m, s'. split; [exact Hex | split; [intros Q; rewrite steps_one; apply Hst | split; [exact Hs | eapply mrel_rdb; eassumption]]].
  - (* Pbltw *)
    lazymatch goal with |- context [Pbltw ?x ?y ?z] => remember x as ra; remember y as rb; remember z as lbl end.
    destruct Hops as [[n1 H1] [n2 H2]].
    cbn in Hl. destruct (assoc ls lbl) as [tt|] eqn:Et; [|discriminate]. cbn [bind] in Hl. inversion Hl. subst l.
    destruct (assoc_label_pos _ _ _ 0 _ _ Hlay Et) as [qq Hq].
    pose proof (layout_label _ _ _ 0 _ _ Hlay Hq) as Ht. rewrite Et in Ht. inversion Ht. subst tt. clear Ht.
    pose proof (label_pos_gt _ _ _ _ Hq) as Hq0. pose proof (label_pos_le _ _ _ _ Hq) as Hq1.
    assert (HT: addr bf qq = iaddr a0 (fn_code f) (Z.to_nat (qq - 0))) by (rewrite (addr_bf f bf a0 symaddr qq ltac:(lia)); f_equal; f_equal; lia).
    assert (HT0 := Hrange (Z.to_nat (qq - 0))).
    assert (Hal: iaddr a0 (fn_code f) (Z.to_nat (qq - 0)) mod 4 = 0) by (apply iaddr_mod4; exact Ha0).
    destruct (sim_blt addr bf Hp ge f m rs s ra rb lbl qq o n1 n2 _ S HPC H1 H2 Hq ltac:(lia) HT HT0 (fun _ => Hal) (H4 bf o HPC))
      as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', m, s'. split; [exact Hex | split; [intros Q; rewrite steps_one; apply Hst | split; [exact Hs | eapply mrel_rdb; eassumption]]].
  - (* Pbltuw *)
    lazymatch goal with |- context [Pbltuw ?x ?y ?z] => remember x as ra; remember y as rb; remember z as lbl end.
    destruct Hops as [[n1 H1] [n2 H2]].
    cbn in Hl. destruct (assoc ls lbl) as [tt|] eqn:Et; [|discriminate]. cbn [bind] in Hl. inversion Hl. subst l.
    destruct (assoc_label_pos _ _ _ 0 _ _ Hlay Et) as [qq Hq].
    pose proof (layout_label _ _ _ 0 _ _ Hlay Hq) as Ht. rewrite Et in Ht. inversion Ht. subst tt. clear Ht.
    pose proof (label_pos_gt _ _ _ _ Hq) as Hq0. pose proof (label_pos_le _ _ _ _ Hq) as Hq1.
    assert (HT: addr bf qq = iaddr a0 (fn_code f) (Z.to_nat (qq - 0))) by (rewrite (addr_bf f bf a0 symaddr qq ltac:(lia)); f_equal; f_equal; lia).
    assert (HT0 := Hrange (Z.to_nat (qq - 0))).
    assert (Hal: iaddr a0 (fn_code f) (Z.to_nat (qq - 0)) mod 4 = 0) by (apply iaddr_mod4; exact Ha0).
    destruct (sim_bltu addr bf Hp ge f m rs s ra rb lbl qq o n1 n2 _ S HPC H1 H2 Hq ltac:(lia) HT HT0 (fun _ => Hal) (H4 bf o HPC))
      as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', m, s'. split; [exact Hex | split; [intros Q; rewrite steps_one; apply Hst | split; [exact Hs | eapply mrel_rdb; eassumption]]].
  - (* Pbgew *)
    lazymatch goal with |- context [Pbgew ?x ?y ?z] => remember x as ra; remember y as rb; remember z as lbl end.
    destruct Hops as [[n1 H1] [n2 H2]].
    cbn in Hl. destruct (assoc ls lbl) as [tt|] eqn:Et; [|discriminate]. cbn [bind] in Hl. inversion Hl. subst l.
    destruct (assoc_label_pos _ _ _ 0 _ _ Hlay Et) as [qq Hq].
    pose proof (layout_label _ _ _ 0 _ _ Hlay Hq) as Ht. rewrite Et in Ht. inversion Ht. subst tt. clear Ht.
    pose proof (label_pos_gt _ _ _ _ Hq) as Hq0. pose proof (label_pos_le _ _ _ _ Hq) as Hq1.
    assert (HT: addr bf qq = iaddr a0 (fn_code f) (Z.to_nat (qq - 0))) by (rewrite (addr_bf f bf a0 symaddr qq ltac:(lia)); f_equal; f_equal; lia).
    assert (HT0 := Hrange (Z.to_nat (qq - 0))).
    assert (Hal: iaddr a0 (fn_code f) (Z.to_nat (qq - 0)) mod 4 = 0) by (apply iaddr_mod4; exact Ha0).
    destruct (sim_bge addr bf Hp ge f m rs s ra rb lbl qq o n1 n2 _ S HPC H1 H2 Hq ltac:(lia) HT HT0 (fun _ => Hal) (H4 bf o HPC))
      as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', m, s'. split; [exact Hex | split; [intros Q; rewrite steps_one; apply Hst | split; [exact Hs | eapply mrel_rdb; eassumption]]].
  - (* Pbgeuw *)
    lazymatch goal with |- context [Pbgeuw ?x ?y ?z] => remember x as ra; remember y as rb; remember z as lbl end.
    destruct Hops as [[n1 H1] [n2 H2]].
    cbn in Hl. destruct (assoc ls lbl) as [tt|] eqn:Et; [|discriminate]. cbn [bind] in Hl. inversion Hl. subst l.
    destruct (assoc_label_pos _ _ _ 0 _ _ Hlay Et) as [qq Hq].
    pose proof (layout_label _ _ _ 0 _ _ Hlay Hq) as Ht. rewrite Et in Ht. inversion Ht. subst tt. clear Ht.
    pose proof (label_pos_gt _ _ _ _ Hq) as Hq0. pose proof (label_pos_le _ _ _ _ Hq) as Hq1.
    assert (HT: addr bf qq = iaddr a0 (fn_code f) (Z.to_nat (qq - 0))) by (rewrite (addr_bf f bf a0 symaddr qq ltac:(lia)); f_equal; f_equal; lia).
    assert (HT0 := Hrange (Z.to_nat (qq - 0))).
    assert (Hal: iaddr a0 (fn_code f) (Z.to_nat (qq - 0)) mod 4 = 0) by (apply iaddr_mod4; exact Ha0).
    destruct (sim_bgeu addr bf Hp ge f m rs s ra rb lbl qq o n1 n2 _ S HPC H1 H2 Hq ltac:(lia) HT HT0 (fun _ => Hal) (H4 bf o HPC))
      as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', m, s'. split; [exact Hex | split; [intros Q; rewrite steps_one; apply Hst | split; [exact Hs | eapply mrel_rdb; eassumption]]].
Qed.

End Forms.
