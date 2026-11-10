(** * T8 : simulation par instruction, formes entières sans mémoire ni compteur de programme.

    Pour [Pmv], [Paddiw], [Paddw], [Pluiw] et [Pslliw] (les formes de registres des deux programmes), un pas de
    [Asm.exec_instr] de CompCert sur des registres contenant des [Vint] et l'exécution, par riscv-coq, de l'instruction
    que [expand] (T8Validate.v) leur associe donnent des registres en relation ([rel] : le registre de CompCert qui
    contient [Vint n] correspond au mot [ZToReg (Int.unsigned n)] de riscv-coq).

    CE QUE C'EST : [ExecuteI.execute], le même programme monadique que celui du dépôt, interprété par [run] sur une machine
    réduite aux registres et au pc ([ia] ; toute autre primitive y est fausse).  La relation ne parle ni de [PC], ni de
    la mémoire, ni des valeurs autres que [Vint] (une valeur indéfinie côté CompCert n'est pas couverte).
    CE QUE CE N'EST PAS : l'interprétation de MinimalMMIO / PrivPlatform utilisée par KHw (les actions de registres y
    sont celles de [ia], vérifié par lecture, pas par un lemme) ; [lbu], [sw] (mémoire à blocs), [beq], [jal], [auipc]
    (compteur de programme comme valeur de bloc), [ecall] (appel externe) : non simulés, c'est le reste de T8. *)
From Coq Require Import ZArith List Lia.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import t8.T8Validate.
Require Import compcert.lib.Coqlib compcert.lib.Integers compcert.common.Values compcert.riscV.Asm.
Import ListNotations.
Local Open Scope Z_scope.

Notation W := (bits 32).
Notation M := (free.free (@riscv_primitive 32 _) (@primitive_result 32 _)).

(** Machine minimale : registres et pc seulement ; tout autre primitif (mémoire, CSR…) est impossible ici. *)
Record st := mkst { regs : Z -> W; pc : W }.

Definition setr (s: st) (r: Z) (v: W) : st :=
  if r =? 0 then s else mkst (fun x => if x =? r then v else regs s x) (pc s).

Definition getr (s: st) (r: Z) : W := if r =? 0 then (ZToReg 0 : W) else regs s r.

Definition ia (a: @riscv_primitive 32 _) : st -> (@primitive_result 32 _ a -> st -> Prop) -> Prop :=
  match a as a0 return st -> (@primitive_result 32 _ a0 -> st -> Prop) -> Prop with
  | GetRegister r => fun s P => P (getr s r) s
  | SetRegister r v => fun s P => P tt (setr s r v)
  | GetPC => fun s P => P (pc s) s
  | SetPC v => fun s P => P tt (mkst (regs s) v)
  | _ => fun _ _ => False
  end.

Definition run {T} (m: M T) (s: st) (P: T -> st -> Prop) : Prop := free.interp ia m s P.

Lemma run_addi rd rs imm s P :
  run (@ExecuteI.execute M W _ _ _ _ (Addi rd rs imm)) s P =
  P tt (setr s rd (Utility.add (getr s rs) (ZToReg imm))).
Proof. reflexivity. Qed.

(** * Relation d'états : les registres entiers de CompCert (valeurs [Vint]) contre ceux de riscv-coq *)

Definition M32 : Z := 4294967296.

Lemma zreg_inj (x y: Z) : x mod M32 = y mod M32 -> (ZToReg x : W) = ZToReg y.
Proof. intros H. change (ZToReg x) with (Zmod.of_Z (2^32) x). change (ZToReg y) with (Zmod.of_Z (2^32) y).
  apply Zmod.of_Z_inj. exact H. Qed.

Lemma rnum_inj r1 r2 : rnum r1 = rnum r2 -> r1 = r2.
Proof. destruct r1, r2; simpl; intros; try reflexivity; discriminate. Qed.

Lemma rnum_pos r : rnum r =? 0 = false.
Proof. destruct r; reflexivity. Qed.

(** Un registre de CompCert qui contient [Vint n] correspond au mot [n] de riscv-coq. *)
Definition rel (rs: regset) (s: st) : Prop :=
  forall r n, rs (IR r) = Vint n -> getr s (rnum r) = ZToReg (Int.unsigned n).

Lemma rel_get0 rs s (R: rel rs s) r0 n : rs##r0 = Vint n -> getr s (r0num r0) = ZToReg (Int.unsigned n).
Proof. destruct r0; simpl.
  - intros H. inversion H. subst. reflexivity.
  - apply R. Qed.

Lemma setr_eq s r v : setr s (rnum r) v = mkst (fun x => if x =? rnum r then v else regs s x) (pc s).
Proof. unfold setr. rewrite rnum_pos. reflexivity. Qed.

Lemma setr_get_same s r v : getr (setr s (rnum r) v) (rnum r) = v.
Proof. rewrite setr_eq. unfold getr. simpl. rewrite rnum_pos. rewrite Z.eqb_refl. reflexivity. Qed.

Lemma setr_get_other s r r' v : r <> r' -> getr (setr s (rnum r) v) (rnum r') = getr s (rnum r').
Proof. intros N. rewrite setr_eq. unfold getr. simpl. rewrite rnum_pos.
  destruct (rnum r' =? rnum r) eqn:E2; [apply Z.eqb_eq in E2; apply rnum_inj in E2; congruence | reflexivity]. Qed.
(** Une écriture de [Vint m] dans [rd] côté CompCert et du mot [m] dans [rd] côté riscv-coq conserve la relation. *)
Lemma rel_set rs s rd m (R: rel rs s) v :
  v = ZToReg (Int.unsigned m) ->
  rel (rs#(IR rd) <- (Vint m)) (setr s (rnum rd) v).
Proof.
  intros -> r n H. destruct (ireg_eq r rd).
  - subst. rewrite Pregmap.gss in H. inversion H. subst. apply setr_get_same.
  - rewrite Pregmap.gso in H by congruence. rewrite setr_get_other by congruence. apply R. exact H.
Qed.

(** * Simulation : [Paddiw] contre [Addi] *)

Lemma sim_addi ge f m rs s rd rs1 imm n P (R: rel rs s) (H: rs##rs1 = Vint n) :
  exists rs', exec_instr ge f (Paddiw rd rs1 imm) rs m = Next rs' m /\
  (run (@ExecuteI.execute M W _ _ _ _ (Addi (rnum rd) (r0num rs1) (Int.signed imm))) s P =
   P tt (setr s (rnum rd) (ZToReg (Int.unsigned (Int.add n imm))))) /\
  rel (rs#(IR rd) <- (Vint (Int.add n imm))) (setr s (rnum rd) (ZToReg (Int.unsigned (Int.add n imm)))).
Proof.
  eexists. split; [|split].
  - simpl. rewrite H. simpl. reflexivity.
  - rewrite run_addi. rewrite (rel_get0 rs s R rs1 n H). f_equal. f_equal.
    unfold Utility.add. simpl. 
    change (Zmod.add (ZToReg (Int.unsigned n)) (ZToReg (Int.signed imm))) with (Zmod.add (Zmod.of_Z (2^32) (Int.unsigned n)) (Zmod.of_Z (2^32) (Int.signed imm))).
    rewrite <- Zmod.of_Z_add. change (ZToReg _) with (Zmod.of_Z (2^32) (Int.unsigned (Int.add n imm))).
    apply Zmod.of_Z_inj. 
    apply Zbits.eqmod_mod_eq; [reflexivity|].
    change (Z.pow_pos 2 32) with Int.modulus.
    rewrite Int.add_unsigned.
    eapply Int.eqm_trans; [apply Int.eqm_add; [apply Int.eqm_refl | apply Int.eqm_signed_unsigned]|].
    apply Int.eqm_unsigned_repr.  - apply rel_set; [exact R|reflexivity].
Qed.
(** * [Pmv] contre [Addi rd, rs, 0] *)

Lemma run_add rd rs1 rs2 s P :
  run (@ExecuteI.execute M W _ _ _ _ (Decode.Add rd rs1 rs2)) s P =
  P tt (setr s rd (Utility.add (getr s rs1) (getr s rs2))).
Proof. reflexivity. Qed.

Lemma sim_mv ge f m rs s rd rs1 n P (R: rel rs s) (H: rs (IR rs1) = Vint n) :
  exists rs', exec_instr ge f (Pmv rd rs1) rs m = Next rs' m /\
  (run (@ExecuteI.execute M W _ _ _ _ (Addi (rnum rd) (rnum rs1) 0)) s P =
   P tt (setr s (rnum rd) (ZToReg (Int.unsigned n)))) /\
  rel (rs#(IR rd) <- (Vint n)) (setr s (rnum rd) (ZToReg (Int.unsigned n))).
Proof.
  eexists. split; [|split].
  - simpl. rewrite H. reflexivity.
  - rewrite run_addi. rewrite (R rs1 n H). f_equal. f_equal.
    unfold Utility.add. simpl.
    change (ZToReg 0) with (Zmod.of_Z (2^32) 0). rewrite <- Zmod.of_Z_add.
    apply Zmod.of_Z_inj. rewrite Z.add_0_r. reflexivity.
  - apply rel_set; [exact R|reflexivity].
Qed.

(** * [Paddw] contre [Add] *)

Lemma sim_add ge f m rs s rd rs1 rs2 n1 n2 P (R: rel rs s) (H1: rs##rs1 = Vint n1) (H2: rs##rs2 = Vint n2) :
  exists rs', exec_instr ge f (Paddw rd rs1 rs2) rs m = Next rs' m /\
  (run (@ExecuteI.execute M W _ _ _ _ (Decode.Add (rnum rd) (r0num rs1) (r0num rs2))) s P =
   P tt (setr s (rnum rd) (ZToReg (Int.unsigned (Int.add n1 n2))))) /\
  rel (rs#(IR rd) <- (Vint (Int.add n1 n2))) (setr s (rnum rd) (ZToReg (Int.unsigned (Int.add n1 n2)))).
Proof.
  eexists. split; [|split].
  - simpl. rewrite H1, H2. simpl. reflexivity.
  - rewrite run_add. rewrite (rel_get0 rs s R rs1 n1 H1), (rel_get0 rs s R rs2 n2 H2). f_equal. f_equal.
    unfold Utility.add. simpl.
    change (ZToReg (Int.unsigned n1)) with (Zmod.of_Z (2^32) (Int.unsigned n1)).
    change (ZToReg (Int.unsigned n2)) with (Zmod.of_Z (2^32) (Int.unsigned n2)).
    rewrite <- Zmod.of_Z_add. change (ZToReg _) with (Zmod.of_Z (2^32) (Int.unsigned (Int.add n1 n2))).
    apply Zmod.of_Z_inj. apply Zbits.eqmod_mod_eq; [reflexivity|].
    change (Z.pow_pos 2 32) with Int.modulus. rewrite Int.add_unsigned. apply Int.eqm_unsigned_repr.
  - apply rel_set; [exact R|reflexivity].
Qed.

(** * [Pluiw] contre [Lui] : [imm'] est la valeur déjà décalée que [expand] produit. *)

Lemma sim_lui ge f m rs s rd imm imm' P (R: rel rs s)
  (Himm: (Int.unsigned imm * 4096) mod M32 = imm' mod M32) :
  exists rs', exec_instr ge f (Pluiw rd imm) rs m = Next rs' m /\
  (run (@ExecuteI.execute M W _ _ _ _ (Lui (rnum rd) imm')) s P =
   P tt (setr s (rnum rd) (ZToReg (Int.unsigned (Int.shl imm (Int.repr 12)))))) /\
  rel (rs#(IR rd) <- (Vint (Int.shl imm (Int.repr 12)))) (setr s (rnum rd) (ZToReg (Int.unsigned (Int.shl imm (Int.repr 12))))).
Proof.
  eexists. split; [|split].
  - simpl. reflexivity.
  - cbn [run]. change (run (@ExecuteI.execute M W _ _ _ _ (Lui (rnum rd) imm')) s P) with (P tt (setr s (rnum rd) (ZToReg imm'))).
    f_equal. f_equal. apply zreg_inj. 
    unfold Int.shl. rewrite Int.unsigned_repr_eq. 
    assert (Int.unsigned (Int.repr 12) = 12) by reflexivity. rewrite H.
    rewrite Z.shiftl_mul_pow2 by lia. change (2^12) with 4096.
    change Int.modulus with M32. rewrite Z.mod_mod by (unfold M32; lia). symmetry; exact Himm.
  - apply rel_set; [exact R|reflexivity].
Qed.
(** * [Pslliw] contre [Slli] (décalage dans [0, 32)) *)

Lemma sim_slli ge f m rs s rd rs1 imm n P (R: rel rs s) (H: rs##rs1 = Vint n) (Hlt: Int.ltu imm Int.iwordsize = true) :
  exists rs', exec_instr ge f (Pslliw rd rs1 imm) rs m = Next rs' m /\
  (run (@ExecuteI.execute M W _ _ _ _ (Slli (rnum rd) (r0num rs1) (Int.unsigned imm))) s P =
   P tt (setr s (rnum rd) (ZToReg (Int.unsigned (Int.shl n imm))))) /\
  rel (rs#(IR rd) <- (Vint (Int.shl n imm))) (setr s (rnum rd) (ZToReg (Int.unsigned (Int.shl n imm)))).
Proof.
  eexists. split; [|split].
  - simpl. rewrite H. simpl. rewrite Hlt. reflexivity.
  - cbn [run].
    change (run (@ExecuteI.execute M W _ _ _ _ (Slli (rnum rd) (r0num rs1) (Int.unsigned imm))) s P)
      with (P tt (setr s (rnum rd) (@Utility.sll W _ (getr s (r0num rs1)) (Int.unsigned imm)))).
    rewrite (rel_get0 rs s R rs1 n H). f_equal. f_equal.
    unfold Utility.sll. simpl. unfold Zmod.slu.
    change (ZToReg (Int.unsigned n)) with (Zmod.of_Z (2^32) (Int.unsigned n)).
    change (ZToReg _) with (Zmod.of_Z (2^32) (Int.unsigned (Int.shl n imm))).
    apply Zmod.of_Z_inj. unfold Int.shl. rewrite Int.unsigned_repr_eq.
    rewrite Zmod.unsigned_of_Z. change Int.modulus with (2^32).
    pose proof (Int.unsigned_range imm) as Hr.
    rewrite Z.mod_mod by lia. rewrite !Z.shiftl_mul_pow2 by lia. rewrite Z.mul_mod_idemp_l by lia. reflexivity.
  - apply rel_set; [exact R|reflexivity].
Qed.
(** * Lien avec [expand] (T8Validate.v) : les instructions riscv-coq simulées sont celles que le validateur attend *)

Lemma expand_addi e pc rd rs imm :
  expand e pc (Paddiw rd rs imm) = Some [IInstruction (Addi (rnum rd) (r0num rs) (Int.signed imm))].
Proof. reflexivity. Qed.

Lemma expand_mv e pc rd rs : expand e pc (Pmv rd rs) = Some [IInstruction (Addi (rnum rd) (rnum rs) 0)].
Proof. reflexivity. Qed.

Lemma expand_add e pc rd rs1 rs2 :
  expand e pc (Paddw rd rs1 rs2) = Some [IInstruction (Decode.Add (rnum rd) (r0num rs1) (r0num rs2))].
Proof. reflexivity. Qed.

Lemma expand_slli e pc rd rs imm :
  expand e pc (Pslliw rd rs imm) = Some [IInstruction (Slli (rnum rd) (r0num rs) (Int.unsigned imm))].
Proof. reflexivity. Qed.

Lemma s32_mod n : (T8Validate.s32 n) mod M32 = n mod M32.
Proof.
  unfold T8Validate.s32. destruct (n mod 4294967296 >=? 2147483648) eqn:E.
  - replace (n mod 4294967296 - 4294967296) with (n mod 4294967296 + (-1) * 4294967296) by lia.
    unfold M32. rewrite Z.mod_add by lia. rewrite Z.mod_mod by lia. reflexivity.
  - unfold M32. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma expand_lui e pc rd imm :
  expand e pc (Pluiw rd imm) = Some [IInstruction (Lui (rnum rd) (T8Validate.s32 (Int.unsigned imm * 4096)))]
  /\ (Int.unsigned imm * 4096) mod M32 = (T8Validate.s32 (Int.unsigned imm * 4096)) mod M32.
Proof. split; [reflexivity | symmetry; apply s32_mod]. Qed.