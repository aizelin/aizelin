(** * Équivalence Sail / spécification : branchements conditionnels (cible alignée)

    Pour les six branchements ([BEQ], [BNE], [BLT], [BGE], [BLTU], [BGEU]), tout état Sail [st] et tout état [s]
    de la plateforme privilégiée avec [rel2 st s] (mêmes [x1]..[x31], même pc, même pc suivant) : si la cible d'un
    branchement pris est alignée sur 4 octets, [run (execute_BTYPE ...) st] réussit, [exec_free] rend une issue
    normale, et les états finaux sont encore en relation ([rel2]) : le pc suivant vaut la cible si le branchement est
    pris, il est inchangé sinon.  La cible mal alignée (trap) et le décodage des immédiats de branchement ne sont
    pas couverts ici.

    Axiomes : [functional_extensionality_dep] (celui d'[exec_free]). *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.FreeMonad.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailArith
  Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailJump Aizelin.Sail.SailSpecJump.
Import Defs.
Local Open Scope Z_scope.
Local Open Scope alu_scope.

Section EquivJump.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation sregs := (@sregs Mem Registers).
  Local Notation spc := (@spc Mem Registers).
  Local Notation snpc := (@snpc Mem Registers).
  Local Notation sgetr := (@sgetr Mem Registers).
  Local Notation rel := (@rel Mem Registers).

  (** Relation d'état étendue au pc suivant. *)
  Definition rel2 (st: sstate) (s: MPrivMachine) : Prop := rel st s /\ st nextPC = to_mw (snpc s).

  (** La condition de chaque branchement, côté spécification. *)
  Definition spec_bcond (op: bop) (x y: W) : bool :=
    match op with
    | BEQ => Zmod.eqb x y | BNE => negb (Zmod.eqb x y)
    | BLT => Z.ltb (Zmod.signed x) (Zmod.signed y) | BGE => negb (Z.ltb (Zmod.signed x) (Zmod.signed y))
    | BLTU => Z.ltb (Zmod.unsigned x) (Zmod.unsigned y) | BGEU => negb (Z.ltb (Zmod.unsigned x) (Zmod.unsigned y))
    end.

  Lemma eq_vec_uint (a b: mword 32) : eq_vec a b = Z.eqb (uint a) (uint b).
  Proof.
    destruct (Z.eqb_spec (uint a) (uint b)) as [H|H].
    - apply eq_vec_true_iff. apply mw_ext. exact H.
    - destruct (eq_vec a b) eqn:E; [|reflexivity]. apply eq_vec_true_iff in E. subst. contradiction.
  Qed.

  Lemma eqb_unsigned (x y: W) : Zmod.eqb x y = Z.eqb (Zmod.unsigned x) (Zmod.unsigned y).
  Proof.
    destruct (Z.eqb_spec (Zmod.unsigned x) (Zmod.unsigned y)) as [H|H].
    - apply Zmod.eqb_eq. apply Zmod.unsigned_inj. exact H.
    - destruct (Zmod.eqb x y) eqn:E; [|reflexivity]. apply Zmod.eqb_eq in E. subst. contradiction.
  Qed.

  Lemma geb_negb_ltb a b : Z.geb a b = negb (Z.ltb a b).
  Proof. unfold Z.geb, Z.ltb. destruct (Z.compare a b); reflexivity. Qed.

  Lemma bridge_bop op x y : sail_bop op (to_mw x) (to_mw y) = spec_bcond op x y.
  Proof.
    destruct op; cbn [sail_bop spec_bcond].
    - rewrite eq_vec_uint, eqb_unsigned, !uint_to_mw. reflexivity.
    - unfold neq_vec. rewrite eq_vec_uint, eqb_unsigned, !uint_to_mw. reflexivity.
    - unfold zopz0zI_s. rewrite !sint_to_mw. reflexivity.
    - unfold zopz0zKzJ_s. rewrite !sint_to_mw. apply geb_negb_ltb.
    - unfold zopz0zI_u. rewrite !uint_to_mw. reflexivity.
    - unfold zopz0zKzJ_u. rewrite !uint_to_mw. apply geb_negb_ltb.
  Qed.

  Definition spec_btype (op: bop) (r1 r2 off: Z) : Instruction :=
    IInstruction match op with
    | BEQ => Beq r1 r2 off | BNE => Bne r1 r2 off | BLT => Blt r1 r2 off
    | BGE => Bge r1 r2 off | BLTU => Bltu r1 r2 off | BGEU => Bgeu r1 r2 off
    end.

  Lemma exec_btype op r1 r2 off (s: MPrivMachine) :
    (spec_bcond op (sgetr s r1) (sgetr s r2) = true ->
     (remu (spc s + fromImm off) (ZToReg 4) /= ZToReg 0) = false) ->
    exists s', exec_free (Execute.execute (spec_btype op r1 r2 off)) s = ONormal tt s'
      /\ sregs s' = sregs s /\ spc s' = spc s
      /\ snpc s' = (if spec_bcond op (sgetr s r1) (sgetr s r2) then spc s + fromImm off else snpc s).
  Proof.
    intros H. destruct op; cbn [spec_btype].
    - exact (exec_branch r1 r2 off reg_eqb s H).
    - exact (exec_branch r1 r2 off (fun x y => x /= y) s H).
    - exact (exec_branch r1 r2 off (fun x y => x < y) s H).
    - exact (exec_branch r1 r2 off (fun x y => x >= y) s H).
    - exact (exec_branch r1 r2 off ltu s H).
    - exact (exec_branch r1 r2 off (fun x y => negb (ltu x y)) s H).
  Qed.

  Lemma xreg_ne_nextPC i : 1 <= i < 32 -> R_bitvector_32 (xreg i) <> R_bitvector_32 nextPC.
  Proof. intros H. assert (H': 0 <= i < 32) by lia. cases32 i H'; discriminate. Qed.

  (** Alignement : [remu t 4 /= 0] est faux exactement quand [t] vaut 0 modulo 4. *)
  Lemma align_spec (t: W) : (remu t (ZToReg 4) /= ZToReg 0) = false <-> Zmod.unsigned t mod 4 = 0.
  Proof.
    cbn. rewrite Bool.negb_false_iff, eqb_unsigned, Z.eqb_eq, Zmod.unsigned_umod.
    assert (E4: Zmod.unsigned (4 : W) = 4) by (vm_compute; reflexivity).
    assert (E0: Zmod.unsigned (Zmod.of_Z (2 ^ 32) 0) = 0) by (vm_compute; reflexivity).
    rewrite E4, E0. tauto.
  Qed.

  Theorem equiv_BTYPE st s imm rs2 rs1 op : rel2 st s ->
    (sail_bop op (sget st (ridx rs1)) (sget st (ridx rs2)) = true ->
     uint (add_vec (st PC) (sign_extend' 32 imm)) mod 4 = 0) ->
    exists st' s', run (execute_BTYPE imm rs2 rs1 op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (spec_btype op (ridx rs1) (ridx rs2) (sint imm))) s = ONormal tt s' /\ rel2 st' s'.
  Proof.
    intros [Hrel Hn] Hal. rewrite run_BTYPE by exact Hal.
    pose proof (sget_rel st s Hrel _ (ridx_range rs1)) as G1.
    pose proof (sget_rel st s Hrel _ (ridx_range rs2)) as G2.
    destruct Hrel as [Hr Hp].
    assert (Ht: add_vec (st PC) (sign_extend' 32 imm) = to_mw (Zmod.add (spc s) (Zmod.of_Z (2 ^ 32) (sint imm)))).
    { rewrite Hp, br_ext, br_add. reflexivity. }
    assert (Hc: sail_bop op (sget st (ridx rs1)) (sget st (ridx rs2)) = spec_bcond op (sgetr s (ridx rs1)) (sgetr s (ridx rs2))).
    { rewrite G1, G2. apply bridge_bop. }
    rewrite Hc in Hal |- *. rewrite Ht in Hal |- *.
    set (tgt := Zmod.add (spc s) (Zmod.of_Z (2 ^ 32) (sint imm))) in *.
    destruct (exec_btype op (ridx rs1) (ridx rs2) (sint imm) s) as (s1 & E1 & R1 & P1 & N1).
    { intros Hb. apply align_spec. specialize (Hal Hb). rewrite uint_to_mw in Hal. exact Hal. }
    exists (if spec_bcond op (sgetr s (ridx rs1)) (sgetr s (ridx rs2)) then supd st nextPC (to_mw tgt) else st), s1.
    split; [reflexivity|]. split; [exact E1|].
    destruct (spec_bcond op (sgetr s (ridx rs1)) (sgetr s (ridx rs2))).
    - cbv beta iota in N1. unfold rel2, rel. repeat split.
      + intros i Hi. rewrite supd_other by (apply not_eq_sym; apply xreg_ne_nextPC; lia). rewrite Hr by lia.
        unfold sgetr. rewrite R1. reflexivity.
      + rewrite supd_other by discriminate. rewrite Hp. unfold spc in *. rewrite P1. reflexivity.
      + rewrite supd_same. unfold snpc in *. rewrite N1. reflexivity.
    - cbv beta iota in N1. unfold rel2, rel. repeat split.
      + intros i Hi. rewrite Hr by lia. unfold sgetr. rewrite R1. reflexivity.
      + rewrite Hp. unfold spc in *. rewrite P1. reflexivity.
      + rewrite Hn. unfold snpc in *. rewrite N1. reflexivity.
  Qed.
End EquivJump.

Print Assumptions equiv_BTYPE.
