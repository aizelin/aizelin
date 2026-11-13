(** * Équivalence Sail / spécification : [JAL] et [JALR] (cible alignée)

    Pour tout état Sail [st] et tout état [s] de la plateforme privilégiée avec [rel2 st s] et [snpc s = spc s + 4]
    (le pc suivant vaut le pc plus 4 au début d'une instruction, comme le fetch le pose) : si la cible est alignée
    sur 4 octets, [run (execute_JAL ...) st] (resp. [execute_JALR]) réussit, [exec_free] rend une issue normale, et
    les états finaux sont en relation ([rel2]) : [rd] reçoit l'ancien pc suivant (le pc plus 4), le pc suivant vaut
    la cible.  Pour [JALR], la cible a son bit 0 mis à zéro de part et d'autre ([jalr_bridge]).  La cible mal
    alignée (trap) et le décodage des immédiats ne sont pas couverts ici.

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
  Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailJump Aizelin.Sail.SailSpecJump
  Aizelin.Sail.SailSpecJump2 Aizelin.Sail.SailEquivJump Aizelin.Sail.SailJalrBits.
Import Defs.
Local Open Scope Z_scope.
Local Open Scope alu_scope.

Section EquivJump2.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation sregs := (@sregs Mem Registers).
  Local Notation spc := (@spc Mem Registers).
  Local Notation snpc := (@snpc Mem Registers).
  Local Notation sgetr := (@sgetr Mem Registers).
  Local Notation upd_regs := (@upd_regs Mem Registers).
  Local Notation rel := (@rel Mem Registers).
  Local Notation rel2 := (@rel2 Mem Registers).

  Lemma rel_supd_nextPC st s v : rel st s -> rel (supd st nextPC v) s.
  Proof.
    intros [Hr Hp]. split.
    - intros i Hi. rewrite supd_other by (apply not_eq_sym; apply xreg_ne_nextPC; lia). apply Hr. exact Hi.
    - rewrite supd_other by discriminate. exact Hp.
  Qed.

  Lemma sset_nextPC st n v : 0 <= n < 32 -> sset st n v nextPC = st nextPC.
  Proof.
    intros Hn. unfold sset. destruct (Z.eqb_spec n 0) as [->|Hn0]; [reflexivity|].
    apply supd_other. intro Hc. injection Hc as Hc. exact (xreg_ne_nextPC n ltac:(lia) (f_equal R_bitvector_32 Hc)).
  Qed.

  Lemma rel_congr st (s1 s2: MPrivMachine) : rel st s1 -> sregs s1 = sregs s2 -> spc s1 = spc s2 -> rel st s2.
  Proof.
    intros [Hr Hp] R P. split.
    - intros i Hi. rewrite Hr by exact Hi. unfold sgetr. rewrite R. reflexivity.
    - rewrite Hp. rewrite P. reflexivity.
  Qed.

  Theorem equiv_JAL st s imm rd : rel2 st s -> snpc s = spc s + ZToReg 4 ->
    uint (add_vec (st PC) (sign_extend' 32 imm)) mod 4 = 0 ->
    exists st' s', run (execute_JAL imm rd) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (IInstruction (Jal (ridx rd) (sint imm)))) s = ONormal tt s' /\ rel2 st' s'.
  Proof.
    intros [Hrel Hn] Hinv Hal. rewrite run_JAL by exact Hal.
    pose proof Hrel as Hrel0. destruct Hrel0 as [Hr Hp].
    assert (Ht: add_vec (st PC) (sign_extend' 32 imm) = to_mw (Zmod.add (spc s) (Zmod.of_Z (2 ^ 32) (sint imm)))).
    { rewrite Hp, br_ext, br_add. reflexivity. }
    rewrite Ht in Hal |- *. rewrite uint_to_mw in Hal.
    destruct (exec_jal (ridx rd) (sint imm) s) as (s1 & E1 & R1 & P1 & N1).
    { apply align_spec. exact Hal. }
    exists (sset (supd st nextPC (to_mw (Zmod.add (spc s) (Zmod.of_Z (2 ^ 32) (sint imm))))) (ridx rd) (st nextPC)), s1.
    split; [reflexivity|]. split; [exact E1|].
    unfold rel2. split.
    - refine (rel_congr _ (upd_regs s (ridx rd) (spc s + ZToReg 4)) s1 _ _ _).
      + apply rel_upd; [apply rel_supd_nextPC; exact Hrel | apply ridx_range | rewrite Hn, Hinv; reflexivity].
      + symmetry. exact R1.
      + rewrite spc_upd. symmetry. exact P1.
    - rewrite sset_nextPC by apply ridx_range. rewrite supd_same. unfold snpc in *. rewrite N1. reflexivity.
  Qed.

  Lemma lnot1 : Zmod.unsigned (lnot (ZToReg 1) : W) = 4294967294.
  Proof. vm_compute. reflexivity. Qed.

  Lemma jalr_bridge (x: W) (imm: mword 12) :
    jalr_target (to_mw x) imm = to_mw (and (Zmod.add x (Zmod.of_Z (2 ^ 32) (sint imm))) (lnot (ZToReg 1))).
  Proof.
    apply mw_ext. unfold jalr_target. rewrite uint_update0. rewrite br_ext, br_add. rewrite uint_to_mw.
    pose proof (Zmod.unsigned_range (Zmod.add x (Zmod.of_Z (2 ^ 32) (sint imm)))) as R. cbn in R.
    rewrite shift_land by lia.
    rewrite uint_to_mw.
    assert (Eand: forall a b : W, and a b = Zmod.and a b) by (intros; reflexivity). rewrite Eand.
    rewrite Zmod.unsigned_and_small by (vm_compute; intro; discriminate).
    rewrite lnot1. reflexivity.
  Qed.

  Theorem equiv_JALR st s imm rs1 rd : rel2 st s -> snpc s = spc s + ZToReg 4 ->
    uint (jalr_target (sget st (ridx rs1)) imm) mod 4 = 0 ->
    exists st' s', run (execute_JALR imm rs1 rd) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (IInstruction (Jalr (ridx rd) (ridx rs1) (sint imm)))) s = ONormal tt s' /\ rel2 st' s'.
  Proof.
    intros [Hrel Hn] Hinv Hal. rewrite run_JALR by exact Hal.
    pose proof (sget_rel st s Hrel _ (ridx_range rs1)) as G1.
    rewrite G1, jalr_bridge in Hal |- *. rewrite uint_to_mw in Hal.
    destruct (exec_jalr (ridx rd) (ridx rs1) (sint imm) s) as (s1 & E1 & R1 & P1 & N1).
    { apply align_spec. exact Hal. }
    eexists _, s1. split; [reflexivity|]. split; [exact E1|].
    unfold rel2. split.
    - refine (rel_congr _ (upd_regs s (ridx rd) (spc s + ZToReg 4)) s1 _ _ _).
      + apply rel_upd; [apply rel_supd_nextPC; exact Hrel | apply ridx_range | rewrite Hn, Hinv; reflexivity].
      + symmetry. exact R1.
      + rewrite spc_upd. symmetry. exact P1.
    - rewrite sset_nextPC by apply ridx_range. rewrite supd_same. unfold snpc, sgetr in *. rewrite N1. reflexivity.
  Qed.
End EquivJump2.

Print Assumptions equiv_JAL.
Print Assumptions equiv_JALR.
