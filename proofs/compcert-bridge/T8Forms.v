(** * T8 : sauts par registre et par symbole ([jr], [jalr], [tail]) contre riscv-coq.

    Les formes de calcul, les décalages et les branchements conditionnels sont démontrés dans T8Link.v ([sim_instr]).  Ce
    fichier ajoute les trois sauts ([Pj_r], [Pjal_r], [Pj_s]) et constate que [Pfence] est bloquée dans [Asm.v]
    ([exec_fence_stuck]).  [sim_instr_forms] est l'analogue de [sim_instr_all] pour ces formes. *)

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

Definition ops_forms (ge: genv) (addr: block -> Z -> Z) (symtab: list (positive * Z)) (rs: regset) (ins: instruction) : Prop :=
  match ins with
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
Qed.

End Forms.
