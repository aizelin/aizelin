(** * T8 : le premier segment du consommateur côté simulation, avec ses listes explicites

    Pendant de [T8FirstSeg] pour le consommateur : [cons_first_seg] donne, pour tout état réduit [s] avec [Rz s], [srel rs0 s] et
    [mrel m0 s] (l'état après le crt0 du consommateur), la liste EXPLICITE de 7 segments (les développements des 6 premières
    instructions de [main] jusqu'au [jal sys_recv], puis le segment [recv_code] de [sys_recv]) et la chaîne [stepsSegsCZ] ; la valeur
    rendue [nn] par [sys_recv] est quelconque.  [cons_ecall_sim_from_reset] : l'état à l'[ecall] est
    [s' = fold_left redS cons11 s] ([cons11] : crt0 (3), préfixe (4), [addi a0], [jal], [addi a1 -1], [addi a7 2]) et le
    contrat [ecall_contract_at] en [s'] mène, par [addi a0, a1, 0] et [jalr], à l'état de CompCert après l'appel. *)
From Coq Require Import ZArith List Lia Bool.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8Step t8.T8Run2 t8.T8Kernel t8.T8Rz t8.T8ExtConf t8.T8RzRun2 t8.T8RzRun3.
Require Import t8.T8StepsRed t8.T8SegI t8.T8LinkCrt0 t8.T8LinkSegMain6 t8.T8LinkSegMain9 t8.T8LinkSegRz.
Require Import t8.T8Consumer t8.T8Cons t8.T8LinkStart2.
Require Import compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Memory compcert.common.Globalenvs compcert.riscV.Asm.
Import ListNotations.
Local Open Scope Z_scope.

Definition cons11 : list InstructionI :=
  [Auipc 2 20480; Addi 2 2 0; Jal 1 16;
   Addi 30 2 0; Addi 2 2 (-16); Sw 2 30 0; Sw 2 1 4;
   Addi 10 0 1; Jal 1 48; Addi 11 0 (-1); Addi 17 0 2].

Definition LIca : list (list InstructionI) :=
  [[Addi 30 2 0; Addi 2 2 (-16); Sw 2 30 0]; [Sw 2 1 4]; []; []; [Addi 10 0 1]].

Definition LIc : list (list InstructionI) := LIca ++ [[Jal 1 48]].

Definition crt0c : list InstructionI := [Auipc 2 20480; Addi 2 2 0; Jal 1 16].

Lemma rf_adc : rf (Addi 2 2 0). Proof. cbn. split; lia. Qed.
Lemma rf_auc : rf (Auipc 2 20480). Proof. cbn. lia. Qed.

Lemma ok_crt0c s : pc s = ZToReg 12288 -> ok_redS crt0c s.
Proof.
  intros Hpc. cbn [crt0c ok_redS okI]. split; [exact I|]. split; [exact I|]. split; [|exact I].
  cbn [redS fold_left].
  assert (E : pc (red (Addi 2 2 0) (red (Auipc 2 20480) s)) = ZToReg (12288 + 4 + 4)).
  { exact (red_pc (Addi 2 2 0) _ _ rf_adc (red_pc (Auipc 2 20480) _ _ rf_auc Hpc)). }
  rewrite E, zadd_zreg, unsigned_zreg. vm_compute. reflexivity.
Qed.

Lemma pc_crt0c s : pc s = ZToReg 12288 -> pc (fredS crt0c s) = ZToReg 0x3018.
Proof.
  intros Hpc. unfold fredS, crt0c. cbn [fold_left redS jalst pc].
  assert (E : pc (red (Addi 2 2 0) (red (Auipc 2 20480) s)) = ZToReg (12288 + 4 + 4)).
  { exact (red_pc (Addi 2 2 0) _ _ rf_adc (red_pc (Auipc 2 20480) _ _ rf_auc Hpc)). }
  rewrite E, zadd_zreg. reflexivity.
Qed.

Lemma Rz_crt0c s : Rz s -> Rz (fredS crt0c s).
Proof.
  intros Hz. unfold fredS, crt0c. cbn [fold_left redS jalst].
  apply Rz_mkst. apply Rz_setr; [lia|].
  exact (Rz_red (Addi 2 2 0) _ rf_adc (Rz_red (Auipc 2 20480) _ rf_auc Hz)).
Qed.

Lemma okL_LIc s : pc s = ZToReg 0x3018 -> okL LIc s.
Proof.
  intros Hpc. unfold LIc. apply okL_app. split.
  - unfold LIca. cbn [okL]. repeat (split; [apply ok_nj; intros i Hi; cbn [In] in Hi; repeat (destruct Hi as [<-|Hi]; [exact I|]); contradiction|]). exact I.
  - cbn [okL]. split; [|exact I]. cbn [ok_redS]. split; [|exact I].
    cbn [okI].
    assert (Hp : pc (fredS (concat LIca) s) = ZToReg (0x3018 + 4 * Z.of_nat (length (concat LIca)))).
    { apply pc_fold_redS; [|exact Hpc]. unfold LIca. cbn [concat app all_okpc okpc rf]. repeat split; lia. }
    cbn [length concat app] in Hp. rewrite Hp.
    rewrite zadd_zreg, unsigned_zreg.
    cbn [length concat app Z.of_nat].
    vm_compute. reflexivity.
Qed.

Section FSC.
Variable Hp : Archi.ptr64 = false.
Variable m0 : Memory.Mem.mem.
Variable Hm0 : Genv.init_mem (T8Cons.prog Hp) = Some m0.

Local Notation addrc := (laddr bmain 12312 (T8Consumer.code_main Hp) symaddr).

Section WithLay.
Variables (ls : list (positive * Z)) (HLay : layout 12312 (T8Consumer.code_main Hp) = Some ls).
Variables (Ha0 : 12312 mod 4 = 0) (Hrange : forall i, 0 <= iaddr 12312 (T8Consumer.code_main Hp) i < M32)
  (Hlen : Z.of_nat (length (T8Consumer.code_main Hp)) < M32).

Lemma sxosC k rs m ins l rs1 m1 (Ls' : list segc) (Post : st -> Prop)
  (HPC : rs PC = Vptr bmain (Ptrofs.repr k)) (Hk : 0 <= k < 100)
  (Hn : nth_error (T8Consumer.code_main Hp) (Z.to_nat k) = Some ins)
  (Hops : ops_ok (ge Hp) addrc symtab rs ins \/ memops_ok addrc m rs ins)
  (Hl : expand {| syms := assoc symtab; labs := assoc ls |} (addrc bmain k) ins = Some l)
  (Hex : exec_instr (ge Hp) (fmain Hp) ins rs m = Next rs1 m1)
  (Hcont : forall s1, Rz s1 -> srel addrc rs1 s1 -> mrel addrc m1 s1 -> stepsSegsCZ addrc Ls' s1 Post) :
  forall s, Rz s -> srel addrc rs s -> mrel addrc m s -> stepsSegsCZ addrc ((m, ZToReg 0, l) :: Ls') s Post.
Proof.
  refine (sim_xos_z (ge Hp) (fmain Hp) bmain 12312 symtab ls symaddr Hp T8Cons.big_endian_false HLay Ha0 Hrange Hlen
            rs m (Ptrofs.repr k) ins l rs1 m1 Ls' Post HPC _ Hops _ Hex Hcont).
  - rewrite (ptrofs_uns_repr Hp k) by (unfold M32; lia). exact Hn.
  - rewrite (ptrofs_uns_repr Hp k) by (unfold M32; lia). exact Hl.
Qed.

End WithLay.

Ltac ap f := first [exact (f Hp m0 Hm0) | exact (f Hp m0) | exact (f Hp) | exact f].

Definition PostC (nn : Int.int) : st -> Prop := fun s2 =>
  srel addrc ((set_pair (One (IR X10)) (Vint nn) (undef_caller_save_regs (Q6 Hp))) # PC <- (Q6 Hp (IR X1))) s2 /\
  mrel addrc (mC m0) s2 /\ Rz s2.

Definition LLc0 : list (Memory.Mem.mem * W * list InstructionI) :=
  [ (m0, ZToReg 0, [Addi 30 2 0; Addi 2 2 (-16); Sw 2 30 0]);
    (mB m0, ZToReg 0, [Sw 2 1 4]);
    (mC m0, ZToReg 0, []);
    (mC m0, ZToReg 0, []);
    (mC m0, ZToReg 0, [Addi 10 0 1]);
    (mC m0, ZToReg 0, [Jal 1 48]) ].

Definition Lcc (nn : Int.int) : list segc := toSegs LLc0 ++ [(mC m0, ZToReg (Int.unsigned nn), recv_code)].

Theorem cons_first_seg (nn : Int.int) :
  forall s, Rz s -> srel addrc rs0 s -> mrel addrc m0 s -> stepsSegsCZ addrc (Lcc nn) s (PostC nn).
Proof.
  intros s Hz S M.
  destruct (T8Consumer.Consumer_main_link_hyps Hp) as (ls & L & HLay & _ & Ha0 & Hlen & Hrange).
  unfold Lcc, LLc0, toSegs. cbn [map app fst snd].
  pose proof (sxosC ls HLay Ha0 Hrange Hlen) as sx.
  vm_compute in HLay. injection HLay as Hls. subst ls.
  refine (sx 0 Q0 m0 (Pallocframe 16 (p0 Hp)) _ Q1 (mB m0) _ (PostC nn) PC0 ltac:(lia) eq_refl (or_intror ltac:(ap h0))
            ltac:(vm_compute; reflexivity) ltac:(ap step0) _ s Hz S M).
  intros s1 Hz1 S1 M1.
  refine (sx 1 Q1 (mB m0) (Psw X1 X2 (Ofsimm (p4 Hp))) _ Q2 (mC m0) _ (PostC nn) ltac:(ap PC1) ltac:(lia) eq_refl (or_intror ltac:(ap h1))
            ltac:(vm_compute; reflexivity) ltac:(ap step1) _ s1 Hz1 S1 M1).
  intros s2 Hz2 S2 M2.
  refine (sx 2 Q2 (mC m0) (Pcfi_rel_offset (Int.repr 4)) _ Q3 (mC m0) _ (PostC nn) ltac:(ap PC2) ltac:(lia) eq_refl (or_introl I)
            ltac:(vm_compute; reflexivity) ltac:(ap step2) _ s2 Hz2 S2 M2).
  intros s3 Hz3 S3 M3.
  refine (sx 3 Q3 (mC m0) (Plabel 9%positive) _ Q4 (mC m0) _ (PostC nn) ltac:(ap PC3) ltac:(lia) eq_refl (or_introl I)
            ltac:(vm_compute; reflexivity) ltac:(ap step3) _ s3 Hz3 S3 M3).
  intros s4 Hz4 S4 M4.
  refine (sx 4 Q4 (mC m0) (Paddiw X10 X0 (Int.repr 1)) _ Q5 (mC m0) _ (PostC nn) ltac:(ap PC4) ltac:(lia) eq_refl (or_introl ltac:(ap h4))
            ltac:(vm_compute; reflexivity) ltac:(ap step4) _ s4 Hz4 S4 M4).
  intros s5 Hz5 S5 M5.
  refine (sx 5 Q5 (mC m0) (Pjal_s 1%positive signature_main) _ (Q6 Hp) (mC m0) _ (PostC nn) ltac:(ap PC5) ltac:(lia) eq_refl (or_introl ltac:(ap h5))
            ltac:(vm_compute; reflexivity) ltac:(ap step5) _ s5 Hz5 S5 M5).
  intros s6 Hz6 S6 M6.
  refine (sim_xor_z (fmain Hp) bmain 12312 symaddr (Q6 Hp) (mC m0) brecv (Ptrofs.repr 6) nn _ (PostC nn)
            (Q6_PC Hp) (Q6_X1 Hp) _ _ _ s6 Hz6 S6 M6).
  - rewrite (ptrofs_uns_repr Hp 6) by (unfold M32; lia). change (laddr bmain 12312 (fn_code (fmain Hp)) symaddr bmain 6) with (addrc bmain 6).
    rewrite (addr_main6 Hp). unfold M32. lia.
  - rewrite (ptrofs_uns_repr Hp 6) by (unfold M32; lia). change (laddr bmain 12312 (fn_code (fmain Hp)) symaddr bmain 6) with (addrc bmain 6).
    rewrite (addr_main6 Hp). reflexivity.
  - intros s7 Hz7 S7 M7. exact (conj S7 (conj M7 Hz7)).
Qed.

Print Assumptions cons_first_seg.

Lemma cons11_eq : cons11 = crt0c ++ concat LIc ++ [Addi 11 0 (-1); Addi 17 0 2].
Proof. reflexivity. Qed.

Theorem cons_ecall_sim_from_reset (nn : Int.int) s (Hpc : pc s = ZToReg 12288) (Hz : Rz s) :
  Rz (fredS cons11 s) /\
  forall s1, ecall_contract_at addrc (mC m0) (fredS cons11 s) (ZToReg (Int.unsigned nn)) s1 ->
    T8Sim.step (Addi 10 11 0) s1 (fun s2 => T8Sim.step (Jalr 0 1 0) s2 (PostC nn)).
Proof.
  pose proof (T8LinkStart2.cons_start Hp m0 Hm0 s Hpc) as HS.
  assert (HS' : steps (map IInstruction crt0c) s (fun s3 => srel addrc rs0 s3 /\ mrel addrc m0 s3)) by exact HS.
  rewrite (steps_redS crt0c s _ (ok_crt0c s Hpc)) in HS'.
  destruct HS' as (S3 & M3).
  pose proof (cons_first_seg nn _ (Rz_crt0c s Hz) S3 M3) as H.
  unfold Lcc in H.
  rewrite (stepsSegsCZ_I_app addrc LLc0 _ _ (PostC nn) (okL_LIc _ (pc_crt0c s Hpc))) in H.
  cbn [stepsSegsCZ recv_code stepsEcZ] in H.
  rewrite step_addi in H. cbv beta in H. rewrite step_addi in H. cbv beta in H.
  assert (E : fredS cons11 s = redS (Addi 17 0 2) (redS (Addi 11 0 (-1)) (fredS (concat LIc) (fredS crt0c s)))).
  { rewrite cons11_eq. unfold fredS. rewrite fold_left_app, fold_left_app. reflexivity. }
  rewrite E. exact H.
Qed.

Print Assumptions cons_ecall_sim_from_reset.

End FSC.
