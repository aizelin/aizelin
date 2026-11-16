(** * T8 : le premier segment du producteur côté simulation, avec ses listes explicites

    [prod_first_seg] : pour tout état réduit [s] avec [Rz s], [srel rs0 s] et [mrel m0 s] (l'état après le crt0), la liste
    EXPLICITE [Lc] de 12 segments (les développements des 11 instructions de [main] jusqu'au [jal sys_send], puis le segment
    [void_code 1] de [sys_send]) vérifie [stepsSegsCZ addrf Lc s Post], où [Post] est la relation de l'état de CompCert après
    l'appel ([Qend], [mD]) ; la preuve applique [sim_xos_z] et [sim_xov_z] aux pas de [T8Prod.producer_runx_k]. *)
From Coq Require Import ZArith List Lia Bool.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8Step t8.T8Run2 t8.T8Kernel t8.T8Rz t8.T8ExtConf t8.T8RzRun2 t8.T8RzRun3.
Require Import t8.T8Producer t8.T8Prod t8.T8StepsRed t8.T8SegI t8.T8LinkCrt0 t8.T8LinkStart2 t8.T8LinkSegMain6 t8.T8LinkSegRz.
Require Import compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Memory compcert.common.Globalenvs compcert.riscV.Asm.
Import ListNotations.
Local Open Scope Z_scope.

Section FS.
Variable Hp : Archi.ptr64 = false.
Variable m0 : Memory.Mem.mem.
Variable Hm0 : Genv.init_mem (T8Prod.prog Hp) = Some m0.

Local Notation addrf := (laddr bmain 8216 (T8Producer.code_main Hp) symaddr).

Section WithLay.
Variables (ls : list (positive * Z)) (HLay : layout 8216 (T8Producer.code_main Hp) = Some ls).
Variables (Ha0 : 8216 mod 4 = 0) (Hrange : forall i, 0 <= iaddr 8216 (T8Producer.code_main Hp) i < M32)
  (Hlen : Z.of_nat (length (T8Producer.code_main Hp)) < M32).

Lemma sxos k rs m ins l rs1 m1 (Ls' : list segc) (Post : st -> Prop)
  (HPC : rs PC = Vptr bmain (Ptrofs.repr k)) (Hk : 0 <= k < 100)
  (Hn : nth_error (T8Producer.code_main Hp) (Z.to_nat k) = Some ins)
  (Hops : ops_ok (ge Hp) addrf symtab rs ins \/ memops_ok addrf m rs ins)
  (Hl : expand {| syms := assoc symtab; labs := assoc ls |} (addrf bmain k) ins = Some l)
  (Hex : exec_instr (ge Hp) (fmain Hp) ins rs m = Next rs1 m1)
  (Hcont : forall s1, Rz s1 -> srel addrf rs1 s1 -> mrel addrf m1 s1 -> stepsSegsCZ addrf Ls' s1 Post) :
  forall s, Rz s -> srel addrf rs s -> mrel addrf m s -> stepsSegsCZ addrf ((m, ZToReg 0, l) :: Ls') s Post.
Proof.
  refine (sim_xos_z (ge Hp) (fmain Hp) bmain 8216 symtab ls symaddr Hp T8Prod.big_endian_false HLay Ha0 Hrange Hlen
            rs m (Ptrofs.repr k) ins l rs1 m1 Ls' Post HPC _ Hops _ Hex Hcont).
  - rewrite (ptrofs_uns_repr Hp k) by (unfold M32; lia). exact Hn.
  - rewrite (ptrofs_uns_repr Hp k) by (unfold M32; lia). exact Hl.
Qed.

End WithLay.

Ltac ap f := first [exact (f Hp m0 Hm0) | exact (f Hp m0) | exact (f Hp) | exact f].

Definition PostF : st -> Prop := fun s2 => srel addrf (Qend Hp) s2 /\ mrel addrf (mD m0) s2 /\ Rz s2.

Definition LL0 : list (Memory.Mem.mem * W * list InstructionI) :=
  [ (m0, ZToReg 0, [Addi 30 2 0; Addi 2 2 (-16); Sw 2 30 0]);
    (mB m0, ZToReg 0, [Sw 2 1 4]);
    (mC m0, ZToReg 0, []);
    (mC m0, ZToReg 0, [Sw 2 8 8]);
    (mD m0, ZToReg 0, [Addi 8 0 0]);
    (mD m0, ZToReg 0, []);
    (mD m0, ZToReg 0, [Addi 10 0 0]);
    (mD m0, ZToReg 0, [Auipc 11 0; Addi 11 11 108]);
    (mD m0, ZToReg 0, [Add 13 11 8]);
    (mD m0, ZToReg 0, [Lbu 11 13 0]);
    (mD m0, ZToReg 0, [Jal 1 44]) ].

Definition Lc (w : W) : list segc := toSegs LL0 ++ [(mD m0, w, void_code 1)].

Theorem prod_first_seg (w : W) :
  forall s, Rz s -> srel addrf rs0 s -> mrel addrf m0 s -> stepsSegsCZ addrf (Lc w) s PostF.
Proof.
  intros s Hz S M.
  destruct (T8Producer.Producer_main_link_hyps Hp) as (ls & L & HLay & _ & Ha0 & Hlen & Hrange).
  unfold Lc, LL0, toSegs. cbn [map app fst snd].
  pose proof (sxos ls HLay Ha0 Hrange Hlen) as sx.
  vm_compute in HLay. injection HLay as Hls. subst ls.
  refine (sx 0 Q0 m0 (Pallocframe 16 (p0 Hp)) _ Q1 (mB m0) _ PostF PC0 ltac:(lia) eq_refl (or_intror ltac:(ap h0))
            ltac:(vm_compute; reflexivity) ltac:(ap step0) _ s Hz S M).
  intros s1 Hz1 S1 M1.
  refine (sx 1 Q1 (mB m0) (Psw X1 X2 (Ofsimm (p4 Hp))) _ Q2 (mC m0) _ PostF ltac:(ap PC1) ltac:(lia) eq_refl (or_intror ltac:(ap h1))
            ltac:(vm_compute; reflexivity) ltac:(ap step1) _ s1 Hz1 S1 M1).
  intros s2 Hz2 S2 M2.
  refine (sx 2 Q2 (mC m0) (Pcfi_rel_offset (Int.repr 4)) _ Q3 (mC m0) _ PostF ltac:(ap PC2) ltac:(lia) eq_refl (or_introl I)
            ltac:(vm_compute; reflexivity) ltac:(ap step2) _ s2 Hz2 S2 M2).
  intros s3 Hz3 S3 M3.
  refine (sx 3 Q3 (mC m0) (Psw_a X8 X2 (Ofsimm (p8 Hp))) _ Q4 (mD m0) _ PostF ltac:(ap PC3) ltac:(lia) eq_refl (or_intror ltac:(ap h3))
            ltac:(vm_compute; reflexivity) ltac:(ap step3) _ s3 Hz3 S3 M3).
  intros s4 Hz4 S4 M4.
  refine (sx 4 Q4 (mD m0) (Paddiw X8 X0 (Int.repr 0)) _ Q5 (mD m0) _ PostF ltac:(ap PC4) ltac:(lia) eq_refl (or_introl ltac:(ap h4))
            ltac:(vm_compute; reflexivity) ltac:(ap step4) _ s4 Hz4 S4 M4).
  intros s5 Hz5 S5 M5.
  refine (sx 5 Q5 (mD m0) (Plabel 14%positive) _ Q6 (mD m0) _ PostF ltac:(ap PC5) ltac:(lia) eq_refl (or_introl I)
            ltac:(vm_compute; reflexivity) ltac:(ap step5) _ s5 Hz5 S5 M5).
  intros s6 Hz6 S6 M6.
  refine (sx 6 Q6 (mD m0) (Paddiw X10 X0 (Int.repr 0)) _ Q7 (mD m0) _ PostF ltac:(ap PC6) ltac:(lia) eq_refl (or_introl ltac:(ap h6))
            ltac:(vm_compute; reflexivity) ltac:(ap step6) _ s6 Hz6 S6 M6).
  intros s7 Hz7 S7 M7.
  refine (sx 7 Q7 (mD m0) (Ploadsymbol X11 1%positive (p0 Hp)) _ (Q8 Hp) (mD m0) _ PostF ltac:(ap PC7) ltac:(lia) eq_refl (or_introl ltac:(ap h7))
            ltac:(vm_compute; reflexivity) ltac:(ap step7) _ s7 Hz7 S7 M7).
  intros s8 Hz8 S8 M8.
  refine (sx 8 (Q8 Hp) (mD m0) (Paddw X13 (X X11) (X X8)) _ (Q9 Hp) (mD m0) _ PostF ltac:(ap PC8) ltac:(lia) eq_refl (or_intror ltac:(ap h8))
            ltac:(vm_compute; reflexivity) ltac:(ap step8) _ s8 Hz8 S8 M8).
  intros s9 Hz9 S9 M9.
  refine (sx 9 (Q9 Hp) (mD m0) (Plbu X11 X13 (Ofsimm (p0 Hp))) _ (Q10 Hp) (mD m0) _ PostF ltac:(ap PC9) ltac:(lia) eq_refl (or_intror ltac:(ap h9))
            ltac:(vm_compute; reflexivity) ltac:(ap step9) _ s9 Hz9 S9 M9).
  intros s10 Hz10 S10 M10.
  refine (sx 10 (Q10 Hp) (mD m0) (Pjal_s 2%positive signature_main) _ (Q11 Hp) (mD m0) _ PostF ltac:(ap PC10) ltac:(lia) eq_refl (or_introl ltac:(ap h10))
            ltac:(vm_compute; reflexivity) ltac:(ap step10) _ s10 Hz10 S10 M10).
  intros s11 Hz11 S11 M11.
  refine (sim_xov_z (ge Hp) (fmain Hp) bmain 8216 symaddr stubv (Q11 Hp) (mD m0) ef_send bsend (Ptrofs.repr 11) 1 w _ PostF
            (R11_PC Hp) (fun_send Hp) (R11_X1 Hp) (or_introl (conj eq_refl (conj eq_refl stub_send_ok))) _ _ _ s11 Hz11 S11 M11).
  - rewrite (ptrofs_uns_repr Hp 11) by (unfold M32; lia). change (laddr bmain 8216 (fn_code (fmain Hp)) symaddr bmain 11) with (addrf bmain 11).
    rewrite (addr_main11 Hp). unfold M32. lia.
  - rewrite (ptrofs_uns_repr Hp 11) by (unfold M32; lia). change (laddr bmain 8216 (fn_code (fmain Hp)) symaddr bmain 11) with (addrf bmain 11).
    rewrite (addr_main11 Hp). reflexivity.
  - intros s12 Hz12 S12 M12. exact (conj S12 (conj M12 Hz12)).
Qed.

Print Assumptions prod_first_seg.


Theorem prod_first_ecall_sim (w : W) :
  forall s, Rz s -> srel addrf rs0 s -> mrel addrf m0 s -> pc s = ZToReg 0x2018 ->
  Rz (redS (Addi 17 0 1) (fredS (concat LI0) s)) /\
  forall s1, ecall_contract_at addrf (mD m0) (redS (Addi 17 0 1) (fredS (concat LI0) s)) w s1 ->
    T8Sim.step (Jalr 0 1 0) s1 PostF.
Proof.
  intros s Hz S M Hpc.
  pose proof (prod_first_seg w s Hz S M) as H. unfold Lc in H.
  rewrite (stepsSegsCZ_I_app addrf LL0 _ s PostF (okL_LI0 s Hpc)) in H.
  cbn [stepsSegsCZ void_code stepsEcZ] in H.
  rewrite step_addi in H. cbv beta in H.
  exact H.
Qed.

Print Assumptions prod_first_ecall_sim.


Definition crt0 : list InstructionI := [Auipc 2 16384; Addi 2 2 0; Jal 1 16].

Lemma rf_ad : rf (Addi 2 2 0).
Proof. cbn. split; lia. Qed.
Lemma rf_au : rf (Auipc 2 16384).
Proof. cbn. lia. Qed.

Lemma ok_crt0 s : pc s = ZToReg 8192 -> ok_redS crt0 s.
Proof.
  intros Hpc. cbn [crt0 ok_redS okI]. split; [exact I|]. split; [exact I|]. split; [|exact I].
  unfold fredS in *. cbn [redS fold_left].
  assert (E : pc (red (Addi 2 2 0) (red (Auipc 2 16384) s)) = ZToReg (8192 + 4 + 4)).
  { exact (red_pc (Addi 2 2 0) _ _ rf_ad (red_pc (Auipc 2 16384) _ _ rf_au Hpc)). }
  rewrite E, zadd_zreg, unsigned_zreg. vm_compute. reflexivity.
Qed.

Lemma pc_crt0 s : pc s = ZToReg 8192 -> pc (fredS crt0 s) = ZToReg 0x2018.
Proof.
  intros Hpc. unfold fredS, crt0. cbn [fold_left redS jalst pc].
  assert (E : pc (red (Addi 2 2 0) (red (Auipc 2 16384) s)) = ZToReg (8192 + 4 + 4)).
  { exact (red_pc (Addi 2 2 0) _ _ rf_ad (red_pc (Auipc 2 16384) _ _ rf_au Hpc)). }
  rewrite E, zadd_zreg. reflexivity.
Qed.

Lemma Rz_crt0 s : Rz s -> Rz (fredS crt0 s).
Proof.
  intros Hz. unfold fredS, crt0. cbn [fold_left redS jalst].
  apply Rz_mkst. apply Rz_setr; [lia|].
  exact (Rz_red (Addi 2 2 0) _ rf_ad (Rz_red (Auipc 2 16384) _ rf_au Hz)).
Qed.

Definition prod16' : list InstructionI := crt0 ++ concat LI0 ++ [Addi 17 0 1].

Lemma prod16_eq : prod16 = prod16'.
Proof. reflexivity. Qed.

Theorem prod_ecall_sim_from_reset (w : W) s (Hpc : pc s = ZToReg 8192)
  (Hb : forall o, 0 <= o < 21 -> rdb s (ZToReg (8352 + o)) = nth (Z.to_nat o) T8Producer.bytes_msg 0) (Hz : Rz s) :
  Rz (fredS prod16 s) /\ forall s1, ecall_contract_at addrf (mD m0) (fredS prod16 s) w s1 -> T8Sim.step (Jalr 0 1 0) s1 PostF.
Proof.
  pose proof (T8LinkStart2.prod_start Hp m0 Hm0 s Hpc Hb) as HS.
  assert (HS' : steps (map IInstruction crt0) s (fun s3 => srel addrf rs0 s3 /\ mrel addrf m0 s3)) by exact HS.
  rewrite (steps_redS crt0 s _ (ok_crt0 s Hpc)) in HS'.
  destruct HS' as (S3 & M3).
  assert (E : fredS prod16 s = redS (Addi 17 0 1) (fredS (concat LI0) (fredS crt0 s))).
  { rewrite prod16_eq. unfold prod16', fredS. rewrite fold_left_app, fold_left_app. reflexivity. }
  rewrite E. exact (prod_first_ecall_sim w _ (Rz_crt0 s Hz) S3 M3 (pc_crt0 s Hpc)).
Qed.

Print Assumptions prod_ecall_sim_from_reset.

End FS.
