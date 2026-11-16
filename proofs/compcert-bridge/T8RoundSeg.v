(** * T8 : voie B, étape 3a : du haut de boucle du producteur à l'[ecall] de [sys_send], côté simulation, pour un état [S] quelconque

    Généralisation de [T8FirstSeg.prod_first_seg] aux tours suivants : pour [Inv i S] (compteur d'instruction à l'étiquette 14, [x8 = i],
    mémoire [mD]), [loop_send_seg] donne la liste EXPLICITE de 6 segments (les développements des 5 instructions d'index 6 à 10,
    puis le segment [void_code 1] de [sys_send]) ; [loop_send_ecall_sim] en tire l'état à l'[ecall] ([redS (addi a7 1)] du pli de
    [LIA] sur l'état de départ [s], [pc s = 0x2030]) et le contrat [ecall_contract_at] en cet état mène, par le [jalr] de retour, à un
    état qui vérifie [srel (T6 S i)], [mrel mD] et [Rz]. *)
From Coq Require Import ZArith List Lia Bool.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8Step t8.T8Run2 t8.T8Kernel t8.T8Rz t8.T8ExtConf t8.T8RzRun2 t8.T8RzRun3.
Require Import t8.T8Producer t8.T8Prod t8.T8StepsRed t8.T8SegI t8.T8FirstSeg t8.T8LinkCrt0 t8.T8LinkSegMain6 t8.T8LinkSegMain9 t8.T8LinkSegRz.
Require Import compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Memory compcert.common.Globalenvs compcert.riscV.Asm.
Import ListNotations.
Local Open Scope Z_scope.

Section RS.
Variable Hp : Archi.ptr64 = false.
Variable m0 : Memory.Mem.mem.
Variable Hm0 : Genv.init_mem (T8Prod.prog Hp) = Some m0.

Local Notation addrf := (laddr bmain 8216 (T8Producer.code_main Hp) symaddr).

Definition PostA (S : regset) (i : Z) : st -> Prop :=
  fun s2 => srel addrf (T6 Hp S i) s2 /\ mrel addrf (mD m0) s2 /\ Rz s2.

Definition LIA : list (list InstructionI) :=
  [[Addi 10 0 0]; [Auipc 11 0; Addi 11 11 108]; [Add 13 11 8]; [Lbu 11 13 0]; [Jal 1 44]].

Definition LLA : list (Memory.Mem.mem * W * list InstructionI) :=
  [ (mD m0, ZToReg 0, [Addi 10 0 0]);
    (mD m0, ZToReg 0, [Auipc 11 0; Addi 11 11 108]);
    (mD m0, ZToReg 0, [Add 13 11 8]);
    (mD m0, ZToReg 0, [Lbu 11 13 0]);
    (mD m0, ZToReg 0, [Jal 1 44]) ].

Definition LcA (w : W) : list segc := toSegs LLA ++ [(mD m0, w, void_code 1)].

Local Ltac apx f := solve [ eapply f; try eassumption ].

Theorem loop_send_seg (S : regset) (i : Z) (HI : Inv i S) (Hi : 0 <= i <= 19) (w : W) :
  forall s, Rz s -> srel addrf S s -> mrel addrf (mD m0) s -> stepsSegsCZ addrf (LcA w) s (PostA S i).
Proof.
  intros s Hz S0 M0.
  destruct (T8Producer.Producer_main_link_hyps Hp) as (ls & L & HLay & _ & Ha0 & Hlen & Hrange).
  unfold LcA, LLA, toSegs. cbn [map app fst snd].
  pose proof (sxos Hp ls HLay Ha0 Hrange Hlen) as sx.
  vm_compute in HLay. injection HLay as Hls. subst ls.
  refine (sx 6 S (mD m0) (Paddiw X10 X0 (Int.repr 0)) _ (T1 S) (mD m0) _ (PostA S i) (proj1 HI) ltac:(lia) eq_refl (or_introl ltac:(apx th6))
            ltac:(vm_compute; reflexivity) ltac:(apx ts6) _ s Hz S0 M0).
  intros s1 Hz1 S1 M1.
  refine (sx 7 (T1 S) (mD m0) (Ploadsymbol X11 1%positive (p0 Hp)) _ (T2 Hp S) (mD m0) _ (PostA S i) ltac:(apx TPC1) ltac:(lia) eq_refl (or_introl ltac:(apx th7))
            ltac:(vm_compute; reflexivity) ltac:(apx ts7) _ s1 Hz1 S1 M1).
  intros s2 Hz2 S2 M2.
  refine (sx 8 (T2 Hp S) (mD m0) (Paddw X13 (X X11) (X X8)) _ (T3 Hp S) (mD m0) _ (PostA S i) ltac:(apx TPC2) ltac:(lia) eq_refl (or_intror ltac:(apx th8))
            ltac:(vm_compute; reflexivity) ltac:(apx ts8) _ s2 Hz2 S2 M2).
  intros s3 Hz3 S3 M3.
  refine (sx 9 (T3 Hp S) (mD m0) (Plbu X11 X13 (Ofsimm (p0 Hp))) _ (T4 Hp S i) (mD m0) _ (PostA S i) ltac:(apx TPC3) ltac:(lia) eq_refl (or_intror ltac:(apx th9))
            ltac:(vm_compute; reflexivity) ltac:(apx ts9) _ s3 Hz3 S3 M3).
  intros s4 Hz4 S4 M4.
  refine (sx 10 (T4 Hp S i) (mD m0) (Pjal_s 2%positive signature_main) _ (T5 Hp S i) (mD m0) _ (PostA S i) ltac:(apx TPC4) ltac:(lia) eq_refl (or_introl ltac:(apx th10))
            ltac:(vm_compute; reflexivity) ltac:(apx ts10) _ s4 Hz4 S4 M4).
  intros s5 Hz5 S5 M5.
  refine (sim_xov_z (ge Hp) (fmain Hp) bmain 8216 symaddr stubv (T5 Hp S i) (mD m0) ef_send bsend (Ptrofs.repr 11) 1 w _ (PostA S i)
            ltac:(apx TPC5) (fun_send Hp) ltac:(apx TX1_5) (or_introl (conj eq_refl (conj eq_refl stub_send_ok))) _ _ _ s5 Hz5 S5 M5).
  - rewrite (ptrofs_uns_repr Hp 11) by (unfold M32; lia). change (laddr bmain 8216 (fn_code (fmain Hp)) symaddr bmain 11) with (addrf bmain 11).
    rewrite (addr_main11 Hp). unfold M32. lia.
  - rewrite (ptrofs_uns_repr Hp 11) by (unfold M32; lia). change (laddr bmain 8216 (fn_code (fmain Hp)) symaddr bmain 11) with (addrf bmain 11).
    rewrite (addr_main11 Hp). reflexivity.
  - intros s6 Hz6 S6 M6. exact (conj S6 (conj M6 Hz6)).
Qed.

Print Assumptions loop_send_seg.

Lemma okL_LIA s : pc s = ZToReg 0x2030 -> okL LIA s.
Proof.
  intros Hpc. unfold LIA.
  change ([[Addi 10 0 0]; [Auipc 11 0; Addi 11 11 108]; [Add 13 11 8]; [Lbu 11 13 0]; [Jal 1 44]])
    with ([[Addi 10 0 0]; [Auipc 11 0; Addi 11 11 108]; [Add 13 11 8]; [Lbu 11 13 0]] ++ [[Jal 1 44]]).
  apply okL_app. split.
  - cbn [okL]. repeat (split; [apply ok_nj; intros j Hj; cbn [In] in Hj; repeat (destruct Hj as [<-|Hj]; [exact I|]); contradiction|]). exact I.
  - cbn [okL]. split; [|exact I]. cbn [ok_redS]. split; [|exact I].
    cbn [okI].
    assert (Hp5 : pc (fredS (concat [[Addi 10 0 0]; [Auipc 11 0; Addi 11 11 108]; [Add 13 11 8]; [Lbu 11 13 0]]) s) = ZToReg (0x2030 + 4 * Z.of_nat (length (concat [[Addi 10 0 0]; [Auipc 11 0; Addi 11 11 108]; [Add 13 11 8]; [Lbu 11 13 0]])))).
    { apply pc_fold_redS; [|exact Hpc]. cbn [concat app all_okpc okpc rf]. repeat split; lia. }
    cbn [length concat app] in Hp5 |- *. rewrite Hp5.
    rewrite zadd_zreg, unsigned_zreg.
    cbn [length concat app Z.of_nat].
    vm_compute. reflexivity.
Qed.

Theorem loop_send_ecall_sim (S : regset) (i : Z) (HI : Inv i S) (Hi : 0 <= i <= 19) (w : W) :
  forall s, Rz s -> srel addrf S s -> mrel addrf (mD m0) s -> pc s = ZToReg 0x2030 ->
  Rz (redS (Addi 17 0 1) (fredS (concat LIA) s)) /\
  forall s1, ecall_contract_at addrf (mD m0) (redS (Addi 17 0 1) (fredS (concat LIA) s)) w s1 ->
    T8Sim.step (Jalr 0 1 0) s1 (PostA S i).
Proof.
  intros s Hz S0 M0 Hpc.
  pose proof (loop_send_seg S i HI Hi w s Hz S0 M0) as H. unfold LcA in H.
  change LLA with (LLA) in H. 
  assert (E : map snd LLA = LIA) by reflexivity.
  rewrite (stepsSegsCZ_I_app addrf LLA _ s (PostA S i)) in H; [|rewrite E; exact (okL_LIA s Hpc)].
  assert (E2 : concat (map snd LLA) = concat LIA) by (rewrite E; reflexivity). rewrite E2 in H.
  cbn [stepsSegsCZ void_code stepsEcZ] in H.
  rewrite step_addi in H. cbv beta in H.
  exact H.
Qed.

Print Assumptions loop_send_ecall_sim.

End RS.
