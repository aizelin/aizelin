(** * T8 : le début de [main] du consommateur (deux [addi] et deux [sw] du prologue, 4 pas)

    [uenv_cons_fetchok] : la [k]-ième instruction de [cons_prog] depuis [UEnv] ([c = cfgP1]) : [FetchOK] à [0x3000 + 4k].
    [main_prefix_cons] : de [pc s0 = 0x3018], [sp = 0x8000] : [Addi 30 2 0 ; Addi 2 2 (-16) ; Sw 2 30 0 ; Sw 2 1 4]
    sont déterministes ([runN 4]), conservent [code_invC] et [Rz], tous les états intermédiaires sont en mode [md] ;
    [pc s' = 0x3028].  Copie de T8LinkSegMain9 avec la pile [0x6000, 0x8000) et le code [0x3000, 0x4000). *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Map.Memory.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Spec.LeakageOfInstr riscv.Platform.MetricLogging riscv.Platform.Run.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import KCompile processor.KernelProgs processor.KernelUProd processor.KernelSaves processor.KernelProg
  processor.PrivPlatform processor.PmpSpec processor.CsrSpec processor.KernelPmpProc.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8Kernel t8.T8Rz t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv6 t8.T8LinkPriv7
  t8.T8LinkCrt0 t8.T8LinkSegProd3 t8.T8LinkSegCons t8.T8LinkSegMain t8.T8LinkSegMain2 t8.T8LinkSegMain3 t8.T8LinkSegMain5
  t8.T8LinkSegMain6 t8.T8LinkSegMain7 t8.T8LinkSegMain8 t8.T8LinkSegMain9 t8.T8LinkSegModes t8.T8LinkSegRz t8.T8LinkConsB t8.T8StepsRed.
Import ListNotations.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Arguments det_run : simpl never.

Section C1.
  Context {mmio_spec : MMIOSpec}.

  Lemma uenv_cons_fetchok (b : RiscvMachine.RiscvMachine) c xa h
    (HU : UEnv c (RiscvMachine.getMem b) xa h) (Hc : c = cfgP1) k i
    (Hk : nth_error cons_prog k = Some (IInstruction i)) (Hlt : (k < 31)%nat) :
    FetchOK (of_hw h) User (RiscvMachine.getMem b) xa (0x3000 + 4 * Z.of_nat k) i.
  Proof.
    destruct HU as (_ & _ & Hpmp & _ & _ & _ & HC & HX & _). subst c.
    destruct (CodeAt_nth _ _ _ k (IInstruction i) HC Hk) as (L & V).
    pose proof (XAt_nth _ _ _ k HX Hlt) as X.
    assert (E : processor.KernelSaves.adv (pcZ 0x3000) k = ZToReg (0x3000 + 4 * Z.of_nat k)).
    { unfold pcZ. rewrite adv_zreg by lia. reflexivity. }
    rewrite E in L, X.
    destruct (fetched_word _ _ _ V L) as (w & D & M).
    exists w. refine (conj D (conj M (conj X _))).
    rewrite rtz_unsigned, unsigned_zreg, Z.mod_small by lia.
    exact (pmp_gate_code1 h (0x3000 + 4 * Z.of_nat k) 4 Hpmp ltac:(lia) ltac:(lia) ltac:(lia)).
  Qed.
End C1.

Section C1g.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.

  Lemma addr_unsignedC (t : st) imm i :
    getr t 2 = ZToReg 0x7ff0 -> 0 <= imm <= 8 -> 0 <= i < 4 ->
    Zmod.unsigned (Zmod.add (Utility.add (getr t 2) (ZToReg imm)) (bits.of_Z 32 i)) = 0x7ff0 + imm + i.
  Proof.
    intros H Himm Hi. rewrite H. rewrite zadd_zreg.
    rewrite unsigned_add_small by (first [lia | (rewrite unsigned_zreg; rewrite Z.mod_small by lia; lia)]).
    rewrite unsigned_zreg. rewrite Z.mod_small by lia. reflexivity.
  Qed.

  Lemma addr_unsigned1C (t : st) imm :
    getr t 2 = ZToReg 0x7ff0 -> 0 <= imm <= 8 ->
    Zmod.unsigned (Utility.add (getr t 2) (ZToReg imm)) = 0x7ff0 + imm.
  Proof.
    intros H Himm. rewrite H. rewrite zadd_zreg. rewrite unsigned_zreg. apply Z.mod_small. lia.
  Qed.

  Lemma sw_stackC Dom cs md (mem0 : Mem) xa0 rb imm a s (mp : MPrivMachine)
    (HDst : forall x : W, 0x6000 <= Zmod.unsigned x < 0x8000 -> Dom x)
    (HGst : forall addr, 0x6000 <= addr -> addr + 4 <= 0x8000 -> pmp_gate Execute cs md Store addr 4 = true) :
    0 <= rb < 32 -> 0 <= imm <= 8 -> 0x3000 <= a -> a + 4 <= 0x4000 -> pc s = ZToReg a -> getr s 2 = ZToReg 0x7ff0 ->
    Rpm Dom cs md (start s) mp -> code_invC mem0 xa0 mp -> FetchOK cs md mem0 xa0 a (Sw 2 rb imm) ->
    exists mp', det_run interp_action_priv (runN 1) mp tt mp' /\ code_invC mem0 xa0 mp' /\
      Rpm Dom cs md (start (swst s 2 rb imm)) mp'.
  Proof.
    intros Hrb Himm Hlo Hhi Hpc Hsp R Hinv HF.
    assert (Hsp' : getr (start s) 2 = ZToReg 0x7ff0) by exact Hsp.
    refine (sw_stepC Dom cs md mem0 xa0 2 rb imm a s mp ltac:(lia) Hrb Hlo Hhi Hpc R Hinv HF _ _ _).
    - intros i Hi. apply HDst. rewrite (addr_unsignedC _ imm (Z.of_nat i) Hsp' Himm ltac:(lia)). lia.
    - rewrite rtz_unsigned, (addr_unsigned1C _ imm Hsp' Himm). apply HGst; lia.
    - intros i Hi. rewrite (addr_unsignedC _ imm (Z.of_nat i) Hsp' Himm ltac:(lia)). lia.
  Qed.

  Theorem main_prefix_cons Dom cs md (mem0 : Mem) xa0 (s0 : st) (mp : MPrivMachine)
    (HDst : forall x : W, 0x6000 <= Zmod.unsigned x < 0x8000 -> Dom x)
    (HGst : forall addr, 0x6000 <= addr -> addr + 4 <= 0x8000 -> pmp_gate Execute cs md Store addr 4 = true) :
    pc s0 = ZToReg 0x3018 -> getr s0 2 = ZToReg 0x8000 -> Rz s0 ->
    Rpm Dom cs md (start s0) mp -> code_invC mem0 xa0 mp ->
    FetchAll cs md mem0 xa0 0x3018 [Addi 30 2 0; Addi 2 2 (-16)] ->
    FetchOK cs md mem0 xa0 0x3020 (Sw 2 30 0) -> FetchOK cs md mem0 xa0 0x3024 (Sw 2 1 4) ->
    exists mp' s', det_run interp_action_priv (runN 4) mp tt mp' /\ code_invC mem0 xa0 mp' /\
      Rpm Dom cs md (start s') mp' /\ pc s' = ZToReg 0x3028 /\ Rz s' /\ ModeChain md 4 mp /\
      s' = fold_left (fun s i => redS i s) [Addi 30 2 0; Addi 2 2 (-16); Sw 2 30 0; Sw 2 1 4] s0.
  Proof.
    intros Hpc Hsp HRz R Hinv HF0 HF2 HF3.
    set (l0 := [Addi 30 2 0; Addi 2 2 (-16)]).
    assert (Hl0 : all_rf l0) by (cbn; repeat split; lia).
    destruct (straight_lineC Dom cs md mem0 xa0 l0 0x3018 s0 mp Hl0 ltac:(lia) ltac:(cbn; lia) Hpc R Hinv HF0)
      as (mp2 & Hd2 & Hi2 & R2 & HM2).
    set (s2 := run_red l0 s0) in *.
    assert (Hpc2 : pc s2 = ZToReg 0x3020).
    { assert (E1 : pc (red (Addi 30 2 0) s0) = ZToReg (0x3018 + 4)) by (apply red_pc; [cbn; lia | exact Hpc]).
      assert (E2 : pc (red (Addi 2 2 (-16)) (red (Addi 30 2 0) s0)) = ZToReg (0x3018 + 4 + 4)) by (apply red_pc; [cbn; lia | exact E1]).
      exact E2. }
    assert (Hsp2 : getr s2 2 = ZToReg 0x7ff0).
    { subst s2. cbn [run_red fold_left l0 red]. rewrite getr_adv, getr_setr. cbn [Z.eqb Pos.eqb].
      rewrite getr_adv, getr_setr. cbn [Z.eqb Pos.eqb].
      unfold getr in Hsp |- *. cbn [Z.eqb Pos.eqb] in Hsp |- *.
      cbn [regs setr]. cbn [Z.eqb Pos.eqb]. rewrite Hsp. rewrite zadd_zreg. reflexivity. }
    destruct (sw_stackC Dom cs md mem0 xa0 30 0 0x3020 s2 mp2 HDst HGst ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hpc2 Hsp2 R2 Hi2 HF2)
      as (mp3 & Hd3 & Hi3 & R3).
    set (s3 := swst s2 2 30 0) in *.
    assert (Hpc3 : pc s3 = ZToReg 0x3024) by exact (swst_pc s2 2 30 0 0x3020 Hpc2).
    assert (Hsp3 : getr s3 2 = ZToReg 0x7ff0) by (subst s3; rewrite swst_getr; [exact Hsp2 | lia]).
    destruct (sw_stackC Dom cs md mem0 xa0 1 4 0x3024 s3 mp3 HDst HGst ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hpc3 Hsp3 R3 Hi3 HF3)
      as (mp4 & Hd4 & Hi4 & R4).
    set (s4 := swst s3 2 1 4) in *.
    exists mp4, s4. refine (conj _ (conj Hi4 (conj R4 (conj _ (conj _ (conj _ _)))))).
    - exact (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ Hd2 Hd3) Hd4).
    - exact (swst_pc s3 2 1 4 0x3024 Hpc3).
    - pose proof (Rz_run_red l0 s0 Hl0 HRz) as Hz2.
      subst s4 s3. exact (Rz_swst _ _ _ _ (Rz_swst _ _ _ _ Hz2)).
    - pose proof (det_run_runN_app _ _ _ _ _ Hd2 Hd3) as D3.
      exact (chain_seq md (2 + 1) 1 mp mp3 D3
               (chain_seq md 2 1 mp mp2 Hd2 HM2 (chain_one md mp2 (proj2 (proj2 R2))))
               (chain_one md mp3 (proj2 (proj2 R3)))).
    - subst s4 s3 s2 l0. reflexivity.
  Qed.
End C1g.

Print Assumptions uenv_cons_fetchok.
Print Assumptions main_prefix_cons.
