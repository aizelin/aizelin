(** * T8 (point (c) d'EcallLink) : la fin de [main_path_prod] (de 0x202c à l'[ecall] de [sys_send], 8 pas)

    [main_rest_prod] : de [pc s5 = 0x202c] : [Addi 8 0 0 ; Addi 10 0 0 ; Auipc 11 0 ; Addi 11 11 108 ; Add 13 11 8 ; Lbu 11 13 0 ;
    Jal 1 44 ; Addi 17 0 1] (les 8 derniers pas) sont déterministes ([runN 8]), conservent [code_inv] et mènent à un
    état réduit [s'] en relation [Rpm] avec [pc s' = 0x2074] (l'[ecall] de [sys_send]) et [a7 = 1].
    L'adresse lue par [lbu] est [0x20a0] ([msg + 0]) : son domaine et sa garde PMP sont des hypothèses ([HDrd], [HGrd]). *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Map.Memory.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Spec.LeakageOfInstr riscv.Platform.MetricLogging riscv.Platform.Run.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import processor.PrivPlatform processor.PmpSpec riscv.Spec.CSRField.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv4 t8.T8LinkPrivG t8.T8LinkPrivG2
  t8.T8LinkPriv6 t8.T8LinkPriv7 t8.T8LinkCrt0 t8.T8Link t8.T8LinkSegMain t8.T8LinkSegMain5 t8.T8LinkSegMain6 t8.T8LinkSegMain7
  t8.T8LinkSegMain8 t8.T8LinkSegMain9 t8.T8LinkSegModes t8.T8Kernel t8.T8Rz t8.T8LinkSegRz.
Require Import t8.T8StepsRed.
Import ListNotations.
Local Open Scope Z_scope.

Section Rest.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.

  Lemma getr_zero (s : st) : getr s 0 = ZToReg 0.
  Proof. reflexivity. Qed.

  Lemma gs_same (s : st) r v : r <> 0 -> getr (adv (setr s r v)) r = v.
  Proof.
    intros H. unfold getr, setr, adv.
    replace (r =? 0) with false by (symmetry; apply Z.eqb_neq; exact H).
    cbn [regs]. rewrite Z.eqb_refl. reflexivity.
  Qed.

  Lemma gs_other (s : st) r r' v : r <> 0 -> r' <> r -> getr (adv (setr s r v)) r' = getr s r'.
  Proof.
    intros H H'. unfold getr, setr, adv.
    replace (r =? 0) with false by (symmetry; apply Z.eqb_neq; exact H).
    cbn [regs]. replace (r' =? r) with false by (symmetry; apply Z.eqb_neq; exact H'). reflexivity.
  Qed.

  Lemma pc_adv_setr (s : st) r v a : pc s = ZToReg a -> pc (adv (setr s r v)) = ZToReg (a + 4).
  Proof. intros H. rewrite pc_adv, pc_setr, H. apply zadd_zreg. Qed.

  Lemma getr_mkstset_o (s : st) r r' v p q : r <> 0 -> r' <> r -> getr (mkst (regs (setr s r v)) p q) r' = getr s r'.
  Proof.
    intros H H'. unfold getr, setr. replace (r =? 0) with false by (symmetry; apply Z.eqb_neq; exact H).
    cbn [regs]. replace (r' =? r) with false by (symmetry; apply Z.eqb_neq; exact H'). reflexivity.
  Qed.

  Lemma getr_mkstset_s (s : st) r v p q : r <> 0 -> getr (mkst (regs (setr s r v)) p q) r = v.
  Proof.
    intros H. unfold getr, setr. replace (r =? 0) with false by (symmetry; apply Z.eqb_neq; exact H).
    cbn [regs]. first [reflexivity | rewrite Z.eqb_refl; reflexivity].
  Qed.

  Theorem main_rest_prod Dom cs md (mem0 : Mem) xa0 (s5 : st) (mp : MPrivMachine)
    (HDrd : Dom (ZToReg 0x20a0))
    (HGrd : pmp_gate Execute cs md (ld_access Execute) 0x20a0 1 = true) :
    pc s5 = ZToReg 0x202c -> Rz s5 -> Rpm Dom cs md (start s5) mp -> code_inv mem0 xa0 mp ->
    FetchAll cs md mem0 xa0 0x202c [Addi 8 0 0; Addi 10 0 0] ->
    FetchAll cs md mem0 xa0 0x2034 [Auipc 11 0; Addi 11 11 108; Add 13 11 8] ->
    FetchOK cs md mem0 xa0 0x2040 (Lbu 11 13 0) -> FetchOK cs md mem0 xa0 0x2044 (Jal 1 44) ->
    FetchAll cs md mem0 xa0 0x2070 [Addi 17 0 1] ->
    exists mp' s', det_run interp_action_priv (runN 8) mp tt mp' /\ code_inv mem0 xa0 mp' /\
      Rpm Dom cs md (start s') mp' /\ pc s' = ZToReg 0x2074 /\ getr s' 17 = ZToReg 1 /\ Rz s' /\ ModeChain md 8 mp /\
      getr s' 8 = ZToReg 0 /\ getr s' 1 = ZToReg 0x2048 /\
      s' = fold_left (fun s i => redS i s)
             [Addi 8 0 0; Addi 10 0 0; Auipc 11 0; Addi 11 11 108; Add 13 11 8; Lbu 11 13 0; Jal 1 44; Addi 17 0 1] s5.
  Proof.
    intros Hpc HRz R Hinv FA FB FL FJ FC.
    (* Addi 8 0 0 ; Addi 10 0 0 *)
    set (lA := [Addi 8 0 0; Addi 10 0 0]).
    assert (HlA : all_rf lA) by (cbn; repeat split; lia).
    destruct (straight_line Dom cs md mem0 xa0 lA 0x202c s5 mp HlA ltac:(lia) ltac:(cbn; lia) Hpc R Hinv FA)
      as (mpA & HdA & HiA & RA & HMA).
    set (sA := run_red lA s5) in *.
    assert (HpcA : pc sA = ZToReg 0x2034).
    { assert (E1 : pc (red (Addi 8 0 0) s5) = ZToReg (0x202c + 4)) by (apply red_pc; [cbn; lia | exact Hpc]).
      exact (red_pc (Addi 10 0 0) _ _ ltac:(cbn; lia) E1). }
    assert (H8A : getr sA 8 = ZToReg 0).
    { subst sA lA. cbn [run_red fold_left red]. rewrite gs_other by lia.
      rewrite gs_same by lia. rewrite getr_zero. rewrite zadd_zreg. reflexivity. }
    (* Auipc 11 0 ; Addi 11 11 108 ; Add 13 11 8 *)
    set (lB := [Auipc 11 0; Addi 11 11 108; Add 13 11 8]).
    assert (HlB : all_rf lB) by (cbn; repeat split; lia).
    destruct (straight_line Dom cs md mem0 xa0 lB 0x2034 sA mpA HlB ltac:(lia) ltac:(cbn; lia) HpcA RA HiA FB)
      as (mpB & HdB & HiB & RB & HMB).
    set (sB := run_red lB sA) in *.
    assert (HpcB : pc sB = ZToReg 0x2040).
    { assert (E1 : pc (red (Auipc 11 0) sA) = ZToReg (0x2034 + 4)) by (apply red_pc; [cbn; lia | exact HpcA]).
      assert (E2 : pc (red (Addi 11 11 108) (red (Auipc 11 0) sA)) = ZToReg (0x2034 + 4 + 4)) by (apply red_pc; [cbn; lia | exact E1]).
      exact (red_pc (Add 13 11 8) _ _ ltac:(cbn; lia) E2). }
    assert (H13 : getr sB 13 = ZToReg 0x20a0).
    { subst sB lB. cbn [run_red fold_left red].
      repeat first [rewrite (gs_same _ 13) by lia | rewrite (gs_same _ 11) by lia | rewrite (gs_other _ 11 8) by lia].
      rewrite HpcA. rewrite H8A.
      rewrite zadd_zreg, zadd_zreg, zadd_zreg. reflexivity. }
    (* Lbu 11 13 0 *)
    assert (Hadr : Utility.add (getr (start sB) 13) (ZToReg 0) = ZToReg 0x20a0).
    { change (getr (start sB) 13) with (getr sB 13). rewrite H13. rewrite zadd_zreg. reflexivity. }
    destruct (lbu_step Dom cs md mem0 xa0 11 13 0 0x2040 sB mpB ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HpcB RB HiB FL
                ltac:(rewrite Hadr; exact HDrd)
                ltac:(rewrite Hadr, rtz_unsigned, unsigned_zreg; rewrite Z.mod_small by lia; exact HGrd))
      as (mpL & HdL & HiL & RL).
    set (sL := adv (setr sB 11 (@Utility.uInt8ToReg W _ (Zmod.of_Z (2^8) (rdb sB (Utility.add (getr sB 13) (ZToReg 0))))))) in *.
    assert (HpcL : pc sL = ZToReg 0x2044) by (subst sL; exact (pc_adv_setr _ _ _ 0x2040 HpcB)).
    (* Jal 1 44 *)
    assert (Hal : Zmod.unsigned (Utility.add (pc sL) (ZToReg 44)) mod 4 = 0).
    { rewrite HpcL, zadd_zreg, unsigned_zreg. rewrite (Z.mod_small (0x2044 + 44) 4294967296) by lia. reflexivity. }
    destruct (jal_step Dom cs md mem0 xa0 1 44 0x2044 sL mpL ltac:(lia) ltac:(lia) ltac:(lia) HpcL RL HiL FJ Hal)
      as (mpJ & HdJ & HiJ & RJ).
    set (sJ := mkst (regs (setr sL 1 (Utility.add (pc sL) (ZToReg 4)))) (Utility.add (pc sL) (ZToReg 44)) (Utility.add (pc sL) (ZToReg 44))) in *.
    assert (HpcJ : pc sJ = ZToReg 0x2070) by (subst sJ; cbn [pc]; rewrite HpcL; rewrite zadd_zreg; reflexivity).
    (* Addi 17 0 1 *)
    set (lC := [Addi 17 0 1]).
    assert (HlC : all_rf lC) by (cbn; repeat split; lia).
    destruct (straight_line Dom cs md mem0 xa0 lC 0x2070 sJ mpJ HlC ltac:(lia) ltac:(cbn; lia) HpcJ RJ HiJ FC)
      as (mpC & HdC & HiC & RC & HMC).
    assert (H8B : getr sB 8 = ZToReg 0).
    { subst sB lB. cbn [run_red fold_left red]. repeat rewrite gs_other by lia. exact H8A. }
    assert (H8L : getr sL 8 = ZToReg 0) by (subst sL; rewrite gs_other by lia; exact H8B).
    exists mpC, (run_red lC sJ). refine (conj _ (conj HiC (conj RC (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))).
    - exact (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ HdA HdB) HdL) HdJ) HdC).
    - subst lC. cbn [run_red fold_left red]. rewrite pc_adv, pc_setr, HpcJ. rewrite zadd_zreg. reflexivity.
    - subst lC. cbn [run_red fold_left red]. rewrite gs_same by lia. rewrite getr_zero, zadd_zreg. reflexivity.
    - pose proof (Rz_run_red lA s5 HlA HRz) as HzA.
      pose proof (Rz_run_red lB sA HlB HzA) as HzB.
      assert (HzL : Rz sL) by (subst sL; exact (Rz_adv _ (Rz_setr _ 11 _ ltac:(lia) HzB))).
      assert (HzJ : Rz sJ) by (subst sJ; exact (Rz_mkst _ _ _ (Rz_setr _ 1 _ ltac:(lia) HzL))).
      exact (Rz_run_red lC sJ HlC HzJ).
    - pose proof (det_run_runN_app _ _ _ _ _ HdA HdB) as DB.
      pose proof (det_run_runN_app _ _ _ _ _ DB HdL) as DL.
      pose proof (det_run_runN_app _ _ _ _ _ DL HdJ) as DJ.
      exact (chain_seq md (2 + 3 + 1 + 1) 1 mp mpJ DJ
               (chain_seq md (2 + 3 + 1) 1 mp mpL DL
                  (chain_seq md (2 + 3) 1 mp mpB DB (chain_seq md 2 3 mp mpA HdA HMA HMB)
                     (chain_one md mpB (proj2 (proj2 RB))))
                  (chain_one md mpL (proj2 (proj2 RL))))
               HMC).
    - subst lC. cbn [run_red fold_left red]. rewrite (gs_other _ 17 8) by lia.
      subst sJ. rewrite getr_mkstset_o by lia. exact H8L.
    - subst lC. cbn [run_red fold_left red]. rewrite (gs_other _ 17 1) by lia.
      subst sJ. rewrite getr_mkstset_s by lia. rewrite HpcL, zadd_zreg. reflexivity.
    - reflexivity.
  Qed.
End Rest.

Print Assumptions main_rest_prod.
