(** * T8 (point (c) d'EcallLink) : le début de [main_path_prod] (les deux [addi] et les trois [sw] du prologue)

    [main_prefix_prod] : de l'arrivée dans [main] ([pc s0 = 0x2018], [sp = 0x6000]) : les 5 premiers pas
    ([Addi 30 2 0 ; Addi 2 2 (-16) ; Sw 2 30 0 ; Sw 2 1 4 ; Sw 2 8 8]) sont déterministes
    ([det_run … (runN 5)]), conservent [code_inv mem0 xa0] et mènent à un état réduit [s'] en relation [Rpm] avec
    [pc s' = 0x202c] ; les registres de [s'] sont ceux de [s2 = run_red [Addi 30 2 0; Addi 2 2 (-16)] s0].
    Les gardes sont des hypothèses : domaine de la pile ([HDst]), garde PMP d'écriture de la pile ([HGst]),
    mots du code ([FetchOK]) ; [T8LinkSegMain10] les décharge depuis [UEnv] ([DomU], [pmp_gate_stack]). *)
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
  t8.T8LinkSegMain8 t8.T8LinkSegModes t8.T8Kernel t8.T8Rz t8.T8LinkSegRz.
Import ListNotations.
Local Open Scope Z_scope.

Section Prefix.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.

  Definition swst (t : st) (ra rb imm : Z) : st :=
    adv (storew t (Utility.add (getr t ra) (ZToReg imm)) (@Utility.regToInt32 W _ (getr t rb))).

  Lemma swst_getr t ra rb imm r : 0 <= r < 32 -> getr (swst t ra rb imm) r = getr t r.
  Proof.
    intros H. unfold swst. rewrite getr_adv. apply getr_storew. unfold MB. lia.
  Qed.

  Lemma swst_pc t ra rb imm a : pc t = ZToReg a -> pc (swst t ra rb imm) = ZToReg (a + 4).
  Proof.
    intros H. unfold swst. rewrite pc_adv, pc_storew, H. apply zadd_zreg.
  Qed.

  Lemma Rz_swst t ra rb imm : Rz t -> Rz (swst t ra rb imm).
  Proof. intros H. unfold swst. apply Rz_adv. apply Rz_storew. exact H. Qed.

  Lemma rtz_unsigned (x : W) : regToZ_unsigned x = Zmod.unsigned x.
  Proof. reflexivity. Qed.

  Lemma addr_unsigned (t : st) imm i :
    getr t 2 = ZToReg 0x5ff0 -> 0 <= imm <= 8 -> 0 <= i < 4 ->
    Zmod.unsigned (Zmod.add (Utility.add (getr t 2) (ZToReg imm)) (bits.of_Z 32 i)) = 0x5ff0 + imm + i.
  Proof.
    intros H Himm Hi. rewrite H. rewrite zadd_zreg.
    rewrite unsigned_add_small by (first [lia | (rewrite unsigned_zreg; rewrite Z.mod_small by lia; lia)]).
    rewrite unsigned_zreg. rewrite Z.mod_small by lia. reflexivity.
  Qed.

  Lemma addr_unsigned1 (t : st) imm :
    getr t 2 = ZToReg 0x5ff0 -> 0 <= imm <= 8 ->
    Zmod.unsigned (Utility.add (getr t 2) (ZToReg imm)) = 0x5ff0 + imm.
  Proof.
    intros H Himm. rewrite H. rewrite zadd_zreg. rewrite unsigned_zreg. apply Z.mod_small. lia.
  Qed.

  (** Un [sw 2, rb, imm] du prologue, avec la pile [0x5ff0..0x5ffc]. *)
  Lemma sw_stack Dom cs md (mem0 : Mem) xa0 rb imm a s (mp : MPrivMachine)
    (HDst : forall x : W, 0x4000 <= Zmod.unsigned x < 0x6000 -> Dom x)
    (HGst : forall addr, 0x4000 <= addr -> addr + 4 <= 0x6000 -> pmp_gate Execute cs md Store addr 4 = true) :
    0 <= rb < 32 -> 0 <= imm <= 8 -> 0x2000 <= a -> a + 4 <= 0x3000 -> pc s = ZToReg a -> getr s 2 = ZToReg 0x5ff0 ->
    Rpm Dom cs md (start s) mp -> code_inv mem0 xa0 mp -> FetchOK cs md mem0 xa0 a (Sw 2 rb imm) ->
    exists mp', det_run interp_action_priv (runN 1) mp tt mp' /\ code_inv mem0 xa0 mp' /\
      Rpm Dom cs md (start (swst s 2 rb imm)) mp'.
  Proof.
    intros Hrb Himm Hlo Hhi Hpc Hsp R Hinv HF.
    assert (Hsp' : getr (start s) 2 = ZToReg 0x5ff0) by exact Hsp.
    refine (sw_step Dom cs md mem0 xa0 2 rb imm a s mp ltac:(lia) Hrb Hlo Hhi Hpc R Hinv HF _ _ _).
    - intros i Hi. apply HDst. rewrite (addr_unsigned _ imm (Z.of_nat i) Hsp' Himm ltac:(lia)). lia.
    - rewrite rtz_unsigned, (addr_unsigned1 _ imm Hsp' Himm). apply HGst; lia.
    - intros i Hi. rewrite (addr_unsigned _ imm (Z.of_nat i) Hsp' Himm ltac:(lia)). lia.
  Qed.

  Theorem main_prefix_prod Dom cs md (mem0 : Mem) xa0 (s0 : st) (mp : MPrivMachine)
    (HDst : forall x : W, 0x4000 <= Zmod.unsigned x < 0x6000 -> Dom x)
    (HGst : forall addr, 0x4000 <= addr -> addr + 4 <= 0x6000 -> pmp_gate Execute cs md Store addr 4 = true) :
    pc s0 = ZToReg 0x2018 -> getr s0 2 = ZToReg 0x6000 -> Rz s0 ->
    Rpm Dom cs md (start s0) mp -> code_inv mem0 xa0 mp ->
    FetchAll cs md mem0 xa0 0x2018 [Addi 30 2 0; Addi 2 2 (-16)] ->
    FetchOK cs md mem0 xa0 0x2020 (Sw 2 30 0) -> FetchOK cs md mem0 xa0 0x2024 (Sw 2 1 4) ->
    FetchOK cs md mem0 xa0 0x2028 (Sw 2 8 8) ->
    exists mp' s', det_run interp_action_priv (runN 5) mp tt mp' /\ code_inv mem0 xa0 mp' /\
      Rpm Dom cs md (start s') mp' /\ pc s' = ZToReg 0x202c /\
      (forall r, 0 <= r < 32 -> getr s' r = getr (run_red [Addi 30 2 0; Addi 2 2 (-16)] s0) r) /\ Rz s' /\ ModeChain md 5 mp /\
      s' = swst (swst (swst (run_red [Addi 30 2 0; Addi 2 2 (-16)] s0) 2 30 0) 2 1 4) 2 8 8.
  Proof.
    intros Hpc Hsp HRz R Hinv HF0 HF2 HF3 HF4.
    set (l0 := [Addi 30 2 0; Addi 2 2 (-16)]).
    assert (Hl0 : all_rf l0) by (cbn; repeat split; lia).
    destruct (straight_line Dom cs md mem0 xa0 l0 0x2018 s0 mp Hl0 ltac:(lia) ltac:(cbn; lia) Hpc R Hinv HF0)
      as (mp2 & Hd2 & Hi2 & R2 & HM2).
    set (s2 := run_red l0 s0) in *.
    assert (Hpc2 : pc s2 = ZToReg 0x2020).
    { assert (E1 : pc (red (Addi 30 2 0) s0) = ZToReg (0x2018 + 4)) by (apply red_pc; [cbn; lia | exact Hpc]).
      assert (E2 : pc (red (Addi 2 2 (-16)) (red (Addi 30 2 0) s0)) = ZToReg (0x2018 + 4 + 4)) by (apply red_pc; [cbn; lia | exact E1]).
      exact E2. }
    assert (Hsp2 : getr s2 2 = ZToReg 0x5ff0).
    { subst s2. cbn [run_red fold_left l0 red]. rewrite getr_adv, getr_setr. cbn [Z.eqb Pos.eqb].
      rewrite getr_adv, getr_setr. cbn [Z.eqb Pos.eqb].
      change (getr s0 2) with (getr s0 2) in *. unfold getr in Hsp |- *. cbn [Z.eqb Pos.eqb] in Hsp |- *.
      cbn [regs setr]. cbn [Z.eqb Pos.eqb]. rewrite Hsp. rewrite zadd_zreg. reflexivity. }
    destruct (sw_stack Dom cs md mem0 xa0 30 0 0x2020 s2 mp2 HDst HGst ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hpc2 Hsp2 R2 Hi2 HF2)
      as (mp3 & Hd3 & Hi3 & R3).
    set (s3 := swst s2 2 30 0) in *.
    assert (Hpc3 : pc s3 = ZToReg 0x2024) by exact (swst_pc s2 2 30 0 0x2020 Hpc2).
    assert (Hsp3 : getr s3 2 = ZToReg 0x5ff0) by (subst s3; rewrite swst_getr; [exact Hsp2 | lia]).
    destruct (sw_stack Dom cs md mem0 xa0 1 4 0x2024 s3 mp3 HDst HGst ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hpc3 Hsp3 R3 Hi3 HF3)
      as (mp4 & Hd4 & Hi4 & R4).
    set (s4 := swst s3 2 1 4) in *.
    assert (Hpc4 : pc s4 = ZToReg 0x2028) by exact (swst_pc s3 2 1 4 0x2024 Hpc3).
    assert (Hsp4 : getr s4 2 = ZToReg 0x5ff0) by (subst s4; rewrite swst_getr; [exact Hsp3 | lia]).
    destruct (sw_stack Dom cs md mem0 xa0 8 8 0x2028 s4 mp4 HDst HGst ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hpc4 Hsp4 R4 Hi4 HF4)
      as (mp5 & Hd5 & Hi5 & R5).
    set (s5 := swst s4 2 8 8) in *.
    exists mp5, s5. refine (conj _ (conj Hi5 (conj R5 (conj _ (conj _ (conj _ (conj _ _))))))).
    - exact (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ Hd2 Hd3) Hd4) Hd5).
    - exact (swst_pc s4 2 8 8 0x2028 Hpc4).
    - intros r Hr. subst s5 s4 s3. rewrite !swst_getr by lia. reflexivity.
    - pose proof (Rz_run_red l0 s0 Hl0 HRz) as Hz2.
      subst s5 s4 s3. exact (Rz_swst _ _ _ _ (Rz_swst _ _ _ _ (Rz_swst _ _ _ _ Hz2))).
    - pose proof (det_run_runN_app _ _ _ _ _ Hd2 Hd3) as D3.
      pose proof (det_run_runN_app _ _ _ _ _ D3 Hd4) as D4.
      exact (chain_seq md (2 + 1 + 1) 1 mp mp4 D4
               (chain_seq md (2 + 1) 1 mp mp3 D3 (chain_seq md 2 1 mp mp2 Hd2 HM2 (chain_one md mp2 (proj2 (proj2 R2))))
                  (chain_one md mp3 (proj2 (proj2 R3))))
               (chain_one md mp4 (proj2 (proj2 R4)))).
    - reflexivity.
  Qed.
End Prefix.

Print Assumptions main_prefix_prod.
