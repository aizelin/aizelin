(** * T8 : boucle du producteur, segment S1 (de la reprise après [sys_send] à l'[ecall] de [sys_yield])

    Pas déterministes [jalr_step], [beq_step] (jamais de lecture ni d'écriture mémoire).  [loop_head] : de [pc = 0x2078]
    (l'instruction qui suit l'[ecall] de [sys_send] : [Jalr 0 1 0], [x1 = 0x2048]), 5 pas ([Jalr], [Auipc 12 0], [Addi 12 12 88],
    [Add 15 12 8], [Lbu 14 15 1]) mènent en [pc = 0x2058] avec [x14] = l'octet [msg[k+1]] ([x8 = k]).
    [loop_tail_nz] : si cet octet est non nul, 5 pas ([Beq] non pris, [Addi 8 8 1], [Jal 0 8], [Jal 1 40], [Addi 17 0 0]) mènent en
    [pc = 0x2094] (l'[ecall] de [sys_yield]) avec [x8 = k+1], [x1 = 0x206c], [x17 = 0].
    [loop_tail_z] : si l'octet est nul, 4 pas ([Beq] pris, [Addi 8 0 0], [Jal 1 40], [Addi 17 0 0]) mènent au même [pc] avec [x8 = 0]. *)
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
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Ext t8.T8Real t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv4 t8.T8LinkPrivG t8.T8LinkPrivG2
  t8.T8LinkPriv6 t8.T8LinkPriv7 t8.T8LinkPriv8 t8.T8LinkCrt0 t8.T8Link t8.T8LinkSegMain t8.T8LinkSegMain5 t8.T8LinkSegMain6
  t8.T8LinkSegMain7 t8.T8LinkSegMain9 t8.T8LinkSegMain10 t8.T8LinkSegModes t8.T8Kernel t8.T8Rz t8.T8LinkSegRz t8.T8RzSeg t8.T8StepsRed t8.T8RoundSim.
Import ListNotations.
Local Open Scope Z_scope.

Local Arguments det_run : simpl never.

Section Loop.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  Local Ltac ns := unfold leakage_of_instr; cbv [ExecuteI.execute]; cbn;
    repeat first [ exact I | split | intros ? | (match goal with |- uses_nostore (if ?c then _ else _) => destruct c; cbn [uses_nostore nostore snd] end) ].

  Lemma ns_exec_jalr rd rs imm : uses_nostore (@ExecuteI.execute Mt W _ _ _ _ (Jalr rd rs imm)).
  Proof. ns. Qed.
  Lemma ns_leak_jalr rd rs imm : uses_nostore (leakage_of_instr (Machine.getRegister : Z -> Mt W) (IInstruction (Jalr rd rs imm))).
  Proof. ns. Qed.
  Lemma ns_exec_beq a b imm : uses_nostore (@ExecuteI.execute Mt W _ _ _ _ (Beq a b imm)).
  Proof. ns. all: cbv [when]; ns. Qed.
  Lemma ns_leak_beq a b imm : uses_nostore (leakage_of_instr (Machine.getRegister : Z -> Mt W) (IInstruction (Beq a b imm))).
  Proof. ns. Qed.

  (** [Jalr 0 rs 0] : l'état réduit est celui de [step_jalr0]. *)
  Theorem jalr0_step Dom cs md (mem0 : Mem) xa0 rs a s (mp : MPrivMachine) :
    0 <= rs < 32 ->
    0x2000 <= a -> a + 4 <= 0x3000 -> pc s = ZToReg a -> Rpm Dom cs md (start s) mp -> code_inv mem0 xa0 mp ->
    FetchOK cs md mem0 xa0 a (Jalr 0 rs 0) ->
    Zmod.unsigned (getr s rs) mod 4 = 0 ->
    exists mp', det_run interp_action_priv (runN 1) mp tt mp' /\ code_inv mem0 xa0 mp' /\
      Rpm Dom cs md (start (mkst (regs s) (getr s rs) (getr s rs))) mp'.
  Proof.
    intros H1 Hlo Hhi Hpc R Hinv HF Hal.
    refine (one_step Dom cs md mem0 xa0 (Jalr 0 rs 0) a s _ mp Hlo Hhi Hpc R Hinv HF
              (leakP_jalr Dom cs md 0 rs 0 (start s) H1) (ns_leak_jalr 0 rs 0) (ns_exec_jalr 0 rs 0) _).
    apply stepGP_jalr; [lia | exact H1 | rewrite step_jalr0 by exact Hal; reflexivity].
  Qed.

  Lemma jv_2048 s : getr s 1 = ZToReg 0x2048 -> jv s 1 = ZToReg 0x2048.
  Proof. intros H. unfold jv. rewrite H. vm_compute. reflexivity. Qed.
  Lemma jv_206c s : getr s 1 = ZToReg 0x206c -> jv s 1 = ZToReg 0x206c.
  Proof. intros H. unfold jv. rewrite H. vm_compute. reflexivity. Qed.

  (** [jalr0_step] avec l'état de [step_jalr0_gen] (adresse masquée [jv]) : celui de [redR]. *)
  Theorem jalr0_step_gen Dom cs md (mem0 : Mem) xa0 rs a s (mp : MPrivMachine) :
    0 <= rs < 32 ->
    0x2000 <= a -> a + 4 <= 0x3000 -> pc s = ZToReg a -> Rpm Dom cs md (start s) mp -> code_inv mem0 xa0 mp ->
    FetchOK cs md mem0 xa0 a (Jalr 0 rs 0) ->
    Zmod.unsigned (jv s rs) mod 4 = 0 ->
    exists mp', det_run interp_action_priv (runN 1) mp tt mp' /\ code_inv mem0 xa0 mp' /\
      Rpm Dom cs md (start (mkst (regs s) (jv s rs) (jv s rs))) mp'.
  Proof.
    intros H1 Hlo Hhi Hpc R Hinv HF Hal.
    refine (one_step Dom cs md mem0 xa0 (Jalr 0 rs 0) a s _ mp Hlo Hhi Hpc R Hinv HF
              (leakP_jalr Dom cs md 0 rs 0 (start s) H1) (ns_leak_jalr 0 rs 0) (ns_exec_jalr 0 rs 0) _).
    apply stepGP_jalr; [lia | exact H1 | rewrite step_jalr0_gen by exact Hal; reflexivity].
  Qed.

  (** [Beq a b imm] : le saut éventuel est celui de [step_beq]. *)
  Theorem beq_step Dom cs md (mem0 : Mem) xa0 ra rb imm a s (mp : MPrivMachine) :
    0 <= ra < 32 -> 0 <= rb < 32 ->
    0x2000 <= a -> a + 4 <= 0x3000 -> pc s = ZToReg a -> Rpm Dom cs md (start s) mp -> code_inv mem0 xa0 mp ->
    FetchOK cs md mem0 xa0 a (Beq ra rb imm) ->
    (Utility.reg_eqb (getr s ra) (getr s rb) = true -> Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) ->
    exists mp', det_run interp_action_priv (runN 1) mp tt mp' /\ code_inv mem0 xa0 mp' /\
      Rpm Dom cs md (start (if Utility.reg_eqb (getr s ra) (getr s rb)
                            then mkst (regs s) (Utility.add (pc s) (ZToReg imm)) (Utility.add (pc s) (ZToReg imm))
                            else adv s)) mp'.
  Proof.
    intros H1 H2 Hlo Hhi Hpc R Hinv HF Hal.
    refine (one_step Dom cs md mem0 xa0 (Beq ra rb imm) a s _ mp Hlo Hhi Hpc R Hinv HF
              (leakP_beq Dom cs md ra rb imm (start s) H1 H2) (ns_leak_beq ra rb imm) (ns_exec_beq ra rb imm) _).
    apply stepGP_beq; [exact H1 | exact H2 | rewrite step_beq by exact Hal; cbv beta; destruct (Utility.reg_eqb (getr s ra) (getr s rb)); reflexivity].
  Qed.

  Lemma getr_adv (s : st) r : getr (adv s) r = getr s r.
  Proof. reflexivity. Qed.
  Lemma getr_mkst (s : st) p q r : getr (mkst (regs s) p q) r = getr s r.
  Proof. reflexivity. Qed.

  Lemma u8_zreg v : 0 <= v < 256 -> (@Utility.uInt8ToReg W _ (Zmod.of_Z (2^8) v)) = ZToReg v.
  Proof.
    intros H. f_equal. unfold Utility.uInt8ToReg. simpl.
    rewrite Zmod.unsigned_of_Z. rewrite Z.mod_small by (change (2^8) with 256; lia). reflexivity.
  Qed.

  Theorem loop_head Dom cs md (mem0 : Mem) xa0 (s : st) (mp : MPrivMachine) (k v : Z)
    (HD : Dom (ZToReg (0x20a0 + k + 1)))
    (HG : pmp_gate Execute cs md (ld_access Execute) (0x20a0 + k + 1) 1 = true)
    (Hk : 0 <= k <= 19) (Hv : 0 <= v < 256) :
    pc s = ZToReg 0x2078 -> getr s 1 = ZToReg 0x2048 -> getr s 8 = ZToReg k ->
    rdb s (ZToReg (0x20a0 + k + 1)) = v -> Rz s -> Rpm Dom cs md (start s) mp -> code_inv mem0 xa0 mp ->
    FetchOK cs md mem0 xa0 0x2078 (Jalr 0 1 0) ->
    FetchAll cs md mem0 xa0 0x2048 [Auipc 12 0; Addi 12 12 88; Add 15 12 8] ->
    FetchOK cs md mem0 xa0 0x2054 (Lbu 14 15 1) ->
    exists mp' s', det_run interp_action_priv (runN 5) mp tt mp' /\ code_inv mem0 xa0 mp' /\ Rpm Dom cs md (start s') mp' /\
      pc s' = ZToReg 0x2058 /\ getr s' 14 = ZToReg v /\ getr s' 8 = ZToReg k /\ getr s' 1 = ZToReg 0x2048 /\ Rz s' /\
      ModeChain md 5 mp /\
      s' = fredR [Jalr 0 1 0; Auipc 12 0; Addi 12 12 88; Add 15 12 8; Lbu 14 15 1] s.
  Proof.
    intros Hpc H1 H8 Hb Hz R Hinv FJ FA FL.
    assert (Hjv : jv s 1 = ZToReg 0x2048) by exact (jv_2048 s H1).
    assert (Hal : Zmod.unsigned (jv s 1) mod 4 = 0).
    { rewrite Hjv, unsigned_zreg. rewrite (Z.mod_small 0x2048 4294967296) by lia. reflexivity. }
    destruct (jalr0_step_gen Dom cs md mem0 xa0 1 0x2078 s mp ltac:(lia) ltac:(lia) ltac:(lia) Hpc R Hinv FJ Hal)
      as (mpJ & HdJ & HiJ & RJ).
    set (sJ := mkst (regs s) (jv s 1) (jv s 1)) in *.
    assert (HpcJ : pc sJ = ZToReg 0x2048) by (subst sJ; cbn [pc]; exact Hjv).
    assert (H1J : getr sJ 1 = ZToReg 0x2048) by (subst sJ; rewrite getr_mkst; exact H1).
    assert (H8J : getr sJ 8 = ZToReg k) by (subst sJ; rewrite getr_mkst; exact H8).
    assert (HzJ : Rz sJ) by (subst sJ; exact (Rz_mkst _ _ _ Hz)).
    assert (HbJ : forall x, rdb sJ x = rdb s x) by (intros x; subst sJ; apply rdb_mkst).
    (* Auipc 12 0 ; Addi 12 12 88 ; Add 15 12 8 *)
    set (lA := [Auipc 12 0; Addi 12 12 88; Add 15 12 8]).
    assert (HlA : all_rf lA) by (cbn; repeat split; lia).
    destruct (straight_line Dom cs md mem0 xa0 lA 0x2048 sJ mpJ HlA ltac:(lia) ltac:(cbn; lia) HpcJ RJ HiJ FA)
      as (mpA & HdA & HiA & RA & HMA).
    set (sA := run_red lA sJ) in *.
    assert (HpcA : pc sA = ZToReg 0x2054).
    { assert (E1 : pc (red (Auipc 12 0) sJ) = ZToReg (0x2048 + 4)) by (apply red_pc; [cbn; lia | exact HpcJ]).
      assert (E2 : pc (red (Addi 12 12 88) (red (Auipc 12 0) sJ)) = ZToReg (0x2048 + 4 + 4)) by (apply red_pc; [cbn; lia | exact E1]).
      exact (red_pc (Add 15 12 8) _ _ ltac:(cbn; lia) E2). }
    assert (H15 : getr sA 15 = ZToReg (0x20a0 + k)).
    { subst sA lA. cbn [run_red fold_left red].
      repeat first [rewrite (gs_same _ 15) by lia | rewrite (gs_same _ 12) by lia | rewrite (gs_other _ 12 8) by lia].
      rewrite HpcJ, H8J. rewrite zadd_zreg, zadd_zreg, zadd_zreg. f_equal; lia. }
    assert (H8A : getr sA 8 = ZToReg k).
    { subst sA lA. cbn [run_red fold_left red].
      repeat first [rewrite (gs_other _ 15 8) by lia | rewrite (gs_other _ 12 8) by lia | rewrite (gs_other _ 12 8) by lia]. exact H8J. }
    assert (H1A : getr sA 1 = ZToReg 0x2048).
    { subst sA lA. cbn [run_red fold_left red].
      repeat first [rewrite (gs_other _ 15 1) by lia | rewrite (gs_other _ 12 1) by lia]. exact H1J. }
    assert (HzA : Rz sA) by (subst sA; exact (Rz_run_red lA sJ HlA HzJ)).
    assert (HbA : forall x, rdb sA x = rdb s x).
    { intros x. subst sA lA. cbn [run_red fold_left red].
      repeat first [rewrite rdb_adv | rewrite rdb_setr by (unfold MB; lia)]. apply HbJ. }
    (* Lbu 14 15 1 *)
    assert (Hadr : Utility.add (getr (start sA) 15) (ZToReg 1) = ZToReg (0x20a0 + k + 1)).
    { change (getr (start sA) 15) with (getr sA 15). rewrite H15. rewrite zadd_zreg. f_equal; lia. }
    destruct (lbu_step Dom cs md mem0 xa0 14 15 1 0x2054 sA mpA ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HpcA RA HiA FL
                ltac:(rewrite Hadr; exact HD)
                ltac:(rewrite Hadr, rtz_unsigned, unsigned_zreg; rewrite Z.mod_small by lia; exact HG))
      as (mpL & HdL & HiL & RL).
    set (sL := adv (setr sA 14 (@Utility.uInt8ToReg W _ (Zmod.of_Z (2^8) (rdb sA (Utility.add (getr sA 15) (ZToReg 1))))))) in *.
    exists mpL, sL.
    refine (conj _ (conj HiL (conj RL (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))).
    - exact (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ HdJ HdA) HdL).
    - subst sL. exact (pc_adv_setr _ _ _ 0x2054 HpcA).
    - subst sL. rewrite (gs_same sA 14) by lia.
      assert (Er : rdb sA (Utility.add (getr sA 15) (ZToReg 1)) = v).
      { change (Utility.add (getr sA 15) (ZToReg 1)) with (Utility.add (getr (start sA) 15) (ZToReg 1)). rewrite Hadr, HbA. exact Hb. }
      rewrite Er. apply u8_zreg. exact Hv.
    - subst sL. rewrite (gs_other sA 14 8) by lia. exact H8A.
    - subst sL. rewrite (gs_other sA 14 1) by lia. exact H1A.
    - subst sL. exact (Rz_adv _ (Rz_setr _ 14 _ ltac:(lia) HzA)).
    - pose proof (det_run_runN_app _ _ _ _ _ HdJ HdA) as DA.
      exact (chain_seq md (1 + 3) 1 mp mpA DA
               (chain_seq md 1 3 mp mpJ HdJ (chain_one md mp (proj2 (proj2 R))) HMA)
               (chain_one md mpA (proj2 (proj2 RA)))).
    - subst sL. reflexivity.
  Qed.
  Lemma getr_setr_same (s : st) r v : r <> 0 -> getr (setr s r v) r = v.
  Proof.
    intros H. unfold getr, setr. replace (r =? 0) with false by (symmetry; apply Z.eqb_neq; exact H).
    cbn [regs]. first [reflexivity | rewrite Z.eqb_refl; reflexivity].
  Qed.
  Lemma getr_setr_other (s : st) r r' v : r <> 0 -> r' <> r -> getr (setr s r v) r' = getr s r'.
  Proof.
    intros H H'. unfold getr, setr. replace (r =? 0) with false by (symmetry; apply Z.eqb_neq; exact H).
    cbn [regs]. replace (r' =? r) with false by (symmetry; apply Z.eqb_neq; exact H'). reflexivity.
  Qed.
  Lemma getr_mkst_setr0 (s : st) v p q r : getr (mkst (regs (setr s 0 v)) p q) r = getr s r.
  Proof. unfold getr, setr. cbn. reflexivity. Qed.
  Lemma pc_mkst (s : st) p q : pc (mkst (regs s) p q) = p.
  Proof. reflexivity. Qed.

  Lemma reg_eqb_v0 v : 0 < v < 256 -> Utility.reg_eqb (ZToReg v : W) (ZToReg 0) = false.
  Proof.
    intros H. destruct (Utility.reg_eqb (ZToReg v : W) (ZToReg 0)) eqn:E; [|reflexivity]. exfalso.
    pose proof (proj1 (Zmod.eqb_eq (ZToReg v : W) (ZToReg 0)) E) as Q.
    apply (f_equal Zmod.unsigned) in Q. rewrite !unsigned_zreg in Q. rewrite !Z.mod_small in Q by lia. lia.
  Qed.
  Lemma reg_eqb_00 : Utility.reg_eqb (ZToReg 0 : W) (ZToReg 0) = true.
  Proof. exact (Zmod.eqb_refl _). Qed.

  (** [Jal 1 40] (pc 0x2068, vers [sys_yield]) puis [Addi 17 0 0] : 2 pas jusqu'à l'[ecall] en 0x2094. *)
  Theorem loop_yield Dom cs md (mem0 : Mem) xa0 (s : st) (mp : MPrivMachine) :
    pc s = ZToReg 0x2068 -> Rz s -> Rpm Dom cs md (start s) mp -> code_inv mem0 xa0 mp ->
    FetchOK cs md mem0 xa0 0x2068 (Jal 1 40) -> FetchAll cs md mem0 xa0 0x2090 [Addi 17 0 0] ->
    exists mp' s', det_run interp_action_priv (runN 2) mp tt mp' /\ code_inv mem0 xa0 mp' /\ Rpm Dom cs md (start s') mp' /\
      pc s' = ZToReg 0x2094 /\ getr s' 17 = ZToReg 0 /\ getr s' 1 = ZToReg 0x206c /\
      (forall r, r <> 1 -> r <> 17 -> getr s' r = getr s r) /\ Rz s' /\ ModeChain md 2 mp /\
      s' = fredR [Jal 1 40; Addi 17 0 0] s.
  Proof.
    intros Hpc Hz R Hinv FJ FA.
    assert (Hal : Zmod.unsigned (Utility.add (pc s) (ZToReg 40)) mod 4 = 0).
    { rewrite Hpc, zadd_zreg, unsigned_zreg. rewrite (Z.mod_small (0x2068 + 40) 4294967296) by lia. reflexivity. }
    destruct (jal_step Dom cs md mem0 xa0 1 40 0x2068 s mp ltac:(lia) ltac:(lia) ltac:(lia) Hpc R Hinv FJ Hal)
      as (mpJ & HdJ & HiJ & RJ).
    set (sJ := mkst (regs (setr s 1 (Utility.add (pc s) (ZToReg 4)))) (Utility.add (pc s) (ZToReg 40)) (Utility.add (pc s) (ZToReg 40))) in *.
    assert (HpcJ : pc sJ = ZToReg 0x2090) by (subst sJ; cbn [pc]; rewrite Hpc, zadd_zreg; reflexivity).
    assert (HzJ : Rz sJ) by (subst sJ; exact (Rz_mkst _ _ _ (Rz_setr _ 1 _ ltac:(lia) Hz))).
    set (lC := [Addi 17 0 0]).
    assert (HlC : all_rf lC) by (cbn; repeat split; lia).
    destruct (straight_line Dom cs md mem0 xa0 lC 0x2090 sJ mpJ HlC ltac:(lia) ltac:(cbn; lia) HpcJ RJ HiJ FA)
      as (mpC & HdC & HiC & RC & HMC).
    exists mpC, (run_red lC sJ).
    refine (conj (det_run_runN_app _ _ _ _ _ HdJ HdC) (conj HiC (conj RC (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))).
    - subst lC. cbn [run_red fold_left red]. rewrite pc_adv, pc_setr, HpcJ. rewrite zadd_zreg. reflexivity.
    - subst lC. cbn [run_red fold_left red]. rewrite gs_same by lia. rewrite getr_zero, zadd_zreg. reflexivity.
    - subst lC. cbn [run_red fold_left red]. rewrite gs_other by lia.
      subst sJ. rewrite getr_mkst, getr_setr_same by lia. rewrite Hpc, zadd_zreg. reflexivity.
    - intros r H1 H17. subst lC. cbn [run_red fold_left red]. rewrite gs_other by lia.
      subst sJ. rewrite getr_mkst, getr_setr_other by lia. reflexivity.
    - exact (Rz_run_red lC sJ HlC HzJ).
    - exact (chain_seq md 1 1 mp mpJ HdJ (chain_one md mp (proj2 (proj2 R))) (chain_one md mpJ (proj2 (proj2 RJ)))).
    - reflexivity.
  Qed.

  Theorem loop_tail_nz Dom cs md (mem0 : Mem) xa0 (s : st) (mp : MPrivMachine) (k v : Z) (Hv : 0 < v < 256) :
    pc s = ZToReg 0x2058 -> getr s 14 = ZToReg v -> getr s 8 = ZToReg k -> Rz s -> Rpm Dom cs md (start s) mp -> code_inv mem0 xa0 mp ->
    FetchOK cs md mem0 xa0 0x2058 (Beq 14 0 12) -> FetchAll cs md mem0 xa0 0x205c [Addi 8 8 1] ->
    FetchOK cs md mem0 xa0 0x2060 (Jal 0 8) -> FetchOK cs md mem0 xa0 0x2068 (Jal 1 40) ->
    FetchAll cs md mem0 xa0 0x2090 [Addi 17 0 0] ->
    exists mp' s', det_run interp_action_priv (runN 5) mp tt mp' /\ code_inv mem0 xa0 mp' /\ Rpm Dom cs md (start s') mp' /\
      pc s' = ZToReg 0x2094 /\ getr s' 17 = ZToReg 0 /\ getr s' 8 = ZToReg (k + 1) /\ getr s' 1 = ZToReg 0x206c /\ Rz s' /\
      ModeChain md 5 mp /\
      s' = fredR [Beq 14 0 12; Addi 8 8 1; Jal 0 8; Jal 1 40; Addi 17 0 0] s.
  Proof.
    intros Hpc H14 H8 Hz R Hinv FB FA FJ0 FJ1 FY.
    assert (Hne : Utility.reg_eqb (getr s 14) (getr s 0) = false) by (rewrite H14, getr_zero; exact (reg_eqb_v0 v Hv)).
    destruct (beq_step Dom cs md mem0 xa0 14 0 12 0x2058 s mp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hpc R Hinv FB
                ltac:(rewrite Hne; discriminate))
      as (mpB & HdB & HiB & RB).
    rewrite Hne in RB.
    set (sB := adv s) in *.
    assert (HpcB : pc sB = ZToReg 0x205c) by (subst sB; rewrite pc_adv, Hpc, zadd_zreg; reflexivity).
    assert (H8B : getr sB 8 = ZToReg k) by (subst sB; rewrite getr_adv; exact H8).
    assert (HzB : Rz sB) by (subst sB; exact (Rz_adv _ Hz)).
    set (lA := [Addi 8 8 1]).
    assert (HlA : all_rf lA) by (cbn; repeat split; lia).
    destruct (straight_line Dom cs md mem0 xa0 lA 0x205c sB mpB HlA ltac:(lia) ltac:(cbn; lia) HpcB RB HiB FA)
      as (mpA & HdA & HiA & RA & HMA).
    set (sA := run_red lA sB) in *.
    assert (HpcA : pc sA = ZToReg 0x2060) by (subst sA lA; cbn [run_red fold_left red]; rewrite pc_adv, pc_setr, HpcB, zadd_zreg; reflexivity).
    assert (H8A : getr sA 8 = ZToReg (k + 1)).
    { subst sA lA. cbn [run_red fold_left red]. rewrite gs_same by lia. rewrite H8B. rewrite zadd_zreg. reflexivity. }
    assert (HzA : Rz sA) by (subst sA; exact (Rz_run_red lA sB HlA HzB)).
    (* Jal 0 8 *)
    assert (Hal : Zmod.unsigned (Utility.add (pc sA) (ZToReg 8)) mod 4 = 0).
    { rewrite HpcA, zadd_zreg, unsigned_zreg. rewrite (Z.mod_small (0x2060 + 8) 4294967296) by lia. reflexivity. }
    destruct (jal_step Dom cs md mem0 xa0 0 8 0x2060 sA mpA ltac:(lia) ltac:(lia) ltac:(lia) HpcA RA HiA FJ0 Hal)
      as (mpJ & HdJ & HiJ & RJ).
    set (sJ := mkst (regs (setr sA 0 (Utility.add (pc sA) (ZToReg 4)))) (Utility.add (pc sA) (ZToReg 8)) (Utility.add (pc sA) (ZToReg 8))) in *.
    assert (HpcJ : pc sJ = ZToReg 0x2068) by (subst sJ; cbn [pc]; rewrite HpcA, zadd_zreg; reflexivity).
    assert (H8J : getr sJ 8 = ZToReg (k + 1)) by (subst sJ; rewrite getr_mkst_setr0; exact H8A).
    assert (HzJ : Rz sJ) by (subst sJ; exact (Rz_mkst _ _ _ (Rz_setr _ 0 _ ltac:(lia) HzA))).
    destruct (loop_yield Dom cs md mem0 xa0 sJ mpJ HpcJ HzJ RJ HiJ FJ1 FY)
      as (mpY & sY & HdY & HiY & RY & HpcY & H17 & H1 & Hoth & HzY & HMY & EqY).
    exists mpY, sY.
    refine (conj _ (conj HiY (conj RY (conj HpcY (conj H17 (conj _ (conj H1 (conj HzY (conj _ _))))))))).
    - exact (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ HdB HdA) HdJ) HdY).
    - rewrite (Hoth 8) by lia. exact H8J.
    - pose proof (det_run_runN_app _ _ _ _ _ HdB HdA) as DA.
      pose proof (det_run_runN_app _ _ _ _ _ DA HdJ) as DJ.
      exact (chain_seq md (1 + 1 + 1) 2 mp mpJ DJ
               (chain_seq md (1 + 1) 1 mp mpA DA
                  (chain_seq md 1 1 mp mpB HdB (chain_one md mp (proj2 (proj2 R))) HMA)
                  (chain_one md mpA (proj2 (proj2 RA))))
               HMY).
    - rewrite EqY.
      replace [Beq 14 0 12; Addi 8 8 1; Jal 0 8; Jal 1 40; Addi 17 0 0] with ([Beq 14 0 12; Addi 8 8 1; Jal 0 8] ++ [Jal 1 40; Addi 17 0 0]) by reflexivity.
      rewrite fredR_app. f_equal.
      assert (E1 : redR (Beq 14 0 12) s = adv s) by (unfold redR; rewrite Hne; reflexivity).
      unfold fredR. cbn [fold_left]. rewrite E1. reflexivity.
  Qed.

  Theorem loop_tail_z Dom cs md (mem0 : Mem) xa0 (s : st) (mp : MPrivMachine) :
    pc s = ZToReg 0x2058 -> getr s 14 = ZToReg 0 -> Rz s -> Rpm Dom cs md (start s) mp -> code_inv mem0 xa0 mp ->
    FetchOK cs md mem0 xa0 0x2058 (Beq 14 0 12) -> FetchAll cs md mem0 xa0 0x2064 [Addi 8 0 0] ->
    FetchOK cs md mem0 xa0 0x2068 (Jal 1 40) -> FetchAll cs md mem0 xa0 0x2090 [Addi 17 0 0] ->
    exists mp' s', det_run interp_action_priv (runN 4) mp tt mp' /\ code_inv mem0 xa0 mp' /\ Rpm Dom cs md (start s') mp' /\
      pc s' = ZToReg 0x2094 /\ getr s' 17 = ZToReg 0 /\ getr s' 8 = ZToReg 0 /\ getr s' 1 = ZToReg 0x206c /\ Rz s' /\
      ModeChain md 4 mp /\
      s' = fredR [Beq 14 0 12; Addi 8 0 0; Jal 1 40; Addi 17 0 0] s.
  Proof.
    intros Hpc H14 Hz R Hinv FB FA FJ1 FY.
    assert (Heq : Utility.reg_eqb (getr s 14) (getr s 0) = true) by (rewrite H14, getr_zero; exact reg_eqb_00).
    assert (Hal : Utility.reg_eqb (getr s 14) (getr s 0) = true -> Zmod.unsigned (Utility.add (pc s) (ZToReg 12)) mod 4 = 0).
    { intros _. rewrite Hpc, zadd_zreg, unsigned_zreg. rewrite (Z.mod_small (0x2058 + 12) 4294967296) by lia. reflexivity. }
    destruct (beq_step Dom cs md mem0 xa0 14 0 12 0x2058 s mp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hpc R Hinv FB Hal)
      as (mpB & HdB & HiB & RB).
    rewrite Heq in RB.
    set (sB := mkst (regs s) (Utility.add (pc s) (ZToReg 12)) (Utility.add (pc s) (ZToReg 12))) in *.
    assert (HpcB : pc sB = ZToReg 0x2064) by (subst sB; cbn [pc]; rewrite Hpc, zadd_zreg; reflexivity).
    assert (HzB : Rz sB) by (subst sB; exact (Rz_mkst _ _ _ Hz)).
    set (lA := [Addi 8 0 0]).
    assert (HlA : all_rf lA) by (cbn; repeat split; lia).
    destruct (straight_line Dom cs md mem0 xa0 lA 0x2064 sB mpB HlA ltac:(lia) ltac:(cbn; lia) HpcB RB HiB FA)
      as (mpA & HdA & HiA & RA & HMA).
    set (sA := run_red lA sB) in *.
    assert (HpcA : pc sA = ZToReg 0x2068) by (subst sA lA; cbn [run_red fold_left red]; rewrite pc_adv, pc_setr, HpcB, zadd_zreg; reflexivity).
    assert (H8A : getr sA 8 = ZToReg 0).
    { subst sA lA. cbn [run_red fold_left red]. rewrite gs_same by lia. rewrite getr_zero, zadd_zreg. reflexivity. }
    assert (HzA : Rz sA) by (subst sA; exact (Rz_run_red lA sB HlA HzB)).
    destruct (loop_yield Dom cs md mem0 xa0 sA mpA HpcA HzA RA HiA FJ1 FY)
      as (mpY & sY & HdY & HiY & RY & HpcY & H17 & H1 & Hoth & HzY & HMY & EqY).
    exists mpY, sY.
    refine (conj _ (conj HiY (conj RY (conj HpcY (conj H17 (conj _ (conj H1 (conj HzY (conj _ _))))))))).
    - exact (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ HdB HdA) HdY).
    - rewrite (Hoth 8) by lia. exact H8A.
    - pose proof (det_run_runN_app _ _ _ _ _ HdB HdA) as DA.
      exact (chain_seq md (1 + 1) 2 mp mpA DA
               (chain_seq md 1 1 mp mpB HdB (chain_one md mp (proj2 (proj2 R))) HMA)
               HMY).
    - rewrite EqY.
      replace [Beq 14 0 12; Addi 8 0 0; Jal 1 40; Addi 17 0 0] with ([Beq 14 0 12; Addi 8 0 0] ++ [Jal 1 40; Addi 17 0 0]) by reflexivity.
      rewrite fredR_app. f_equal.
      assert (E1 : redR (Beq 14 0 12) s = mkst (regs s) (Utility.add (pc s) (ZToReg 12)) (Utility.add (pc s) (ZToReg 12))) by (unfold redR; rewrite Heq; reflexivity).
      unfold fredR. cbn [fold_left]. rewrite E1. reflexivity.
  Qed.
End Loop.

Print Assumptions loop_head.
Print Assumptions loop_tail_nz.
Print Assumptions loop_tail_z.
