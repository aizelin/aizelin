(** * T8 (point (c) d'EcallLink) : [uses_nostore] des instructions du crt0 ([auipc], [addi], [jal]) et de leur fuite

    Hypothèses [HNS] / [HNL] de [T8LinkPriv8.det_run1_priv_ns] pour les trois instructions du crt0 : ni le pas
    [execute i] ni le programme de fuite n'émettent de primitive d'écriture. *)
From Coq Require Import ZArith List Lia Bool.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Spec.LeakageOfInstr riscv.Platform.MetricLogging riscv.Platform.Run.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO.
Require Import processor.PrivPlatform processor.PmpSpec.
Require Import coqutil.Map.Memory.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Link t8.T8Real t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv2 t8.T8LinkPriv3
  t8.T8LinkPriv4 t8.T8LinkPriv6 t8.T8LinkPriv7 t8.T8LinkPriv8 t8.T8LinkPrivG t8.T8LinkPrivG2.
Require t8.T8LinkCrt0 t8.T8RzRun.
Import ListNotations.
Local Open Scope Z_scope.

Section NS.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  Ltac ns := unfold leakage_of_instr; cbv [ExecuteI.execute]; cbn;
    repeat first [ exact I | split | intros ? | (match goal with |- uses_nostore (if ?c then _ else _) => destruct c; cbn [uses_nostore nostore snd] end) ].

  Lemma ns_exec_auipc rd imm : uses_nostore (@ExecuteI.execute Mt W _ _ _ _ (Auipc rd imm)).
  Proof. ns. Qed.
  Lemma ns_exec_addi rd rs imm : uses_nostore (@ExecuteI.execute Mt W _ _ _ _ (Addi rd rs imm)).
  Proof. ns. Qed.
  Lemma ns_exec_jal rd imm : uses_nostore (@ExecuteI.execute Mt W _ _ _ _ (Jal rd imm)).
  Proof. ns. Qed.
  Lemma ns_leak_auipc rd imm : uses_nostore (leakage_of_instr (Machine.getRegister : Z -> Mt W) (IInstruction (Auipc rd imm))).
  Proof. ns. Qed.
  Lemma ns_leak_addi rd rs imm : uses_nostore (leakage_of_instr (Machine.getRegister : Z -> Mt W) (IInstruction (Addi rd rs imm))).
  Proof. ns. Qed.
  Lemma ns_leak_jal rd imm : uses_nostore (leakage_of_instr (Machine.getRegister : Z -> Mt W) (IInstruction (Jal rd imm))).
  Proof. ns. Qed.
End NS.

Print Assumptions ns_exec_jal.

Local Arguments det_run : simpl never.

Section Seg.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  (** Le crt0 depuis une machine privilégiée dont seuls le code initial, les xaddrs et la garde de fetch sont donnés :
      aucune hypothèse sur les machines intermédiaires. *)
  Theorem segment_crt0_free Dom cs md base imm off
    (Hb : 0 <= base) (Hbo : base + 8 + off < 4294967296) (Hn : 0 <= base + 8 + off) (Hal : (base + 8 + off) mod 4 = 0)
    (Hbase : base + 8 < 4294967296)
    s (mp: MPrivMachine) (Hpc : pc s = ZToReg base) (R: Rpm Dom cs md (start s) mp)
    (w0 w1 w2 : W)
    (Hd0 : decode RV32IM (Zmod.unsigned w0) = IInstruction (Auipc 2 imm))
    (Hd1 : decode RV32IM (Zmod.unsigned w1) = IInstruction (Addi 2 2 0))
    (Hd2 : decode RV32IM (Zmod.unsigned w2) = IInstruction (Jal 1 off))
    (HL0 : load_Z (getMem (getMachine (mpbase mp))) (ZToReg base) 4 = Some (Zmod.unsigned w0))
    (HL1 : load_Z (getMem (getMachine (mpbase mp))) (ZToReg (base + 4)) 4 = Some (Zmod.unsigned w1))
    (HL2 : load_Z (getMem (getMachine (mpbase mp))) (ZToReg (base + 8)) 4 = Some (Zmod.unsigned w2))
    (HX0 : isXAddr4 (ZToReg base) (getXAddrs (getMachine (mpbase mp))))
    (HX1 : isXAddr4 (ZToReg (base + 4)) (getXAddrs (getMachine (mpbase mp))))
    (HX2 : isXAddr4 (ZToReg (base + 8)) (getXAddrs (getMachine (mpbase mp))))
    (HG0 : pmp_gate Fetch cs md (ld_access Fetch) (regToZ_unsigned (ZToReg base)) 4 = true)
    (HG1 : pmp_gate Fetch cs md (ld_access Fetch) (regToZ_unsigned (ZToReg (base + 4))) 4 = true)
    (HG2 : pmp_gate Fetch cs md (ld_access Fetch) (regToZ_unsigned (ZToReg (base + 8))) 4 = true) :
    exists mp', det_run interp_action_priv (runN 3) mp tt mp' /\ same_base mp mp' /\
      exists s', Rpm Dom cs md (start s') mp' /\
        (pc s' = ZToReg (base + 8 + off) /\ npc s' = ZToReg (base + 8 + off) /\
         regs s' 1 = ZToReg (base + 12) /\ regs s' 2 = ZToReg (base + imm) /\
         forall x, x <> 1 -> x <> 2 -> regs s' x = regs s x).
  Proof.
    pose proof (T8LinkCrt0.crt0_steps s base imm off Hb Hbo Hn Hal Hpc) as Hc.
    set (Phi := fun s3 : st => pc s3 = ZToReg (base + 8 + off) /\ npc s3 = ZToReg (base + 8 + off) /\
         regs s3 1 = ZToReg (base + 12) /\ regs s3 2 = ZToReg (base + imm) /\
         forall x, x <> 1 -> x <> 2 -> regs s3 x = regs s x).
    change (T8Sim.step (Auipc 2 imm) s (fun s1 => T8Sim.step (Addi 2 2 0) s1 (fun s2 => T8Sim.step (Jal 1 off) s2 Phi))) in Hc.
    rewrite step_auipc in Hc. cbv beta in Hc. rewrite step_addi in Hc. cbv beta in Hc.
    set (s1 := adv (setr s 2 (Utility.add (ZToReg imm) (pc s)))) in *.
    set (s2 := adv (setr s1 2 (Utility.add (getr s1 2) (ZToReg 0)))) in *.
    assert (Hp1 : pc s1 = ZToReg (base + 4)).
    { subst s1. unfold adv. cbn [pc]. rewrite pc_setr. rewrite Hpc, T8LinkCrt0.zadd_zreg. reflexivity. }
    assert (Hp2 : pc s2 = ZToReg (base + 8)).
    { subst s2. unfold adv. cbn [pc]. rewrite pc_setr. rewrite Hp1, T8LinkCrt0.zadd_zreg. f_equal. lia. }
    (* pc de la machine = pc de l'état réduit *)
    assert (Hpcb : forall ss mm, Rpm Dom cs md (start ss) mm -> getPc (getMachine (mpbase mm)) = pc ss).
    { intros ss mm (Rm0 & _). destruct Rm0 as (_ & Hpp & _). cbn [pc start] in Hpp. symmetry. exact Hpp. }
    (* pas 1 *)
    assert (Hpc0 : getPc (getMachine (mpbase mp)) = ZToReg base) by (rewrite (Hpcb s mp R); exact Hpc).
    destruct (det_run1_priv_ns Dom cs md (Auipc 2 imm) w0 s mp (fun s' => s' = s1) R Hd0
                (eq_ind_r (fun x => load_Z _ x 4 = _) HL0 Hpc0)
                (eq_ind_r (fun x => isXAddr4 x _) HX0 Hpc0)
                (eq_ind_r (fun x => pmp_gate Fetch cs md (ld_access Fetch) (regToZ_unsigned x) 4 = true) HG0 Hpc0)
                (leakP_auipc Dom cs md 2 imm (start s))
                ltac:(apply stepGP_auipc; [lia | rewrite step_auipc; cbv beta; reflexivity])
                (ns_leak_auipc 2 imm) (ns_exec_auipc 2 imm))
      as (mp1 & Hdr1 & Hb1 & s1' & R1 & Es1). subst s1'.
    (* pas 2 *)
    assert (Hpc1 : getPc (getMachine (mpbase mp1)) = ZToReg (base + 4)) by (rewrite (Hpcb s1 mp1 R1); exact Hp1).
    destruct Hb1 as [Hm1 Hx1].
    destruct (det_run1_priv_ns Dom cs md (Addi 2 2 0) w1 s1 mp1 (fun s' => s' = s2) R1 Hd1
                (eq_ind_r (fun x => load_Z _ x 4 = _) (eq_ind_r (fun m => load_Z m _ 4 = _) HL1 Hm1) Hpc1)
                (eq_ind_r (fun x => isXAddr4 x _) (eq_ind_r (fun m => isXAddr4 _ m) HX1 Hx1) Hpc1)
                (eq_ind_r (fun x => pmp_gate Fetch cs md (ld_access Fetch) (regToZ_unsigned x) 4 = true) HG1 Hpc1)
                (leakP_addi Dom cs md 2 2 0 (start s1))
                ltac:(apply stepGP_addi; [lia | lia | rewrite step_addi; cbv beta; reflexivity])
                (ns_leak_addi 2 2 0) (ns_exec_addi 2 2 0))
      as (mp2 & Hdr2 & Hb2 & s2' & R2 & Es2). subst s2'.
    (* pas 3 *)
    assert (Hpc2 : getPc (getMachine (mpbase mp2)) = ZToReg (base + 8)) by (rewrite (Hpcb s2 mp2 R2); exact Hp2).
    destruct Hb2 as [Hm2 Hx2].
    destruct (det_run1_priv_ns Dom cs md (Jal 1 off) w2 s2 mp2 Phi R2 Hd2
                (eq_ind_r (fun x => load_Z _ x 4 = _) (eq_ind_r (fun m => load_Z m _ 4 = _) (eq_ind_r (fun m => load_Z m _ 4 = _) HL2 Hm1) Hm2) Hpc2)
                (eq_ind_r (fun x => isXAddr4 x _) (eq_ind_r (fun m => isXAddr4 _ m) (eq_ind_r (fun m => isXAddr4 _ m) HX2 Hx1) Hx2) Hpc2)
                (eq_ind_r (fun x => pmp_gate Fetch cs md (ld_access Fetch) (regToZ_unsigned x) 4 = true) HG2 Hpc2)
                (leakP_jal Dom cs md 1 off (start s2))
                ltac:(apply stepGP_jal; [lia | exact Hc])
                (ns_leak_jal 1 off) (ns_exec_jal 1 off))
      as (mp3 & Hdr3 & Hb3 & s3 & R3 & HPhi).
    exists mp3. split.
    - cbn [runN]. apply det_run_bind. exists tt, mp1. split; [exact Hdr1|].
      apply det_run_bind. exists tt, mp2. split; [exact Hdr2|].
      apply det_run_bind. exists tt, mp3. split; [exact Hdr3|].
      unfold det_run. cbn. split; reflexivity.
    - split.
      + exact (same_base_trans _ _ _ (same_base_trans _ _ _ ltac:(split; [exact Hm1 | exact Hx1]) ltac:(split; [exact Hm2 | exact Hx2])) Hb3).
      + exists s3. split; assumption.
  Qed.
End Seg.

Print Assumptions segment_crt0_free.

