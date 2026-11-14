(** * T8 (point (c) d'EcallLink) : le crt0 comme premier segment concret de [xs_runN_unique]

    [segment_crt0] : [xs_runN_unique] (T8LinkPriv6.v) instancié sur la liste [auipc sp, imm ; addi sp, sp, 0 ; jal ra, off]
    (les trois instructions du crt0 de l'image, T8LinkCrt0.v) à partir d'un état réduit [s] de [pc] égal à la base : la
    machine privilégiée à métriques [mp], en relation [Rpm] avec [start s], exécute [runN 3] de façon déterministe, son
    unique résultat vérifie [Inv] et est en relation [Rpm] avec un état réduit [s'] dont [pc], [npc], [ra], [sp] et les
    autres registres sont ceux de [crt0_steps].

    Hypothèses nommées (non démontrées ici) : [Inv] abstrait, sa conservation [Hcons] par un pas de [run1] sur le code, et
    [Hcode] : sous [Inv], le mot au [pc] est l'encodage de l'instruction attendue, l'adresse est exécutable et la PMP laisse
    passer le fetch ([CodeAtP]).  Les trois instructions n'accèdent à aucune donnée : pas de garde PMP de lecture ou
    d'écriture. *)
From Coq Require Import ZArith List Lia Bool.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Platform.MetricLogging riscv.Platform.Run riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO.
Require Import processor.PrivPlatform processor.PmpSpec.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Link t8.T8Real t8.T8LinkDet t8.T8LinkPriv
  t8.T8LinkPriv4 t8.T8LinkPrivG t8.T8LinkPrivG2 t8.T8LinkPriv6.
Require t8.T8LinkCrt0 t8.T8RzRun.
Import ListNotations.
Local Open Scope Z_scope.

Section Crt0.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  Theorem segment_crt0 Dom cs md (Inv: MPrivMachine -> Prop)
    (Hcons: forall i mp mp1, Inv mp -> CodeAtP cs md mp i ->
       det_run interp_action_priv (riscv.Platform.Run.run1 RV32IM : Mt unit) mp tt mp1 -> Inv mp1)
    base imm off
    (Hcode: forall mp s0 i, Inv mp -> Rpm Dom cs md (start s0) mp ->
       ((pc s0 = ZToReg base /\ i = Auipc 2 imm) \/ (pc s0 = ZToReg (base + 4) /\ i = Addi 2 2 0) \/
        (pc s0 = ZToReg (base + 8) /\ i = Jal 1 off)) -> CodeAtP cs md mp i)
    (Hb : 0 <= base) (Hbo : base + 8 + off < 4294967296) (Hn : 0 <= base + 8 + off) (Hal : (base + 8 + off) mod 4 = 0)
    s (mp: MPrivMachine) (Hpc : pc s = ZToReg base) (R: Rpm Dom cs md (start s) mp) (HI: Inv mp) :
    exists mp', det_run interp_action_priv (runN 3) mp tt mp' /\ Inv mp' /\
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
    apply (xs_runN_unique Dom cs md Inv Hcons
             [IInstruction (Auipc 2 imm); IInstruction (Addi 2 2 0); IInstruction (Jal 1 off)] s mp (fun s3 _ => Phi s3) R HI).
    cbn [segP].
    assert (HC0 : CodeAtP cs md mp (Auipc 2 imm)) by (apply (Hcode mp s (Auipc 2 imm) HI R); left; split; [exact Hpc | reflexivity]).
    refine (conj HC0 (conj (leakP_auipc Dom cs md 2 imm (start s)) _)).
    apply stepGP_auipc; [lia|]. rewrite step_auipc. cbv beta.
    intros mp1 Hd1 R1. pose proof (Hcons _ _ _ HI HC0 Hd1) as HI1. cbn [segP].
    assert (HC1 : CodeAtP cs md mp1 (Addi 2 2 0)) by (apply (Hcode mp1 s1 (Addi 2 2 0) HI1 R1); right; left; split; [exact Hp1 | reflexivity]).
    refine (conj HC1 (conj (leakP_addi Dom cs md 2 2 0 (start s1)) _)).
    apply stepGP_addi; [lia | lia |]. rewrite step_addi. cbv beta.
    intros mp2 Hd2 R2. pose proof (Hcons _ _ _ HI1 HC1 Hd2) as HI2. cbn [segP].
    assert (HC2 : CodeAtP cs md mp2 (Jal 1 off)) by (apply (Hcode mp2 s2 (Jal 1 off) HI2 R2); right; right; split; [exact Hp2 | reflexivity]).
    refine (conj HC2 (conj (leakP_jal Dom cs md 1 off (start s2)) _)).
    apply stepGP_jal; [lia|].
    refine (T8RzRun.step_mono _ _ _ _ _ Hc). intros s3 H3 mp3 Hd3 R3. exact H3.
  Qed.
End Crt0.

Print Assumptions segment_crt0.
