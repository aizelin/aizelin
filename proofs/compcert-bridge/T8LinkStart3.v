(** * T8 (lot a4, EcallLink) : l'état réduit de départ en relation avec la machine réelle

    DÉMONTRÉ.  Pour toute machine réelle [b] dont la mémoire vérifie [UEnv] (code des deux programmes, RAM utilisateur, [msg]),
    [reduce b] est en relation [Rm DomU] avec [b], vérifie [Rz] ([start_rm]) ; ses octets de [msg] sont ceux de [T8Producer.bytes_msg]
    ([start_msg]) ; avec [pc b = 0x2000], les trois pas du crt0 depuis [reduce b] mènent à un état qui vérifie [srel] et [mrel] de
    l'exécution de [main] ([prod_link], [T8LinkStart2.prod_start]).

    NON FAIT : le départ du consommateur (même énoncé avec [cons_start]) ; [Dyn] relié à l'état concret (lot d) ; le segment
    (lots b, c). *)
From Coq Require Import ZArith List Lia Bool.
Require Import coqutil.Byte coqutil.Map.Interface.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MaterializeRiscvProgram.
Require Import KCompile processor.KernelProgs processor.KernelUProd.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8Ext t8.T8Run2 t8.T8Real t8.T8Kernel t8.T8KernelSp t8.T8LinkStart2.
Require Import t8.T8Producer t8.T8Prod t8.T8Consumer t8.T8Cons.
Require Import compcert.common.Globalenvs compcert.common.Memory.
Import ListNotations.
Local Open Scope Z_scope.
Section Link.
  Context {mmio_spec : MMIOSpec}.

  Lemma start_rm (b : RiscvMachine.RiscvMachine) c xa h :
    UEnv c (RiscvMachine.getMem b) xa h ->
    Rm (Mem := KCompile.mem32) (Regs := KCompile.localsL32) DomU (reduce b) b /\ Rz (reduce b).
  Proof.
    intros H. pose proof H as H'. destruct H' as (_ & _ & _ & _ & _ & RM & _).
    apply reduce_Rm. intros a Ha.
    assert (Hn : map.get (RiscvMachine.getMem b) a <> None).
    { destruct Ha as [Ha|Ha]; [exact (RM a Ha) | exact (UEnv_code_mapped _ _ _ _ H a Ha)]. }
    destruct (map.get (RiscvMachine.getMem b) a) as [y|]; [exists y; reflexivity | exfalso; apply Hn; reflexivity].
  Qed.
  Lemma start_msg (b : RiscvMachine.RiscvMachine) c xa h :
    UEnv c (RiscvMachine.getMem b) xa h ->
    forall o, 0 <= o < 21 -> rdb (reduce b) (ZToReg (8352 + o)) = nth (Z.to_nat o) T8Producer.bytes_msg 0.
  Proof.
    intros H o Ho. destruct H as (_ & _ & _ & Hm & H0 & _).
    assert (Hk : Memory.load_Z (RiscvMachine.getMem b) (pcZ (0x20a0 + o)) 1 = Some (msgz o)).
    { destruct (Z.eq_dec o 20) as [->|N]; [|apply Hm; lia].
      rewrite (Hm 20 ltac:(lia)). reflexivity. }
    destruct (byte_of_load1 _ _ _ Hk) as (y & Hy & Hz).
    assert (Hmz : msgz o = nth (Z.to_nat o) T8Producer.bytes_msg 0) by (unfold msgz, msg_z; reflexivity).
    unfold rdb, reduce. cbn [regs].
    rewrite unsigned_zreg. rewrite (Z.mod_small (8352 + o) 4294967296) by lia.
    assert (E1 : MB + (8352 + o) <? 32 = false) by (apply Z.ltb_ge; unfold MB; lia).
    assert (E2 : MB + (8352 + o) <? MB = false) by (apply Z.ltb_ge; lia).
    rewrite E1, E2.
    replace (MB + (8352 + o) - MB) with (8352 + o) by lia.
    assert (Ha : (ZToReg (8352 + o) : W) = pcZ (0x20a0 + o)) by (unfold pcZ; f_equal; lia).
    rewrite Ha, Hy. rewrite unsigned_zreg. rewrite Z.mod_small; [|pose proof (byte.unsigned_range y); lia].
    rewrite <- Hmz, Hz. reflexivity.
  Qed.
  Theorem prod_link (Hp : Archi.ptr64 = false) (m0 : Memory.Mem.mem) (Hm0 : Genv.init_mem (T8Prod.prog Hp) = Some m0)
    (b : RiscvMachine.RiscvMachine) c xa h
    (HU : UEnv c (RiscvMachine.getMem b) xa h) (Hpc : RiscvMachine.getPc b = pcZ 0x2000) :
    Rm (Mem := KCompile.mem32) (Regs := KCompile.localsL32) DomU (reduce b) b /\ Rz (reduce b) /\
    T8Sim.step (Auipc 2 16384) (reduce b) (fun s1 => T8Sim.step (Addi 2 2 0) s1 (fun s2 => T8Sim.step (Jal 1 16) s2 (fun s3 =>
       srel (laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr) T8Prod.rs0 s3 /\
       mrel (laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr) m0 s3))).
  Proof.
    destruct (start_rm b c xa h HU) as (R1 & R2). refine (conj R1 (conj R2 _)).
    exact (T8LinkStart2.prod_start Hp m0 Hm0 (reduce b) Hpc (start_msg b c xa h HU)).
  Qed.

  Theorem cons_link (Hp : Archi.ptr64 = false) (m0 : Memory.Mem.mem) (Hm0 : Genv.init_mem (T8Cons.prog Hp) = Some m0)
    (b : RiscvMachine.RiscvMachine) c xa h
    (HU : UEnv c (RiscvMachine.getMem b) xa h) (Hpc : RiscvMachine.getPc b = pcZ 0x3000) :
    Rm (Mem := KCompile.mem32) (Regs := KCompile.localsL32) DomU (reduce b) b /\ Rz (reduce b) /\
    T8Sim.step (Auipc 2 20480) (reduce b) (fun s1 => T8Sim.step (Addi 2 2 0) s1 (fun s2 => T8Sim.step (Jal 1 16) s2 (fun s3 =>
       srel (laddr T8Cons.bmain 12312 (T8Consumer.code_main Hp) T8Cons.symaddr) T8Cons.rs0 s3 /\
       mrel (laddr T8Cons.bmain 12312 (T8Consumer.code_main Hp) T8Cons.symaddr) m0 s3))).
  Proof.
    destruct (start_rm b c xa h HU) as (R1 & R2). refine (conj R1 (conj R2 _)).
    exact (T8LinkStart2.cons_start Hp m0 Hm0 (reduce b) Hpc).
  Qed.
End Link.
Print Assumptions start_rm.
Print Assumptions start_msg.
Print Assumptions prod_link.
Print Assumptions cons_link.