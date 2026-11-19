(** * T8 : le contrat de l'[ecall] côté simulation, à l'état [s'] du segment réel

    [prod_ecall_sim_real] : pour une machine réelle [b] d'environnement utilisateur [UEnv c … h] au [pc] 0x2000, l'état réduit
    [s' = fold_left redS prod16 (reduce b)] (celui que [T8LinkSegMain11.segment_main_prod] donne à l'[ecall] de [sys_send])
    vérifie [Rz s'] et, pour tout [w] et tout [s1] tel que [ecall_contract_at addrf (mD m0) s' w s1], le [jalr] de retour du
    segment mène de [s1] à un état qui vérifie [srel Qend], [mrel (mD m0)] et [Rz] : c'est ce que fournissent la liste explicite
    de segments de [T8FirstSeg.prod_first_seg] et [T8SegI] ; le contrat du noyau sur le même [s'] ([EcallLink s' m]) s'y branche
    donc sans passer par l'existentielle de [sim_runx_cz]. *)
From Coq Require Import ZArith List Lia Bool.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO.
Require Import processor.KernelProgs processor.KernelUProd processor.KernelPmpProc processor.KernelPmpSnip processor.KernelUSysR.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8Run2 t8.T8Real t8.T8Kernel t8.T8KernelSp t8.T8ExtConf t8.T8RzRun2.
Require Import t8.T8Producer t8.T8Prod t8.T8StepsRed t8.T8SegI t8.T8FirstSeg t8.T8LinkStart3 t8.T8Conf t8.T8End.
Require Import compcert.common.Globalenvs compcert.common.Memory.
Import ListNotations.
Local Open Scope Z_scope.

Section Real.
  Context {mmio_spec : MMIOSpec}.

  Theorem prod_ecall_sim_real (Hp : Archi.ptr64 = false) (m0 : Memory.Mem.mem) (Hm0 : Genv.init_mem (T8Prod.prog Hp) = Some m0)
    (b : RiscvMachine.RiscvMachine) c xa h
    (HU : UEnv c (RiscvMachine.getMem b) xa h) (Hpc : RiscvMachine.getPc b = pcZ 0x2000) (w : W) :
    Rz (fold_left (fun s i => redS i s) prod16 (reduce b)) /\
    forall s1, ecall_contract_at (laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr) (T8Prod.mD m0)
                 (fold_left (fun s i => redS i s) prod16 (reduce b)) w s1 ->
      T8Sim.step (Jalr 0 1 0) s1 (PostF Hp m0).
  Proof.
    destruct (start_rm b c xa h HU) as (_ & Hz).
    assert (Hpcs : pc (reduce b) = ZToReg 8192) by (unfold reduce; cbn [pc]; rewrite Hpc; reflexivity).
    exact (prod_ecall_sim_from_reset Hp m0 Hm0 w (reduce b) Hpcs (start_msg b c xa h HU) Hz).
  Qed.

  Print Assumptions prod_ecall_sim_real.

  (** La mémoire de CompCert au premier [ecall] est confinée ([Vinv_D] puis [confined_prod]) : le contrat du noyau
      [ecall_contract_conf] donne donc le contrat par mémoire, et le retour du segment. *)
  Theorem prod_first_round_sim (Hp : Archi.ptr64 = false) (m0 : Memory.Mem.mem) (Hm0 : Genv.init_mem (T8Prod.prog Hp) = Some m0)
    (b : RiscvMachine.RiscvMachine) c xa h
    (HU : UEnv c (RiscvMachine.getMem b) xa h) (Hpc : RiscvMachine.getPc b = pcZ 0x2000) (w : W) (s2 : st)
    (Hk : ecall_contract_conf (Confined (fun a => OwnSt cfgP0 a \/ CodeReg a)
                                 (laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr))
            (laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr)
            (fold_left (fun s i => redS i s) prod16 (reduce b)) w s2) :
    T8Sim.step (Jalr 0 1 0) s2 (PostF Hp m0).
  Proof.
    destruct (prod_ecall_sim_real Hp m0 Hm0 b c xa h HU Hpc w) as (_ & Hs).
    apply Hs. exact (ecall_contract_at_of_conf _ _ _ _ _ _ (T8Conf.confined_prod Hp (T8Prod.mD m0) (T8Prod.Vinv_D Hp m0 Hm0)) Hk).
  Qed.

  Print Assumptions prod_first_round_sim.
End Real.
