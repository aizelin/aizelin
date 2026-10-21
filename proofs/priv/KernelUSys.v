(** * J7 : `UT` de tout état utilisateur « sain » du système à deux programmes.

    [USt3 pc r1 r8] : le point de reprise d'un des deux programmes (départ, reprise après un appel système) avec les
    registres dont il dépend.  [user_UT] : de tout état sain, toute exécution utilisateur est sûre jusqu'à un trap,
    pris à un des quatre [ecall] des programmes, avec les registres et l'environnement attendus ([TrapAny]). *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Utility.Encode.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import processor.PmpSpec.
Require Import processor.PrivPlatform.
Require Import processor.CsrSpec.
Require Import processor.KernelTrip.
Require Import processor.KernelMem.
Require Import processor.KernelSaves.
Require Import processor.KernelEntry.
Require Import processor.KernelProgs.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Utility.runsToNonDet.
Require Import riscv.Spec.Primitives.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import processor.KernelModel.
Require Import processor.KernelConf2.
Require Import processor.KernelPhase.
Require Import processor.KernelUT.
Require Import processor.KernelUProd.
Require Import processor.KernelUCons.
Import ListNotations.

Local Open Scope Z_scope.

Section Sys.
  Context {BW: Bitwidth 32}.
  Local Notation word := (bits 32).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  (** Les points de reprise sains : (pc, ra, s0). *)
  Definition USt3 (pc r1 r8: word) : Prop :=
    pc = pcZ 0x2000 \/
    (pc = pcZ 0x2078 /\ r1 = pcZ 0x2048 /\ exists s, r8 = ZToReg s /\ 0 <= s <= 19) \/
    (pc = pcZ 0x2098 /\ r1 = pcZ 0x206c /\ exists s, r8 = ZToReg s /\ 0 <= s <= 19) \/
    pc = pcZ 0x3000 \/
    (pc = pcZ 0x3068 /\ r1 = pcZ 0x3030) \/
    (pc = pcZ 0x3078 /\ r1 = pcZ 0x304c).

  (** Les points d'arrêt : adresse de l'[ecall] et registres. *)
  Definition TrapSite (pcE: Z) (r: Registers) : Prop :=
    (pcE = 0x2074 /\ SendRp r) \/ (pcE = 0x2094 /\ YieldRp r) \/
    (pcE = 0x3064 /\ RecvRp r) \/ (pcE = 0x3074 /\ CYieldRp r).

  Definition TrapAny (h: HW) : MPrivMachine -> Prop :=
    fun t => exists m mc, TrapState h (sP m mc (of_hw h) User) t /\
      exists pcE, m.(RiscvMachine.getPc) = pcZ pcE /\ TrapSite pcE m.(RiscvMachine.getRegs) /\
        UEnv m.(RiscvMachine.getMem) m.(RiscvMachine.getXAddrs) h.

  Lemma TrapAt_any pcE Rp E h t :
    TrapAt pcE Rp E h t -> (forall m x, E m x -> UEnv m x h) -> (forall r, Rp r -> TrapSite pcE r) -> TrapAny h t.
  Proof.
    intros (m & mc & H1 & H2 & H3 & H4) HE HR. exists m, mc. refine (conj H1 _).
    exists pcE. refine (conj H2 (conj (HR _ H3) (HE _ _ H4))).
  Qed.

  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Lemma user_UT regs pc mem xa h :
    UEnv mem xa h -> USt3 pc (getReg regs 1) (getReg regs 8) ->
    UTs (USt pc regs mem xa h) (TrapAny h).
  Proof.
    intros HE H.
    assert (Eq: forall mem0 xa0, UEnv mem0 xa0 h -> forall m x, EqEnv mem0 xa0 m x -> UEnv m x h)
      by (intros; eapply EqEnv_UEnv; eassumption).
    destruct H as [-> | [(-> & Hra & s & Hs & Hr) | [(-> & Hra & s & Hs & Hr) | [-> | [(-> & Hra) | (-> & Hra)]]]]].
    - eapply UTs_weak; [exact (phase_start regs mem xa h HE)|].
      intros t Ht. refine (TrapAt_any _ _ _ _ _ Ht (fun m x H => H) _).
      intros r Hr. left. exact (conj eq_refl Hr).
    - eapply UTs_weak; [exact (phase_send_resume regs mem xa h s HE Hra Hs Hr)|].
      intros t Ht. refine (TrapAt_any _ _ _ _ _ Ht (Eq _ _ HE) _).
      intros r Hr'. right; left. exact (conj eq_refl Hr').
    - eapply UTs_weak; [exact (phase_yield_resume regs mem xa h s HE Hra Hs Hr)|].
      intros t Ht. refine (TrapAt_any _ _ _ _ _ Ht (Eq _ _ HE) _).
      intros r Hr'. left. exact (conj eq_refl Hr').
    - eapply UTs_weak; [exact (cphase_start regs mem xa h HE)|].
      intros t Ht. refine (TrapAt_any _ _ _ _ _ Ht (fun m x H => H) _).
      intros r Hr'. right; right; left. exact (conj eq_refl Hr').
    - eapply UTs_weak; [exact (cphase_after_recv Hled regs mem xa h HE Hra)|].
      intros t Ht. refine (TrapAt_any _ _ _ _ _ Ht (fun m x H => H) _).
      intros r Hr'. right; right; right. exact (conj eq_refl Hr').
    - eapply UTs_weak; [exact (cphase_yield_resume regs mem xa h HE Hra)|].
      intros t Ht. refine (TrapAt_any _ _ _ _ _ Ht (Eq _ _ HE) _).
      intros r Hr'. right; right; left. exact (conj eq_refl Hr').
  Qed.
End Sys.
