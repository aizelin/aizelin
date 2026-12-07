(** * Interruptions, phase 2, lot L4 (b3) : les adresses exécutables des trois programmes sont dans [Xa] de tout état [UEnv].

    [XProg a] : [a] est un octet du code d'idle (0x1C00..0x1C28), du producteur (0x2000..0x209C) ou du consommateur
    (0x3000..0x307C).  [UEnv_xprog] : sous [UEnv] (donc sous [Dyn] et [UHi], par [UEnv_of_Dyn]), tout [a] qui vérifie
    [XProg] est dans la liste des adresses exécutables.  C'est l'inclusion [XSub] dont a besoin [ut_resumeC] : l'état
    interrompu [u] garde pour adresses exécutables des octets de programme ([XProg]), et la machine reprise les a
    toujours, sans égalité des deux listes (le noyau ne dit rien des autres adresses exécutables, par exemple la plage
    de boot). *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import Kernel KCompile KChain4 KChain6 KChain8 KReset KUCon KAccReg KSafeGI KSafeGOI KCfgInj KFrameL4.
Require KHwMie.
Require Import processor.PrivPlatform processor.CsrSpec processor.PmpSpec processor.KernelConf processor.KernelUserNI
  processor.KernelUProd processor.KernelPmpProc processor.KernelPmpSnip processor.KernelUSysR processor.KernelPhase
  processor.KernelSaves processor.KernelProgs.
Require Import riscv.Platform.FE310ExtSpec.
Require Import coqutil.Map.Interface.
Require Import KImageStat KFootFine KFrameL4b KProgBytes.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).

Definition XProg (a : word) : Prop :=
  (0x1C00 <= Zmod.unsigned a < 0x1C28) \/ (0x2000 <= Zmod.unsigned a < 0x209C) \/ (0x3000 <= Zmod.unsigned a < 0x307C).

(** [pc + k] sans débordement. *)
Lemma unsigned_addk (pc k : word) (kz : Z) : Zmod.unsigned k = kz -> 0 <= kz -> Zmod.unsigned pc + kz < 2 ^ 32 ->
  Zmod.unsigned (Zmod.add pc k) = Zmod.unsigned pc + kz.
Proof.
  intros Hk H0 Hb. rewrite Zmod.unsigned_add, Hk. apply Z.mod_small. pose proof (Zmod.unsigned_range pc). lia.
Qed.

(** Un mot exécutable contient ses quatre octets. *)
Lemma isXAddr4_in (xa : list word) (pc x : word) :
  RiscvMachine.isXAddr4 pc xa -> Zmod.unsigned pc + 4 < 2 ^ 32 ->
  Zmod.unsigned pc <= Zmod.unsigned x < Zmod.unsigned pc + 4 -> In x xa.
Proof.
  intros (H0 & H1 & H2 & H3) Hb Hx.
  assert (Hd : Zmod.unsigned x - Zmod.unsigned pc = 0 \/ Zmod.unsigned x - Zmod.unsigned pc = 1 \/
               Zmod.unsigned x - Zmod.unsigned pc = 2 \/ Zmod.unsigned x - Zmod.unsigned pc = 3) by lia.
  destruct Hd as [D | [D | [D | D]]].
  - assert (E : x = pc) by (apply Zmod.unsigned_inj; lia). rewrite E. exact H0.
  - assert (E : x = Zmod.add pc 1) by (apply Zmod.unsigned_inj; rewrite (unsigned_addk pc 1 1 eq_refl ltac:(lia) ltac:(lia)); lia).
    rewrite E. exact H1.
  - assert (E : x = Zmod.add pc 2) by (apply Zmod.unsigned_inj; rewrite (unsigned_addk pc 2 2 eq_refl ltac:(lia) ltac:(lia)); lia).
    rewrite E. exact H2.
  - assert (E : x = Zmod.add pc 3) by (apply Zmod.unsigned_inj; rewrite (unsigned_addk pc 3 3 eq_refl ltac:(lia) ltac:(lia)); lia).
    rewrite E. exact H3.
Qed.

(** [XAt xa pc n] : les octets de [[pc, pc + 4n)] sont exécutables. *)
Lemma XAt_in (xa : list word) (n : nat) : forall pc : word,
  Zmod.unsigned pc + 4 * Z.of_nat n < 2 ^ 32 -> XAt xa pc n ->
  forall x : word, Zmod.unsigned pc <= Zmod.unsigned x < Zmod.unsigned pc + 4 * Z.of_nat n -> In x xa.
Proof.
  induction n as [|n IH]; intros pc Hb HX x Hx; [ lia | ].
  destruct HX as (H0 & HX).
  assert (Hpc4 : Zmod.unsigned (Zmod.add pc 4) = Zmod.unsigned pc + 4) by (apply unsigned_add4; lia).
  destruct (Z_lt_dec (Zmod.unsigned x) (Zmod.unsigned pc + 4)) as [Hlt | Hge].
  - exact (isXAddr4_in xa pc x H0 ltac:(lia) ltac:(lia)).
  - refine (IH (Zmod.add pc 4) _ HX x _); rewrite Hpc4; lia.
Qed.

(** Sous [UEnv], tout octet de programme est exécutable. *)
Lemma UEnv_xprog c (m : @Interface.map.rep word Init.Byte.byte KCompile.mem32) (xa : list word) (h : HW) :
  UEnv c m xa h -> forall a : word, XProg a -> In a xa.
Proof.
  intros (_ & XP & _ & _ & _ & _ & _ & XC & _ & _ & XI) a Ha.
  assert (Hrange : forall z : Z, 0 <= z < 2 ^ 32 -> Zmod.unsigned (pcZ z : word) = z).
  { intros z Hz. exact (unsigned_ZToReg32 z Hz). }
  destruct Ha as [Ha | [Ha | Ha]].
  - refine (XAt_in xa 10 (pcZ 0x1C00) _ XI a _); rewrite (Hrange 0x1C00 ltac:(lia)); lia.
  - refine (XAt_in xa 39 (pcZ 0x2000) _ XP a _); rewrite (Hrange 0x2000 ltac:(lia)); lia.
  - refine (XAt_in xa 31 (pcZ 0x3000) _ XC a _); rewrite (Hrange 0x3000 ltac:(lia)); lia.
Qed.

Print Assumptions isXAddr4_in.
Print Assumptions XAt_in.
Print Assumptions UEnv_xprog.
