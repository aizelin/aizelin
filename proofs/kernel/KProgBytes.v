(** * Interruptions, phase 2, lot L4 (b1) : octets de programme identiques dans deux états [Dyn].

    Deux mémoires qui portent le code de [prod_prog], [cons_prog], [idle_prog] aux mêmes adresses ([CodeAt]) et les 21
    octets de [msg] lisent les mêmes octets sur ces plages :
    - [in_footprint_n] : une adresse de [[p, p + n)] est dans [footprint p n] ;
    - [CodeAt_agree] : deux mémoires qui portent le même code au même endroit sont égales sur ses octets ;
    - [loadn_agree], [load1_agree] : généralisation de [KFrameL4b.load4_agree] à [n] octets ;
    - [UEnv_bytes_agree] : deux mémoires de [UEnv] sont égales sur les octets de [S_fine] à partir de 0x1C00 (idle
      0x1C00, producteur 0x2000, message 0x20A0, consommateur 0x3000). *)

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
Require Import KImageStat KFootFine KFrameL4b.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

(** Une adresse de [[p, p + n)] est dans [footprint p n]. *)
Lemma in_footprint_n (p x : word) (n : nat) :
  Zmod.unsigned p <= Zmod.unsigned x < Zmod.unsigned p + Z.of_nat n -> In x (Map.Memory.footprint p n).
Proof.
  intros H. cbv [Map.Memory.footprint]. apply in_map_iff.
  pose proof (Zmod.unsigned_range p) as Rp. pose proof (Zmod.unsigned_range x) as Rx.
  exists (Z.to_nat (Zmod.unsigned x - Zmod.unsigned p)). split.
  - apply Zmod.unsigned_inj. rewrite Zmod.unsigned_add, bits.unsigned_of_Z_small.
    + rewrite Z2Nat.id by lia.
      replace (Zmod.unsigned p + (Zmod.unsigned x - Zmod.unsigned p)) with (Zmod.unsigned x) by lia.
      apply Z.mod_small. lia.
    + rewrite Z2Nat.id by lia. lia.
  - apply in_seq. lia.
Qed.

(** Deux lectures de [n] octets de même valeur : mêmes octets. *)
Lemma loadn_agree (m1 m2 : mem32) (p : word) (n : nat) (z : Z) :
  Map.Memory.load_Z m1 p n = Some z -> Map.Memory.load_Z m2 p n = Some z ->
  forall x, In x (Map.Memory.footprint p n) -> map.get m1 x = map.get m2 x.
Proof.
  intros H1 H2. cbv [Map.Memory.load_Z Map.Memory.load_bytes] in H1, H2.
  destruct (coqutil.Datatypes.List.option_all (List.map (map.get m1) (Map.Memory.footprint p n))) as [b1|] eqn:E1; [ | discriminate ].
  destruct (coqutil.Datatypes.List.option_all (List.map (map.get m2) (Map.Memory.footprint p n))) as [b2|] eqn:E2; [ | discriminate ].
  injection H1 as H1. injection H2 as H2.
  pose proof (option_all_len _ _ E1) as L1. pose proof (option_all_len _ _ E2) as L2.
  rewrite List.length_map in L1, L2.
  assert (Hb : b1 = b2) by exact (LittleEndianList.le_combine_inj b1 b2 (eq_trans L1 (eq_sym L2)) (eq_trans H1 (eq_sym H2))).
  subst b2. exact (option_all_agree _ _ _ b1 E1 E2).
Qed.

Lemma unsigned_add4 (pc : word) : Zmod.unsigned pc + 4 < 2 ^ 32 -> Zmod.unsigned (Zmod.add pc 4) = Zmod.unsigned pc + 4.
Proof.
  intros H. rewrite Zmod.unsigned_add.
  assert (E : Zmod.unsigned (4 : word) = 4) by reflexivity.
  rewrite E. apply Z.mod_small. pose proof (Zmod.unsigned_range pc). lia.
Qed.

(** Deux mémoires qui portent le même code au même endroit sont égales sur ses octets. *)
Lemma CodeAt_agree (m1 m2 : mem32) (l : list Instruction) : forall pc : word,
  Zmod.unsigned pc + 4 * Z.of_nat (length l) < 2 ^ 32 ->
  CodeAt m1 pc l -> CodeAt m2 pc l ->
  forall x : word, Zmod.unsigned pc <= Zmod.unsigned x < Zmod.unsigned pc + 4 * Z.of_nat (length l) ->
    map.get m1 x = map.get m2 x.
Proof.
  induction l as [|i l IH]; intros pc Hb H1 H2 x Hx; cbn [length] in *; [ lia | ].
  destruct H1 as (L1 & _ & H1). destruct H2 as (L2 & _ & H2).
  assert (Hpc4 : Zmod.unsigned (Zmod.add pc 4) = Zmod.unsigned pc + 4) by (apply unsigned_add4; lia).
  destruct (Z_lt_dec (Zmod.unsigned x) (Zmod.unsigned pc + 4)) as [Hlt | Hge].
  - exact (loadn_agree m1 m2 pc 4%nat _ L1 L2 x (in_footprint_n pc x 4%nat ltac:(lia))).
  - refine (IH (Zmod.add pc 4) _ H1 H2 x _); rewrite Hpc4; lia.
Qed.

(** Un octet de message : deux lectures d'un octet de même valeur. *)
Lemma load1_agree (m1 m2 : mem32) (p : word) (z : Z) :
  Map.Memory.load_Z m1 p 1 = Some z -> Map.Memory.load_Z m2 p 1 = Some z -> map.get m1 p = map.get m2 p.
Proof.
  intros H1 H2. refine (loadn_agree m1 m2 p 1%nat z H1 H2 p _).
  apply in_footprint_n. pose proof (Zmod.unsigned_range p). cbn [Z.of_nat]. lia.
Qed.

(** Deux mémoires de [UEnv] sont égales sur les octets de programme à partir de 0x1C00. *)
Lemma UEnv_bytes_agree c1 c2 (m1 m2 : mem32) xa1 xa2 (h1 h2 : HW) :
  UEnv c1 m1 xa1 h1 -> UEnv c2 m2 xa2 h2 ->
  forall x : word, 0x1C00 <= Zmod.unsigned x -> S_fine x -> map.get m1 x = map.get m2 x.
Proof.
  intros (P1 & _ & _ & M1 & _ & _ & C1 & _ & _ & I1 & _) (P2 & _ & _ & M2 & _ & _ & C2 & _ & _ & I2 & _) x H0 Hs.
  assert (Hrange : forall z : Z, 0 <= z < 2 ^ 32 -> Zmod.unsigned (pcZ z : word) = z).
  { intros z Hz. exact (unsigned_ZToReg32 z Hz). }
  unfold S_fine in Hs.
  destruct Hs as [Hs | [Hs | [Hs | [Hs | Hs]]]]; [ lia | | | | ].
  - refine (CodeAt_agree m1 m2 idle_prog (pcZ 0x1C00) _ I1 I2 x _);
      rewrite (Hrange 0x1C00 ltac:(lia)); [ vm_compute; reflexivity | ]. assert (Hl : length idle_prog = 10%nat) by reflexivity. rewrite Hl. lia.
  - refine (CodeAt_agree m1 m2 prod_prog (pcZ 0x2000) _ P1 P2 x _);
      rewrite (Hrange 0x2000 ltac:(lia)); [ vm_compute; reflexivity | ]. assert (Hl : length prod_prog = 39%nat) by reflexivity. rewrite Hl. lia.
  - assert (Hk : x = (pcZ (0x20a0 + (Zmod.unsigned x - 0x20a0)) : word)).
    { apply Zmod.unsigned_inj. rewrite (Hrange (0x20a0 + (Zmod.unsigned x - 0x20a0)) ltac:(lia)). lia. }
    assert (Hk0 : 0 <= Zmod.unsigned x - 0x20a0 <= 20) by lia.
    rewrite Hk. exact (load1_agree m1 m2 _ _ (M1 _ Hk0) (M2 _ Hk0)).
  - refine (CodeAt_agree m1 m2 cons_prog (pcZ 0x3000) _ C1 C2 x _);
      rewrite (Hrange 0x3000 ltac:(lia)); [ vm_compute; reflexivity | ]. assert (Hl : length cons_prog = 31%nat) by reflexivity. rewrite Hl. lia.
Qed.

Print Assumptions in_footprint_n.
Print Assumptions CodeAt_agree.
Print Assumptions UEnv_bytes_agree.
