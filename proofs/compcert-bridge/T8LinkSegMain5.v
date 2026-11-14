(** * T8 (point (c) d'EcallLink) : [CodeAtP] d'une machine intermédiaire depuis [code_inv] et les faits initiaux

    [codeAtP_of_inv] : si [code_inv mem0 xa0 mp] (T8LinkSegMain.v), si le [pc] de [mp] est une adresse du code
    ([0x2000, 0x3000)) dont le mot, l'exécutabilité et le décodage sont connus pour la machine initiale
    ([load_Z mem0], [isXAddr4 pcv xa0], [decode]) et si la garde de fetch passe, alors [CodeAtP cs md mp i].
    C'est le [CodeAtP] de chaque pas de [main_path_prod] pour [xs_runN_unique_s]. *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.Memory coqutil.Byte.
Require Import coqutil.Datatypes.Option.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine.
Require Import riscv.Platform.MetricLogging riscv.Platform.MetricRiscvMachine riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import processor.PrivPlatform processor.PmpSpec.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8LinkPriv6 t8.T8LinkSegMain.
Require t8.T8Real.
Import ListNotations.
Local Open Scope Z_scope.

Section Inv5.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.

  Lemma load_Z_ext (m1 m0 : Mem) (a : W) n :
    (forall i, (i < n)%nat -> map.get m1 (Zmod.add a (bits.of_Z 32 (Z.of_nat i))) = map.get m0 (Zmod.add a (bits.of_Z 32 (Z.of_nat i)))) ->
    coqutil.Map.Memory.load_Z m1 a n = coqutil.Map.Memory.load_Z m0 a n.
  Proof.
    intros H. unfold coqutil.Map.Memory.load_Z, coqutil.Map.Memory.load_bytes.
    assert (E : List.map (map.get m1) (coqutil.Map.Memory.footprint a n) = List.map (map.get m0) (coqutil.Map.Memory.footprint a n)).
    { apply List.map_ext_in. intros x Hx. unfold coqutil.Map.Memory.footprint in Hx. apply List.in_map_iff in Hx.
      destruct Hx as (i & <- & Hi). apply List.in_seq in Hi. apply H. lia. }
    rewrite E. reflexivity.
  Qed.

  Lemma unsigned_add_small (a : W) k : 0 <= k -> Zmod.unsigned a + k < 4294967296 ->
    Zmod.unsigned (Zmod.add a (bits.of_Z 32 k)) = Zmod.unsigned a + k.
  Proof.
    intros Hk Hb. pose proof (T8Real.urange a) as Ra. rewrite Zmod.unsigned_add. rewrite bits.unsigned_of_Z_small by lia.
    rewrite Z.mod_small by lia. reflexivity.
  Qed.

  (** [CodeAtP] d'une machine intermédiaire : ses octets de code et ses xaddrs sont ceux de la machine initiale. *)
  Lemma codeAtP_of_inv cs md (mem0 : Mem) xa0 (mp : MPrivMachine) (i : InstructionI) (w : W) (pcv : W) :
    code_inv mem0 xa0 mp ->
    getPc (getMachine (mpbase mp)) = pcv ->
    0x2000 <= Zmod.unsigned pcv -> Zmod.unsigned pcv + 4 <= 0x3000 ->
    decode RV32IM (Zmod.unsigned w) = IInstruction i ->
    coqutil.Map.Memory.load_Z mem0 pcv 4 = Some (Zmod.unsigned w) ->
    isXAddr4 pcv xa0 ->
    pmp_gate Fetch cs md (ld_access Fetch) (regToZ_unsigned pcv) 4 = true ->
    CodeAtP cs md mp i.
  Proof.
    intros [Hc1 Hc2] Hpc Hlo Hhi Hdec HL0 HX0 Hg.
    exists w. subst pcv. refine (conj Hdec (conj _ (conj _ Hg))).
    - rewrite (load_Z_ext (getMem (getMachine (mpbase mp))) mem0 (getPc (getMachine (mpbase mp))) 4); [exact HL0|].
      intros k Hk. apply Hc1. rewrite (unsigned_add_small _ (Z.of_nat k)) by lia. lia.
    - unfold isXAddr4 in *. destruct HX0 as (X0 & X1 & X2 & X3).
      refine (conj _ (conj _ (conj _ _))).
      + apply Hc2; [lia | exact X0].
      + apply Hc2; [ | exact X1]. change (1) with (Z.of_nat 1). rewrite (unsigned_add_small _ 1) by lia. lia.
      + apply Hc2; [ | exact X2]. rewrite (unsigned_add_small _ 2) by lia. lia.
      + apply Hc2; [ | exact X3]. rewrite (unsigned_add_small _ 3) by lia. lia.
  Qed.
End Inv5.

Print Assumptions load_Z_ext.
Print Assumptions unsigned_add_small.
Print Assumptions codeAtP_of_inv.
