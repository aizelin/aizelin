(** * T8 (lot b4, iii) : les écritures de CompCert tombent dans la pile, hors du code

    DÉMONTRÉ.
    - [ownst_not_code] : la pile d'un processus ([OwnSt c]) est disjointe du code et du rodata ([CodeReg]) ; donc [Wr := OwnSt c]
      vérifie l'hypothèse [Wr ∩ CB = ∅] de [T8LinkSeg.run1_restriction_code] pour [CB] contenu dans [CodeReg].
    - [store_wr] : un [Mem.store Mint32] de CompCert à [(b, o)], dans une mémoire [WConfined (OwnSt c)] et pour un bloc d'adresse
      plate affine ([addr b z = addr b 0 + z] modulo 2^32), écrit quatre octets d'adresses dans [OwnSt c] : c'est la garde de
      [stepGS_sw] (hypothèse [HW]). *)
From Coq Require Import ZArith List Lia Bool.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import t8.T8Sim t8.T8Kernel t8.T8KernelSp t8.T8Conf t8.T8ConfW t8.T8LinkCrt0.
Require Import processor.KernelPmpProc processor.KernelPmpSnip processor.KernelUProd processor.KernelUSysR.
Require Import compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Memdata compcert.common.Memory.
Local Open Scope Z_scope.

Lemma ownst_not_code c x : OwnSt c x -> ~ CodeReg x.
Proof.
  intros H HC. pose proof (CodeReg_low x HC) as L. destruct H as [(_ & H1 & _)|(_ & H1 & _)]; lia.
Qed.

Lemma store_wr c (addr : block -> Z -> Z) m m' b o v
  (Hl : forall z, (ZToReg (addr b z) : W) = ZToReg (addr b 0 + z))
  (Wc : WConfined (OwnSt c) addr m) (Hs : Mem.store Mint32 m b o v = Some m') :
  forall i, (i < 4)%nat -> OwnSt c (Zmod.add (ZToReg (addr b o)) (bits.of_Z 32 (Z.of_nat i))).
Proof.
  intros i Hi.
  pose proof (Mem.store_valid_access_3 _ _ _ _ _ _ Hs) as (HR & _).
  assert (Hp : Mem.perm m b (o + Z.of_nat i) Cur Writable) by (apply HR; simpl; lia).
  pose proof (Wc _ _ Hp) as HO.
  assert (E : (ZToReg (addr b (o + Z.of_nat i)) : W) = Zmod.add (ZToReg (addr b o)) (bits.of_Z 32 (Z.of_nat i))).
  { rewrite (Hl (o + Z.of_nat i)), (Hl o). change (bits.of_Z 32 (Z.of_nat i)) with (ZToReg (Z.of_nat i) : W).
    change (Zmod.add (ZToReg (addr b 0 + o)) (ZToReg (Z.of_nat i))) with (Utility.add (ZToReg (addr b 0 + o)) (ZToReg (Z.of_nat i))).
    rewrite zadd_zreg. f_equal. lia. }
  rewrite <- E. exact HO.
Qed.

Print Assumptions ownst_not_code.
Print Assumptions store_wr.