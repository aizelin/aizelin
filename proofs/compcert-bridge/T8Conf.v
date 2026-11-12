(** * T8 : les mémoires CompCert du producteur et du consommateur sont confinées

    DÉMONTRÉ.
    - [confined_prod], [confined_cons] : toute mémoire qui vérifie l'invariant [Vinv] du programme ([T8Prod.Vinv],
      [T8Cons.Vinv] : seuls les pointeurs de [Sp] ont une permission) est [Confined] (T8Kernel.v) pour la région
      [OwnSt c ∪ CodeReg] avec [c = cfgP0] (producteur) ou [c = cfgP1] (consommateur) et l'adresse plate [addrf] du
      programme : tout octet lisible est dans la pile du processus (cadre de [main] sous 0x6000 / 0x8000) ou dans le code et
      le rodata (code de [main], stubs, [msg] à 0x20a0).
    Les mémoires d'une exécution vérifient [Vinv] ([Vinv0], [Vinv_alloc], [Vinv_store] dans T8Prod.v / T8Cons.v).

    NON FAIT : appliquer ce résultat au contrat de [stepsE] (T8Ext.v), qui quantifie sur toute mémoire liée ; il faut le
    restreindre aux mémoires [Confined] ([ecall_contract_conf]). *)
From Coq Require Import ZArith List Lia Bool.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import t8.T8Sim t8.T8Link t8.T8Mem t8.T8Kernel t8.T8KernelSp.
Require Import processor.KernelPmpProc processor.KernelPmpSnip processor.KernelUProd processor.KernelUSysR.
Require t8.T8Producer t8.T8Consumer t8.T8Prod t8.T8Cons.
Require Import compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Memdata compcert.common.Memory.
Local Open Scope Z_scope.

Lemma perm_of_load m b o n : Mem.load Mint8unsigned m b o = Some (Vint n) -> Mem.perm m b o Cur Nonempty.
Proof.
  intros Hl. apply Mem.load_valid_access in Hl.
  pose proof (Mem.valid_access_perm _ _ _ _ Cur _ Hl) as H.
  exact (Mem.perm_implies _ _ _ _ _ _ H (perm_any_N _)).
Qed.

Lemma own_of Z0 c : (c = cfgP0 -> 0x4000 <= Z0 < 0x6000) -> (c = cfgP1 -> 0x6000 <= Z0 < 0x8000) -> (c = cfgP0 \/ c = cfgP1) ->
  OwnSt c (ZToReg Z0).
Proof.
  intros H0 H1 [E|E].
  - left. split; [exact E|]. rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; pose proof (H0 E); lia). exact (H0 E).
  - right. split; [exact E|]. rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; pose proof (H1 E); lia). exact (H1 E).
Qed.

Section Prod.
  Variable Hp : Archi.ptr64 = false.

  Lemma confined_prod m : T8Prod.Vinv m ->
    Confined (fun a => OwnSt cfgP0 a \/ CodeReg a) (laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr) m.
  Proof.
    intros V blk o n Hl. pose proof (V _ _ (perm_of_load _ _ _ _ Hl)) as S.
    unfold T8Prod.Sp in S.
    destruct S as [(-> & ->) | [(-> & ->) | [(-> & ->) | [(-> & Ho) | (-> & Ho)]]]].
    - rewrite (T8Prod.laddr_main0 Hp). right. left. exists 24%nat. split; [apply Nat.ltb_lt; vm_compute; reflexivity | vm_compute; reflexivity].
    - rewrite (T8Prod.laddr_other Hp T8Prod.bsend 0 ltac:(discriminate)). right. left. exists 112%nat.
      split; [apply Nat.ltb_lt; vm_compute; reflexivity | vm_compute; reflexivity].
    - rewrite (T8Prod.laddr_other Hp T8Prod.byield 0 ltac:(discriminate)). right. left. exists 144%nat.
      split; [apply Nat.ltb_lt; vm_compute; reflexivity | vm_compute; reflexivity].
    - rewrite (T8Prod.laddr_other Hp T8Prod.bmsg o ltac:(discriminate)). right. right. right. exists o. split; [lia|].
      unfold T8Prod.symaddr. change (T8Prod.base T8Prod.bmsg) with 8352. unfold pcZ. f_equal.
    - rewrite (T8Prod.laddr_other Hp T8Prod.bfr o ltac:(discriminate)). left.
      unfold T8Prod.symaddr. change (T8Prod.base T8Prod.bfr) with 24560.
      apply own_of; [intros _; lia | discriminate | left; reflexivity].
  Qed.
End Prod.

Section Cons.
  Variable Hp : Archi.ptr64 = false.

  Lemma confined_cons m : T8Cons.Vinv m ->
    Confined (fun a => OwnSt cfgP1 a \/ CodeReg a) (laddr T8Cons.bmain 12312 (T8Consumer.code_main Hp) T8Cons.symaddr) m.
  Proof.
    intros V blk o n Hl. pose proof (V _ _ (perm_of_load _ _ _ _ Hl)) as S.
    unfold T8Cons.Sp in S.
    destruct S as [(-> & ->) | [(-> & ->) | [(-> & ->) | (-> & Ho)]]].
    - rewrite (T8Cons.laddr_main0 Hp). right. right. left. exists 24%nat. split; [apply Nat.ltb_lt; vm_compute; reflexivity | vm_compute; reflexivity].
    - rewrite (T8Cons.laddr_other Hp T8Cons.brecv 0 ltac:(discriminate)). right. right. left. exists 92%nat.
      split; [apply Nat.ltb_lt; vm_compute; reflexivity | vm_compute; reflexivity].
    - rewrite (T8Cons.laddr_other Hp T8Cons.byield 0 ltac:(discriminate)). right. right. left. exists 112%nat.
      split; [apply Nat.ltb_lt; vm_compute; reflexivity | vm_compute; reflexivity].
    - rewrite (T8Cons.laddr_other Hp T8Cons.bfr o ltac:(discriminate)). left.
      unfold T8Cons.symaddr. change (T8Cons.base T8Cons.bfr) with 32752.
      apply own_of; [discriminate | intros _; lia | right; reflexivity].
  Qed.
End Cons.

Print Assumptions confined_prod.
Print Assumptions confined_cons.
