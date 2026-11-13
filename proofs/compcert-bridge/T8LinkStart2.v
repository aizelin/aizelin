(** * T8 (lot a3, EcallLink) : de l'état utilisateur initial de la machine réelle aux relations de CompCert

    DÉMONTRÉ.  Pour tout état réduit [s] de [pc] = base du binaire et dont les octets du binaire sont ceux de l'image
    ([T8LinkStart] les place dans la RAM de l'image), l'état [s3] atteint après les trois pas du crt0 ([T8LinkCrt0]) vérifie
    [srel] et [mrel] de l'exécution de [main] ([prod_start], [cons_start]) : c'est ce que demandent [sim_runx_cz] et les boucles
    de L1 pour leur état de départ ; les registres autres que [ra] et [sp] ne sont pas contraints (ils sont [Vundef] côté
    CompCert).

    NON FAIT : [Rm DomU s m0] pour le premier état utilisateur [m0] de la machine réelle, avec les octets du binaire dans sa mémoire
    (lot (d) : relier [Dyn] à l'état concret). *)
From Coq Require Import ZArith List Lia Bool.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8Ext t8.T8Run2 t8.T8RzRun t8.T8LinkCrt0.
Require Import t8.T8Producer t8.T8Prod t8.T8Consumer t8.T8Cons.
Require Import compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Memory compcert.common.Globalenvs compcert.riscV.Asm.
Import ListNotations.
Local Open Scope Z_scope.

Lemma urange' (x: W) : 0 <= Zmod.unsigned x < 4294967296.
Proof. pose proof (Zmod.unsigned_range x) as R. destruct R as [[R1 R2]|[R|[R1 R2]]]; [exact (conj R1 R2) | exfalso; revert R; vm_compute; discriminate | exfalso; assert (H0: 0 <= 2^32) by (vm_compute; discriminate); lia]. Qed.

Lemma rdb_crt0 s s3 (H : forall x, x <> 1 -> x <> 2 -> regs s3 x = regs s x) a : rdb s3 a = rdb s a.
Proof.
  unfold rdb. rewrite H; [reflexivity | |]; pose proof (urange' a); unfold MB; lia.
Qed.

Section P.
Variable Hp : Archi.ptr64 = false.
Variable m0 : Memory.Mem.mem.
Variable Hm0 : Genv.init_mem (T8Prod.prog Hp) = Some m0.

Theorem prod_start s (Hpc : pc s = ZToReg 8192)
  (Hb : forall k, 0 <= k < Z.of_nat (length T8Producer.img) -> rdb s (ZToReg (8192 + k)) = byte_at T8Producer.img k) :
  T8Sim.step (Auipc 2 16384) s (fun s1 => T8Sim.step (Addi 2 2 0) s1 (fun s2 => T8Sim.step (Jal 1 16) s2 (fun s3 =>
     srel (laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr) T8Prod.rs0 s3 /\ mrel (laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr) m0 s3))).
Proof.
  pose proof (crt0_steps s 8192 16384 16 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(vm_compute; reflexivity) Hpc) as H.
  refine (step_mono _ _ _ _ _ H). intros s1 H1.
  refine (step_mono _ _ _ _ _ H1). intros s2 H2.
  refine (step_mono _ _ _ _ _ H2). intros s3 (A & B & C & D & E).
  split.
  - apply (T8Prod.srel0_gen Hp s3).
    + unfold getr. change (1 =? 0) with false. cbv iota. rewrite C. reflexivity.
    + unfold getr. change (2 =? 0) with false. cbv iota. rewrite D. reflexivity.
    + rewrite A. reflexivity.
  - apply (T8Prod.mrel0_gen Hp m0 Hm0 s3). intros k Hk. rewrite (rdb_crt0 s s3 E). exact (Hb k Hk).
Qed.
End P.

Section C.
Variable Hp : Archi.ptr64 = false.
Variable m0 : Memory.Mem.mem.
Variable Hm0 : Genv.init_mem (T8Cons.prog Hp) = Some m0.

Theorem cons_start s (Hpc : pc s = ZToReg 12288) :
  T8Sim.step (Auipc 2 20480) s (fun s1 => T8Sim.step (Addi 2 2 0) s1 (fun s2 => T8Sim.step (Jal 1 16) s2 (fun s3 =>
     srel (laddr T8Cons.bmain 12312 (T8Consumer.code_main Hp) T8Cons.symaddr) T8Cons.rs0 s3 /\ mrel (laddr T8Cons.bmain 12312 (T8Consumer.code_main Hp) T8Cons.symaddr) m0 s3))).
Proof.
  pose proof (crt0_steps s 12288 20480 16 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(vm_compute; reflexivity) Hpc) as H.
  refine (step_mono _ _ _ _ _ H). intros s1 H1.
  refine (step_mono _ _ _ _ _ H1). intros s2 H2.
  refine (step_mono _ _ _ _ _ H2). intros s3 (A & B & C & D & E).
  split.
  - apply (T8Cons.srel0_gen Hp s3).
    + unfold getr. change (1 =? 0) with false. cbv iota. rewrite C. reflexivity.
    + unfold getr. change (2 =? 0) with false. cbv iota. rewrite D. reflexivity.
    + rewrite A. reflexivity.
  - exact (T8Cons.mrel0_any Hp m0 Hm0 s3).
Qed.
End C.

Print Assumptions prod_start.
Print Assumptions cons_start.