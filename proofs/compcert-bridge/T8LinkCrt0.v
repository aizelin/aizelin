(** * T8 (lot a2, EcallLink) : le crt0 de l'image mène de l'état utilisateur initial à [T8Prod.s0] / [T8Cons.s0]

    DÉMONTRÉ.  Le binaire commence par [auipc sp, k ; addi sp, sp, 0 ; jal ra, main] (mots 0x4117, 0x10113, 0x10000ef pour le
    producteur, 0x5117, ... pour le consommateur ; [T8Producer.img] / [T8Consumer.img] en tête).  Depuis tout état réduit dont le
    [pc] est l'adresse de base, ces trois pas aboutissent à un état dont [pc], [npc], [ra] et [sp] sont ceux de [T8Prod.s0]
    (resp. [T8Cons.s0] : [pc = 0x2018], [ra = 0x200c], [sp = 0x6000] ; [0x3018], [0x300c], [0x8000]) et dont les autres
    registres sont ceux de l'état de départ ([prod_crt0], [cons_crt0]).

    NON FAIT : la relation entre l'état réduit initial et le premier état utilisateur de la machine réelle (registres nuls au
    premier état utilisateur, lot (d)), et le fait que les mots du binaire sont bien ceux-là (lots a1 : [T8LinkStart]). *)From Coq Require Import ZArith List Lia Bool.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode.
Require Import t8.T8Sim t8.T8Link t8.T8Mem t8.T8Ext t8.T8Prod t8.T8Cons t8.T8RzRun.
Local Open Scope Z_scope.

Lemma zadd_zreg (a b : Z) : (Utility.add (ZToReg a) (ZToReg b) : W) = ZToReg (a + b).
Proof.
  unfold Utility.add. simpl. change (ZToReg a) with (Zmod.of_Z (2^32) a). change (ZToReg b) with (Zmod.of_Z (2^32) b).
  change (ZToReg (a + b)) with (Zmod.of_Z (2^32) (a + b)). rewrite Zmod.of_Z_add. reflexivity.
Qed.

Lemma regs_setr_same s r v : r <> 0 -> regs (setr s r v) r = v.
Proof. intros H. unfold setr. destruct (r =? 0) eqn:E; [apply Z.eqb_eq in E; congruence|]. simpl. rewrite Z.eqb_refl. reflexivity. Qed.
Lemma regs_setr_other s r v x : x <> r -> regs (setr s r v) x = regs s x.
Proof. intros H. unfold setr. destruct (r =? 0); [reflexivity|]. simpl. destruct (x =? r) eqn:E; [apply Z.eqb_eq in E; congruence|reflexivity]. Qed.
Lemma regs_adv s x : regs (adv s) x = regs s x. Proof. reflexivity. Qed.

Lemma crt0_steps s base imm off
  (Hb : 0 <= base) (Hbo : base + 8 + off < 4294967296) (Hn : 0 <= base + 8 + off) (Hal : (base + 8 + off) mod 4 = 0)
  (Hpc : pc s = ZToReg base) :
  T8Sim.step (Auipc 2 imm) s (fun s1 => T8Sim.step (Addi 2 2 0) s1 (fun s2 => T8Sim.step (Jal 1 off) s2 (fun s3 =>
     pc s3 = ZToReg (base + 8 + off) /\ npc s3 = ZToReg (base + 8 + off) /\
     regs s3 1 = ZToReg (base + 12) /\ regs s3 2 = ZToReg (base + imm) /\
     forall x, x <> 1 -> x <> 2 -> regs s3 x = regs s x))).
Proof.
  rewrite step_auipc. cbv beta. rewrite step_addi. cbv beta.
  assert (Hp2 : pc (adv (setr (adv (setr s 2 (Utility.add (ZToReg imm) (pc s)))) 2
                    (Utility.add (getr (adv (setr s 2 (Utility.add (ZToReg imm) (pc s)))) 2) (ZToReg 0)))) = ZToReg (base + 8)).
  { unfold adv. cbn [pc]. rewrite pc_setr. cbn [pc]. rewrite pc_setr. rewrite Hpc. rewrite !zadd_zreg. f_equal. lia. }
  set (s2 := adv (setr (adv (setr s 2 (Utility.add (ZToReg imm) (pc s)))) 2
                    (Utility.add (getr (adv (setr s 2 (Utility.add (ZToReg imm) (pc s)))) 2) (ZToReg 0)))) in *.
  assert (Hal' : Zmod.unsigned (Utility.add (pc s2) (ZToReg off)) mod 4 = 0).
  { rewrite Hp2, zadd_zreg. rewrite unsigned_zreg. rewrite (Z.mod_small (base + 8 + off) 4294967296) by lia. exact Hal. }
  rewrite step_jal by exact Hal'. cbv beta. cbn [pc npc regs].
  repeat split.
  - rewrite Hp2, zadd_zreg. reflexivity.
  - rewrite Hp2, zadd_zreg. reflexivity.
  - rewrite regs_setr_same by lia. rewrite Hp2, zadd_zreg. f_equal. lia.
  - rewrite regs_setr_other by lia. subst s2. rewrite regs_adv, regs_setr_same by lia.
    unfold getr. change (2 =? 0) with false. cbv iota.
    rewrite regs_adv, regs_setr_same by lia. rewrite Hpc, !zadd_zreg. f_equal. lia.
  - intros x N1 N2. rewrite regs_setr_other by lia. subst s2. rewrite regs_adv, regs_setr_other by lia.
    rewrite regs_adv, regs_setr_other by lia. reflexivity.
Qed.
Print Assumptions crt0_steps.
Theorem prod_crt0 s (Hpc : pc s = ZToReg 8192) :
  T8Sim.step (Auipc 2 16384) s (fun s1 => T8Sim.step (Addi 2 2 0) s1 (fun s2 => T8Sim.step (Jal 1 16) s2 (fun s3 =>
     pc s3 = pc T8Prod.s0 /\ npc s3 = npc T8Prod.s0 /\ regs s3 1 = regs T8Prod.s0 1 /\ regs s3 2 = regs T8Prod.s0 2 /\
     forall x, x <> 1 -> x <> 2 -> regs s3 x = regs s x))).
Proof.
  pose proof (crt0_steps s 8192 16384 16 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(vm_compute; reflexivity) Hpc) as H.
  refine (step_mono _ _ _ _ _ H). intros s1 H1.
  refine (step_mono _ _ _ _ _ H1). intros s2 H2.
  refine (step_mono _ _ _ _ _ H2). intros s3 (A & B & C & D & E).
  refine (conj _ (conj _ (conj _ (conj _ E)))).
  - rewrite A. reflexivity.
  - rewrite B. reflexivity.
  - rewrite C. reflexivity.
  - rewrite D. reflexivity.
Qed.
Theorem cons_crt0 s (Hpc : pc s = ZToReg 12288) :
  T8Sim.step (Auipc 2 20480) s (fun s1 => T8Sim.step (Addi 2 2 0) s1 (fun s2 => T8Sim.step (Jal 1 16) s2 (fun s3 =>
     pc s3 = pc T8Cons.s0 /\ npc s3 = npc T8Cons.s0 /\ regs s3 1 = regs T8Cons.s0 1 /\ regs s3 2 = regs T8Cons.s0 2 /\
     forall x, x <> 1 -> x <> 2 -> regs s3 x = regs s x))).
Proof.
  pose proof (crt0_steps s 12288 20480 16 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(vm_compute; reflexivity) Hpc) as H.
  refine (step_mono _ _ _ _ _ H). intros s1 H1.
  refine (step_mono _ _ _ _ _ H1). intros s2 H2.
  refine (step_mono _ _ _ _ _ H2). intros s3 (A & B & C & D & E).
  refine (conj _ (conj _ (conj _ (conj _ E)))).
  - rewrite A. reflexivity.
  - rewrite B. reflexivity.
  - rewrite C. reflexivity.
  - rewrite D. reflexivity.
Qed.
Print Assumptions prod_crt0.
Print Assumptions cons_crt0.
