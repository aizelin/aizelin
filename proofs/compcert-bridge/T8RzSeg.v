(** * T8 : [StepRz] pour chaque instruction que produit [expand] (formes de [ops_ok] / [memops_ok])

    DÉMONTRÉ.
    - [step_jal_mis], [step_beq_mis], [step_bne_mis], [step_blt_mis], [step_bge_mis], [step_bltu_mis], [step_bgeu_mis],
      [step_jalr0_mis] : un saut ou branchement pris vers une cible non alignée n'a aucun pas ([step] est faux : la trappe
      d'adresse mal alignée sort de [T8Sim.ia]).
    - [step_jalr0_gen] : [jalr 0 a 0] pose [pc] et [npc] à l'adresse masquée [jv s a] (bit 0 effacé) quand celle-ci est
      alignée.
    - [StepRz_*] : [Rz] est conservé par chaque forme, sans hypothèse d'alignement (le cas mal aligné est exclu par les
      lemmes [_mis]) et pour [rd] entre 0 et 31.
    - [expand_StepRz] : toute instruction de base produite par [expand] pour une forme de [ops_ok] ou [memops_ok] vérifie
      [StepRz] ; c'est l'hypothèse de [T8RzRun.Rz_stepsEc] pour les segments de [sim_runx_c].

    NON FAIT : la conservation de [Rz] le long de [stepsSegsC] (segments de [sim_runx_c], [Rz] à chaque [ecall]) avec ces
    lemmes, puis [EcallLink]. *)From Coq Require Import ZArith List Lia Bool.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode.
Require Import t8.T8Sim t8.T8Link t8.T8Mem t8.T8Ext t8.T8Kernel t8.T8Rz t8.T8RzStep t8.T8RzRun.
Local Open Scope Z_scope.

Lemma step_jal_mis s rd imm P
  (Hal: ~ Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
  T8Sim.step (Jal rd imm) s P -> False.
Proof.
  unfold T8Sim.step, run. simpl.
  assert (E4: Zmod.unsigned (4 : Zmod (Z.pow_pos 2 32)) = 4) by reflexivity.
  unfold Utility.add in Hal. simpl in Hal.
  rewrite E4.
  match goal with |- context [Zmod.unsigned ?x mod 4] =>
    pose proof (Z.mod_pos_bound (Zmod.unsigned x) 4 ltac:(lia)) as Hb;
    assert (Hk: Zmod.unsigned x mod 4 = 1 \/ Zmod.unsigned x mod 4 = 2 \/ Zmod.unsigned x mod 4 = 3) by lia;
    destruct Hk as [Hk|[Hk|Hk]]; rewrite Hk; simpl; let H := fresh in intro H; exact H
  end.
Qed.
Ltac mis_tac :=
  match goal with |- context [Zmod.unsigned ?x mod 4] =>
    pose proof (Z.mod_pos_bound (Zmod.unsigned x) 4 ltac:(lia)) as Hb;
    assert (Hk: Zmod.unsigned x mod 4 = 1 \/ Zmod.unsigned x mod 4 = 2 \/ Zmod.unsigned x mod 4 = 3) by lia;
    destruct Hk as [Hk|[Hk|Hk]]; rewrite Hk; simpl; let H := fresh in intro H; exact H
  end.

Lemma step_beq_mis s a b imm P
  (Hc: Utility.reg_eqb (getr s a) (getr s b) = true) (Hal: ~ Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
  T8Sim.step (Beq a b imm) s P -> False.
Proof.
  unfold T8Sim.step, run. simpl.
  assert (E4: Zmod.unsigned (4 : Zmod (Z.pow_pos 2 32)) = 4) by reflexivity.
  unfold Utility.add in Hal. simpl in Hal.
  simpl in Hc.
  change (getr (start s) a) with (getr s a). change (getr (start s) b) with (getr s b).
  rewrite Hc. unfold Monads.when. simpl. rewrite E4.
  mis_tac.
Qed.
Definition jv (s : st) (a : Z) : W :=
  Zmod.and (getr s a + Zmod.of_Z (Z.pow_pos 2 32) 0) (Zmod.xor (Zmod.of_Z (Z.pow_pos 2 32) 1) 4294967295).

Lemma step_jalr0_gen s a P (Hal: Zmod.unsigned (jv s a) mod 4 = 0) :
  T8Sim.step (Jalr 0 a 0) s P = P (mkst (regs s) (jv s a) (jv s a)).
Proof.
  unfold T8Sim.step, run. simpl.
  change (getr (start s) a) with (getr s a).
  assert (E4: Zmod.unsigned (4 : Zmod (Z.pow_pos 2 32)) = 4) by reflexivity.
  rewrite E4. unfold jv in Hal |- *.
  match goal with |- context [Zmod.unsigned ?x mod 4] => assert (Hx : Zmod.unsigned x mod 4 = 0) by exact Hal; rewrite Hx end.
  simpl. reflexivity.
Qed.

Lemma step_jalr0_mis s a P (Hal: ~ Zmod.unsigned (jv s a) mod 4 = 0) :
  T8Sim.step (Jalr 0 a 0) s P -> False.
Proof.
  unfold T8Sim.step, run. simpl.
  change (getr (start s) a) with (getr s a).
  assert (E4: Zmod.unsigned (4 : Zmod (Z.pow_pos 2 32)) = 4) by reflexivity.
  rewrite E4.
  match goal with |- context [Zmod.unsigned ?x mod 4] =>
    assert (Hx : ~ Zmod.unsigned x mod 4 = 0) by exact Hal;
    pose proof (Z.mod_pos_bound (Zmod.unsigned x) 4 ltac:(lia)) as Hb;
    assert (Hk: Zmod.unsigned x mod 4 = 1 \/ Zmod.unsigned x mod 4 = 2 \/ Zmod.unsigned x mod 4 = 3) by lia;
    destruct Hk as [Hk|[Hk|Hk]]; rewrite Hk; simpl; let H := fresh in intro H; exact H end.
Qed.

Lemma StepRz_jalr0 a : StepRz (Jalr 0 a 0).
Proof.
  intros s Q Hz H.
  destruct (Z.eq_dec (Zmod.unsigned (jv s a) mod 4) 0) as [Hal|Hal].
  - rewrite (step_jalr0_gen s a Q Hal) in H. rewrite (step_jalr0_gen s a (fun s1 => Q s1 /\ Rz s1) Hal). exact (conj H (Rz_mkst _ _ _ Hz)).
  - exfalso. exact (step_jalr0_mis s a _ Hal H).
Qed.
Lemma StepRz_jal rd imm : 0 <= rd < 32 -> StepRz (Jal rd imm).
Proof.
  intros Hr s Q Hz H.
  destruct (Z.eq_dec (Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4) 0) as [Hal|Hal].
  - exact (Rz_step_jal s rd imm Q Hal Hr Hz H).
  - exfalso. exact (step_jal_mis s rd imm _ Hal H).
Qed.
Lemma step_bne_mis s a b imm P
  (Hc: cw_bne (getr s a) (getr s b) = true) (Hal: ~ Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
  T8Sim.step (Bne a b imm) s P -> False.
Proof.
  unfold T8Sim.step, run. simpl.
  assert (E4: Zmod.unsigned (4 : Zmod (Z.pow_pos 2 32)) = 4) by reflexivity.
  unfold Utility.add in Hal. simpl in Hal. unfold cw_bne in Hc.
  change (getr (start s) a) with (getr s a). change (getr (start s) b) with (getr s b).
  simpl in Hc. rewrite Hc. unfold Monads.when. simpl. rewrite E4.
  mis_tac.
Qed.
Lemma StepRz_bne a b imm : StepRz (Bne a b imm).
Proof.
  intros s Q Hz H.
  destruct (cw_bne (getr s a) (getr s b)) eqn:Hc.
  - destruct (Z.eq_dec (Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4) 0) as [Hal|Hal].
    + exact (Rz_step_bne s a b imm Q (fun _ => Hal) Hz H).
    + exfalso. exact (step_bne_mis s a b imm _ Hc Hal H).
  - exact (Rz_step_bne s a b imm Q (fun h => ltac:(rewrite Hc in h; discriminate)) Hz H).
Qed.
Lemma step_blt_mis s a b imm P
  (Hc: cw_blt (getr s a) (getr s b) = true) (Hal: ~ Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
  T8Sim.step (Blt a b imm) s P -> False.
Proof.
  unfold T8Sim.step, run. simpl.
  assert (E4: Zmod.unsigned (4 : Zmod (Z.pow_pos 2 32)) = 4) by reflexivity.
  unfold Utility.add in Hal. simpl in Hal. unfold cw_blt in Hc.
  change (getr (start s) a) with (getr s a). change (getr (start s) b) with (getr s b).
  simpl in Hc. rewrite Hc. unfold Monads.when. simpl. rewrite E4.
  mis_tac.
Qed.
Lemma StepRz_blt a b imm : StepRz (Blt a b imm).
Proof.
  intros s Q Hz H.
  destruct (cw_blt (getr s a) (getr s b)) eqn:Hc.
  - destruct (Z.eq_dec (Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4) 0) as [Hal|Hal].
    + exact (Rz_step_blt s a b imm Q (fun _ => Hal) Hz H).
    + exfalso. exact (step_blt_mis s a b imm _ Hc Hal H).
  - exact (Rz_step_blt s a b imm Q (fun h => ltac:(rewrite Hc in h; discriminate)) Hz H).
Qed.
Lemma step_bge_mis s a b imm P
  (Hc: cw_bge (getr s a) (getr s b) = true) (Hal: ~ Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
  T8Sim.step (Bge a b imm) s P -> False.
Proof.
  unfold T8Sim.step, run. simpl.
  assert (E4: Zmod.unsigned (4 : Zmod (Z.pow_pos 2 32)) = 4) by reflexivity.
  unfold Utility.add in Hal. simpl in Hal. unfold cw_bge in Hc.
  change (getr (start s) a) with (getr s a). change (getr (start s) b) with (getr s b).
  simpl in Hc. rewrite Hc. unfold Monads.when. simpl. rewrite E4.
  mis_tac.
Qed.
Lemma StepRz_bge a b imm : StepRz (Bge a b imm).
Proof.
  intros s Q Hz H.
  destruct (cw_bge (getr s a) (getr s b)) eqn:Hc.
  - destruct (Z.eq_dec (Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4) 0) as [Hal|Hal].
    + exact (Rz_step_bge s a b imm Q (fun _ => Hal) Hz H).
    + exfalso. exact (step_bge_mis s a b imm _ Hc Hal H).
  - exact (Rz_step_bge s a b imm Q (fun h => ltac:(rewrite Hc in h; discriminate)) Hz H).
Qed.
Lemma step_bltu_mis s a b imm P
  (Hc: cw_bltu (getr s a) (getr s b) = true) (Hal: ~ Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
  T8Sim.step (Bltu a b imm) s P -> False.
Proof.
  unfold T8Sim.step, run. simpl.
  assert (E4: Zmod.unsigned (4 : Zmod (Z.pow_pos 2 32)) = 4) by reflexivity.
  unfold Utility.add in Hal. simpl in Hal. unfold cw_bltu in Hc.
  change (getr (start s) a) with (getr s a). change (getr (start s) b) with (getr s b).
  simpl in Hc. rewrite Hc. unfold Monads.when. simpl. rewrite E4.
  mis_tac.
Qed.
Lemma StepRz_bltu a b imm : StepRz (Bltu a b imm).
Proof.
  intros s Q Hz H.
  destruct (cw_bltu (getr s a) (getr s b)) eqn:Hc.
  - destruct (Z.eq_dec (Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4) 0) as [Hal|Hal].
    + exact (Rz_step_bltu s a b imm Q (fun _ => Hal) Hz H).
    + exfalso. exact (step_bltu_mis s a b imm _ Hc Hal H).
  - exact (Rz_step_bltu s a b imm Q (fun h => ltac:(rewrite Hc in h; discriminate)) Hz H).
Qed.
Lemma step_bgeu_mis s a b imm P
  (Hc: cw_bgeu (getr s a) (getr s b) = true) (Hal: ~ Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
  T8Sim.step (Bgeu a b imm) s P -> False.
Proof.
  unfold T8Sim.step, run. simpl.
  assert (E4: Zmod.unsigned (4 : Zmod (Z.pow_pos 2 32)) = 4) by reflexivity.
  unfold Utility.add in Hal. simpl in Hal. unfold cw_bgeu in Hc.
  change (getr (start s) a) with (getr s a). change (getr (start s) b) with (getr s b).
  simpl in Hc. rewrite Hc. unfold Monads.when. simpl. rewrite E4.
  mis_tac.
Qed.
Lemma StepRz_bgeu a b imm : StepRz (Bgeu a b imm).
Proof.
  intros s Q Hz H.
  destruct (cw_bgeu (getr s a) (getr s b)) eqn:Hc.
  - destruct (Z.eq_dec (Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4) 0) as [Hal|Hal].
    + exact (Rz_step_bgeu s a b imm Q (fun _ => Hal) Hz H).
    + exfalso. exact (step_bgeu_mis s a b imm _ Hc Hal H).
  - exact (Rz_step_bgeu s a b imm Q (fun h => ltac:(rewrite Hc in h; discriminate)) Hz H).
Qed.
Lemma StepRz_beq a b imm : StepRz (Beq a b imm).
Proof.
  intros s Q Hz H.
  destruct (Utility.reg_eqb (getr s a) (getr s b)) eqn:Hc.
  - destruct (Z.eq_dec (Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4) 0) as [Hal|Hal].
    + exact (Rz_step_beq s a b imm Q (fun _ => Hal) Hz H).
    + exfalso. exact (step_beq_mis s a b imm _ Hc Hal H).
  - exact (Rz_step_beq s a b imm Q (fun h => ltac:(rewrite Hc in h; discriminate)) Hz H).
Qed.
Lemma StepRz_addi rd a imm : 0 <= rd < 32 -> StepRz (Addi rd a imm).   Proof. intros Hr s Q Hz H. exact (Rz_step_addi s rd a imm Q Hr Hz H). Qed.
Lemma StepRz_lui rd imm : 0 <= rd < 32 -> StepRz (Lui rd imm).   Proof. intros Hr s Q Hz H. exact (Rz_step_lui s rd imm Q Hr Hz H). Qed.
Lemma StepRz_auipc rd imm : 0 <= rd < 32 -> StepRz (Auipc rd imm).   Proof. intros Hr s Q Hz H. exact (Rz_step_auipc s rd imm Q Hr Hz H). Qed.
Lemma StepRz_lbu rd a imm : 0 <= rd < 32 -> StepRz (Lbu rd a imm).   Proof. intros Hr s Q Hz H. exact (Rz_step_lbu s rd a imm Q Hr Hz H). Qed.
Lemma StepRz_sw a b imm : StepRz (Sw a b imm).   Proof. intros s Q Hz H. exact (Rz_step_sw s a b imm Q Hz H). Qed.
Lemma StepRz_slli rd a imm : 0 <= rd < 32 -> StepRz (Slli rd a imm).   Proof. intros Hr s Q Hz H. exact (Rz_step_slli s rd a imm Q Hr Hz H). Qed.
Lemma StepRz_srli rd a imm : 0 <= rd < 32 -> StepRz (Srli rd a imm).   Proof. intros Hr s Q Hz H. exact (Rz_step_srli s rd a imm Q Hr Hz H). Qed.
Lemma StepRz_srai rd a imm : 0 <= rd < 32 -> StepRz (Srai rd a imm).   Proof. intros Hr s Q Hz H. exact (Rz_step_srai s rd a imm Q Hr Hz H). Qed.
Lemma StepRz_andi rd a imm : 0 <= rd < 32 -> StepRz (Decode.Andi rd a imm).   Proof. intros Hr s Q Hz H. exact (Rz_step_andi s rd a imm Q Hr Hz H). Qed.
Lemma StepRz_ori rd a imm : 0 <= rd < 32 -> StepRz (Decode.Ori rd a imm).   Proof. intros Hr s Q Hz H. exact (Rz_step_ori s rd a imm Q Hr Hz H). Qed.
Lemma StepRz_xori rd a imm : 0 <= rd < 32 -> StepRz (Decode.Xori rd a imm).   Proof. intros Hr s Q Hz H. exact (Rz_step_xori s rd a imm Q Hr Hz H). Qed.
Lemma StepRz_slti rd a imm : 0 <= rd < 32 -> StepRz (Decode.Slti rd a imm).   Proof. intros Hr s Q Hz H. exact (Rz_step_slti s rd a imm Q Hr Hz H). Qed.
Lemma StepRz_sltiu rd a imm : 0 <= rd < 32 -> StepRz (Decode.Sltiu rd a imm).   Proof. intros Hr s Q Hz H. exact (Rz_step_sltiu s rd a imm Q Hr Hz H). Qed.
Lemma StepRz_add rd a b : 0 <= rd < 32 -> StepRz (Decode.Add rd a b).   Proof. intros Hr s Q Hz H. exact (Rz_step_add s rd a b Q Hr Hz H). Qed.
Lemma StepRz_sub rd a b : 0 <= rd < 32 -> StepRz (Decode.Sub rd a b).   Proof. intros Hr s Q Hz H. exact (Rz_step_sub s rd a b Q Hr Hz H). Qed.
Lemma StepRz_and rd a b : 0 <= rd < 32 -> StepRz (Decode.And rd a b).   Proof. intros Hr s Q Hz H. exact (Rz_step_and s rd a b Q Hr Hz H). Qed.
Lemma StepRz_or rd a b : 0 <= rd < 32 -> StepRz (Decode.Or rd a b).   Proof. intros Hr s Q Hz H. exact (Rz_step_or s rd a b Q Hr Hz H). Qed.
Lemma StepRz_xor rd a b : 0 <= rd < 32 -> StepRz (Decode.Xor rd a b).   Proof. intros Hr s Q Hz H. exact (Rz_step_xor s rd a b Q Hr Hz H). Qed.
Lemma StepRz_slt rd a b : 0 <= rd < 32 -> StepRz (Decode.Slt rd a b).   Proof. intros Hr s Q Hz H. exact (Rz_step_slt s rd a b Q Hr Hz H). Qed.
Lemma StepRz_sltu rd a b : 0 <= rd < 32 -> StepRz (Decode.Sltu rd a b).   Proof. intros Hr s Q Hz H. exact (Rz_step_sltu s rd a b Q Hr Hz H). Qed.
Lemma StepRz_sll rd a b : 0 <= rd < 32 -> StepRz (Decode.Sll rd a b).   Proof. intros Hr s Q Hz H. exact (Rz_step_sll s rd a b Q Hr Hz H). Qed.
Lemma StepRz_srl rd a b : 0 <= rd < 32 -> StepRz (Decode.Srl rd a b).   Proof. intros Hr s Q Hz H. exact (Rz_step_srl s rd a b Q Hr Hz H). Qed.
Lemma StepRz_sra rd a b : 0 <= rd < 32 -> StepRz (Decode.Sra rd a b).   Proof. intros Hr s Q Hz H. exact (Rz_step_sra s rd a b Q Hr Hz H). Qed.

Require Import t8.T8Validate t8.T8Run2 t8.T8Step.
From compcert.riscV Require Import Asm.
Import ListNotations.

Lemma expand_StepRz ge addr symtab rs m e pc ins l
  (Hops: ops_ok ge addr symtab rs ins \/ memops_ok addr m rs ins) :
  expand e pc ins = Some l -> forall i, In (IInstruction i) l -> StepRz i.
Proof.
  intros H i Hi. 
  destruct ins;
  try (solve [destruct Hops as [Hops|Hops]; simpl in Hops; contradiction]);
  cbn [expand] in H; try discriminate;
  repeat match type of H with
  | context [bind ?o _] => let E := fresh "E" in destruct o eqn:E; cbn [bind] in H
  end;
  try discriminate; inversion H; subst; cbn [In] in Hi;
  repeat (destruct Hi as [Hi|Hi]; [inversion Hi; subst; clear Hi|]); try contradiction;
  match goal with
  | |- StepRz (Addi _ _ _) => apply StepRz_addi; first [apply rnum_small | lia]
  | |- StepRz (Lui _ _) => apply StepRz_lui; first [apply rnum_small | lia]
  | |- StepRz (Auipc _ _) => apply StepRz_auipc; first [apply rnum_small | lia]
  | |- StepRz (Lbu _ _ _) => apply StepRz_lbu; first [apply rnum_small | lia]
  | |- StepRz (Slli _ _ _) => apply StepRz_slli; first [apply rnum_small | lia]
  | |- StepRz (Srli _ _ _) => apply StepRz_srli; first [apply rnum_small | lia]
  | |- StepRz (Srai _ _ _) => apply StepRz_srai; first [apply rnum_small | lia]
  | |- StepRz (Decode.Andi _ _ _) => apply StepRz_andi; first [apply rnum_small | lia]
  | |- StepRz (Decode.Ori _ _ _) => apply StepRz_ori; first [apply rnum_small | lia]
  | |- StepRz (Decode.Xori _ _ _) => apply StepRz_xori; first [apply rnum_small | lia]
  | |- StepRz (Decode.Slti _ _ _) => apply StepRz_slti; first [apply rnum_small | lia]
  | |- StepRz (Decode.Sltiu _ _ _) => apply StepRz_sltiu; first [apply rnum_small | lia]
  | |- StepRz (Decode.Add _ _ _) => apply StepRz_add; first [apply rnum_small | lia]
  | |- StepRz (Decode.Sub _ _ _) => apply StepRz_sub; first [apply rnum_small | lia]
  | |- StepRz (Decode.And _ _ _) => apply StepRz_and; first [apply rnum_small | lia]
  | |- StepRz (Decode.Or _ _ _) => apply StepRz_or; first [apply rnum_small | lia]
  | |- StepRz (Decode.Xor _ _ _) => apply StepRz_xor; first [apply rnum_small | lia]
  | |- StepRz (Decode.Slt _ _ _) => apply StepRz_slt; first [apply rnum_small | lia]
  | |- StepRz (Decode.Sltu _ _ _) => apply StepRz_sltu; first [apply rnum_small | lia]
  | |- StepRz (Decode.Sll _ _ _) => apply StepRz_sll; first [apply rnum_small | lia]
  | |- StepRz (Decode.Srl _ _ _) => apply StepRz_srl; first [apply rnum_small | lia]
  | |- StepRz (Decode.Sra _ _ _) => apply StepRz_sra; first [apply rnum_small | lia]
  | |- StepRz (Sw _ _ _) => apply StepRz_sw
  | |- StepRz (Beq _ _ _) => apply StepRz_beq
  | |- StepRz (Bne _ _ _) => apply StepRz_bne
  | |- StepRz (Blt _ _ _) => apply StepRz_blt
  | |- StepRz (Bge _ _ _) => apply StepRz_bge
  | |- StepRz (Bltu _ _ _) => apply StepRz_bltu
  | |- StepRz (Bgeu _ _ _) => apply StepRz_bgeu
  | |- StepRz (Jal _ _) => apply StepRz_jal; lia
  end.
Qed.
Print Assumptions expand_StepRz.