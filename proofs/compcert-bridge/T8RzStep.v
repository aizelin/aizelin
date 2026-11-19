(** * T8 : [Rz] conservée par un pas d'instruction (formes à écriture de registre, [lbu], [sw], [jal], [jalr 0], [auipc],
    branchements [beq], [bne], [blt], [bge], [bltu], [bgeu])

    Pour chaque forme de [T8Link.step_*] / [T8Mem.step_*] / [T8Sim.step_*] dont l'équation est de la forme
    [step i s P = P (adv (setr s rd v))] (ou [storew]), [Rz s] et [rd] entre 0 et 31 donnent : si [step i s Q] tient, alors
    [step i s (fun s1 => Q s1 /\ Rz s1)] tient.

    NON FAIT : le branchement dans les théorèmes de boucle de T8Run2/T8Prod/T8Cons (ou dans [sim_runx_c], T8ExtConf.v, via
    l'invariant [Inv]). *)
From Coq Require Import ZArith List Lia Bool.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode.
Require Import t8.T8Sim t8.T8Link t8.T8Mem t8.T8Ext t8.T8Kernel t8.T8Rz.
Local Open Scope Z_scope.

Ltac rzs lem := intros Hr Hz H; rewrite lem in *; split; [exact H | exact (Rz_mkst _ _ _ (Rz_setr _ _ _ Hr Hz))].

Section Forms.
  Variables (s : st) (rd a b imm : Z) (Q : st -> Prop).
  Local Notation RZ i := (0 <= rd < 32 -> Rz s -> T8Sim.step i s Q -> T8Sim.step i s (fun s1 => Q s1 /\ Rz s1)).

  Lemma Rz_step_addi : RZ (Addi rd a imm).   Proof. rzs step_addi. Qed.
  Lemma Rz_step_lui : RZ (Lui rd imm).       Proof. rzs step_lui. Qed.
  Lemma Rz_step_add : RZ (Decode.Add rd a b). Proof. rzs step_add. Qed.
  Lemma Rz_step_sub : RZ (Decode.Sub rd a b). Proof. rzs step_sub. Qed.
  Lemma Rz_step_and : RZ (Decode.And rd a b). Proof. rzs step_and. Qed.
  Lemma Rz_step_or : RZ (Decode.Or rd a b).   Proof. rzs step_or. Qed.
  Lemma Rz_step_xor : RZ (Decode.Xor rd a b). Proof. rzs step_xor. Qed.
  Lemma Rz_step_andi : RZ (Decode.Andi rd a imm). Proof. rzs step_andi. Qed.
  Lemma Rz_step_ori : RZ (Decode.Ori rd a imm).   Proof. rzs step_ori. Qed.
  Lemma Rz_step_xori : RZ (Decode.Xori rd a imm). Proof. rzs step_xori. Qed.
  Lemma Rz_step_slt : RZ (Decode.Slt rd a b).   Proof. rzs step_slt. Qed.
  Lemma Rz_step_sltu : RZ (Decode.Sltu rd a b). Proof. rzs step_sltu. Qed.
  Lemma Rz_step_slti : RZ (Decode.Slti rd a imm).   Proof. rzs step_slti. Qed.
  Lemma Rz_step_sltiu : RZ (Decode.Sltiu rd a imm). Proof. rzs step_sltiu. Qed.
  Lemma Rz_step_srli : RZ (Srli rd a imm). Proof. rzs step_srli. Qed.
  Lemma Rz_step_srai : RZ (Srai rd a imm). Proof. rzs step_srai. Qed.
  Lemma Rz_step_slli : RZ (Slli rd a imm). Proof. rzs step_slli. Qed.
  Lemma Rz_step_sll : RZ (Decode.Sll rd a b). Proof. rzs step_sll. Qed.
  Lemma Rz_step_srl : RZ (Decode.Srl rd a b). Proof. rzs step_srl. Qed.
  Lemma Rz_step_sra : RZ (Decode.Sra rd a b). Proof. rzs step_sra. Qed.
  Lemma Rz_step_lbu : RZ (Lbu rd a imm).      Proof. rzs step_lbu. Qed.

  Lemma Rz_step_sw : Rz s -> T8Sim.step (Sw a b imm) s Q -> T8Sim.step (Sw a b imm) s (fun s1 => Q s1 /\ Rz s1).
  Proof. intros Hz H. rewrite step_sw in *. split; [exact H | exact (Rz_mkst _ _ _ (Rz_storew _ _ _ Hz))]. Qed.

  Lemma Rz_step_jal (Hal : Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
    RZ (Jal rd imm).
  Proof.
    intros Hr Hz H. rewrite step_jal in * by exact Hal.
    split; [exact H | exact (Rz_mkst _ _ _ (Rz_setr _ _ _ Hr Hz))].
  Qed.

  Lemma Rz_step_jalr0 (Hal : Zmod.unsigned (getr s a) mod 4 = 0) :
    Rz s -> T8Sim.step (Jalr 0 a 0) s Q -> T8Sim.step (Jalr 0 a 0) s (fun s1 => Q s1 /\ Rz s1).
  Proof. intros Hz H. rewrite step_jalr0 in * by exact Hal. split; [exact H | exact (Rz_mkst _ _ _ Hz)]. Qed.
  Lemma Rz_step_auipc : RZ (Auipc rd imm). Proof. rzs step_auipc. Qed.


  Lemma Rz_step_beq (Hal : Utility.reg_eqb (getr s a) (getr s b) = true -> Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
    Rz s -> T8Sim.step (Beq a b imm) s Q -> T8Sim.step (Beq a b imm) s (fun s1 => Q s1 /\ Rz s1).
  Proof. intros Hz H. rewrite step_beq in * by exact Hal. destruct (Utility.reg_eqb (getr s a) (getr s b)); split; [exact H | exact Hz | exact H | exact Hz]. Qed.

  Lemma Rz_step_bne (Hal : cw_bne (getr s a) (getr s b) = true -> Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
    Rz s -> T8Sim.step (Bne a b imm) s Q -> T8Sim.step (Bne a b imm) s (fun s1 => Q s1 /\ Rz s1).
  Proof. intros Hz H. rewrite step_bne in * by exact Hal. destruct (cw_bne (getr s a) (getr s b)); split; [exact H | exact Hz | exact H | exact Hz]. Qed.

  Lemma Rz_step_blt (Hal : cw_blt (getr s a) (getr s b) = true -> Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
    Rz s -> T8Sim.step (Blt a b imm) s Q -> T8Sim.step (Blt a b imm) s (fun s1 => Q s1 /\ Rz s1).
  Proof. intros Hz H. rewrite step_blt in * by exact Hal. destruct (cw_blt (getr s a) (getr s b)); split; [exact H | exact Hz | exact H | exact Hz]. Qed.

  Lemma Rz_step_bge (Hal : cw_bge (getr s a) (getr s b) = true -> Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
    Rz s -> T8Sim.step (Bge a b imm) s Q -> T8Sim.step (Bge a b imm) s (fun s1 => Q s1 /\ Rz s1).
  Proof. intros Hz H. rewrite step_bge in * by exact Hal. destruct (cw_bge (getr s a) (getr s b)); split; [exact H | exact Hz | exact H | exact Hz]. Qed.

  Lemma Rz_step_bltu (Hal : cw_bltu (getr s a) (getr s b) = true -> Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
    Rz s -> T8Sim.step (Bltu a b imm) s Q -> T8Sim.step (Bltu a b imm) s (fun s1 => Q s1 /\ Rz s1).
  Proof. intros Hz H. rewrite step_bltu in * by exact Hal. destruct (cw_bltu (getr s a) (getr s b)); split; [exact H | exact Hz | exact H | exact Hz]. Qed.

  Lemma Rz_step_bgeu (Hal : cw_bgeu (getr s a) (getr s b) = true -> Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
    Rz s -> T8Sim.step (Bgeu a b imm) s Q -> T8Sim.step (Bgeu a b imm) s (fun s1 => Q s1 /\ Rz s1).
  Proof. intros Hz H. rewrite step_bgeu in * by exact Hal. destruct (cw_bgeu (getr s a) (getr s b)); split; [exact H | exact Hz | exact H | exact Hz]. Qed.
End Forms.

Print Assumptions Rz_step_add.
Print Assumptions Rz_step_jal.
Print Assumptions Rz_step_beq.
Print Assumptions Rz_step_auipc.
