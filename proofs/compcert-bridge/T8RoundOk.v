(** * T8 : voie B, étape 2b : [ok_redR] des listes [Lsr tk] et [Lyr]

    Les listes de segments de boucle du producteur ne dépendent de l'état que par l'alignement du [pc] : [alz s] (le [pc] est
    [ZToReg a] avec [a] multiple de 4) est conservé par chaque instruction permise ([alz_redR]), et alors [okR] tient quel que soit le
    résultat du [beq]. [ok_redR_alz] : une liste d'instructions permises est [ok_redR] dès que [alz s]. *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Link t8.T8LinkCrt0 t8.T8LinkSegMain6 t8.T8LinkSegMain9 t8.T8StepsRed t8.T8RzSeg t8.T8Kernel t8.T8RoundSim.
Import ListNotations.
Local Open Scope Z_scope.

Definition alz (s : st) : Prop := exists a, pc s = ZToReg a /\ a mod 4 = 0.

Definition allowed (i : InstructionI) : Prop :=
  match i with
  | Addi _ _ _ | Decode.Add _ _ _ | Auipc _ _ => rf i
  | Sw _ _ _ | Lbu _ _ _ => True
  | Jal _ imm => imm mod 4 = 0
  | Beq _ _ imm => imm mod 4 = 0
  | _ => False
  end.

Lemma mod4_add a b : a mod 4 = 0 -> b mod 4 = 0 -> (a + b) mod 4 = 0.
Proof. intros Ha Hb. rewrite Z.add_mod by discriminate. rewrite Ha, Hb. reflexivity. Qed.

Lemma al_jump a imm : a mod 4 = 0 -> imm mod 4 = 0 -> Zmod.unsigned (Utility.add (ZToReg a : W) (ZToReg imm)) mod 4 = 0.
Proof.
  intros Ha Hi. rewrite zadd_zreg, unsigned_zreg.
  pose proof (Z.div_mod a 4 ltac:(discriminate)) as Da. pose proof (Z.div_mod imm 4 ltac:(discriminate)) as Db.
  assert (Hp : a + imm = 4 * (a / 4 + imm / 4)) by (rewrite Ha in Da; rewrite Hi in Db; lia). rewrite Hp.
  change 4294967296 with (4 * 1073741824). rewrite Z.mul_mod_distr_l by discriminate. rewrite Z.mul_comm. apply Z.mod_mul. discriminate.
Qed.

Lemma alz_redR i s : allowed i -> alz s -> alz (redR i s) /\ okR i s.
Proof.
  intros Hal (a & Hpc & Ha). destruct i; try contradiction; cbn [allowed] in Hal.
  all: first
    [ ( match goal with |- alz (redR (Jal _ ?imm) _) /\ _ =>
          cbn [redR redS okR okI]; unfold jalst; split;
          [ exists (a + imm); split; [cbn [pc]; rewrite Hpc; apply zadd_zreg | apply mod4_add; assumption]
          | rewrite Hpc; apply al_jump; assumption ] end )
    | ( match goal with |- alz (redR (Beq ?x ?y ?imm) _) /\ _ =>
          cbn [redR okR]; split;
          [ destruct (Utility.reg_eqb (getr s x) (getr s y));
            [ exists (a + imm); split; [cbn [pc]; rewrite Hpc; apply zadd_zreg | apply mod4_add; assumption]
            | exists (a + 4); split; [rewrite pc_adv, Hpc; apply zadd_zreg | apply mod4_add; [assumption | reflexivity]] ]
          | intros _; rewrite Hpc; apply al_jump; assumption ] end )
    | ( cbn [redR redS okR okI]; split; [|exact I]; exists (a + 4); split; [|apply mod4_add; [assumption | reflexivity]];
        first [ exact (red_pc _ _ _ Hal Hpc)
              | exact (swst_pc _ _ _ _ _ Hpc)
              | ( unfold lbst; rewrite pc_adv, pc_setr, Hpc; apply zadd_zreg ) ] ) ].
Qed.

Lemma ok_redR_alz (l : list InstructionI) : forall s, Forall allowed l -> alz s -> ok_redR l s.
Proof.
  induction l as [|i r IH]; intros s Hf Hs; [exact I|].
  inversion Hf as [|? ? Hi Hr]; subst. cbn [ok_redR].
  destruct (alz_redR i s Hi Hs) as (A & B). split; [exact B|]. exact (IH _ Hr A).
Qed.


Lemma jv_const u a : (a = 0x2048 \/ a = 0x206c) -> getr u 1 = ZToReg a -> jv u 1 = ZToReg a.
Proof.
  intros [-> | ->] H; unfold jv; rewrite H; vm_compute; reflexivity.
Qed.

Lemma allowed_tac_Lsr (tk : bool) : Forall allowed (tl (Lsr tk)).
Proof.
  destruct tk; cbn [Lsr tl app]; repeat constructor; cbn [allowed rf]; repeat split; try reflexivity; lia.
Qed.

Lemma allowed_tac_Lyr : Forall allowed (tl Lyr).
Proof.
  cbn [Lyr tl]; repeat constructor; cbn [allowed rf]; repeat split; try reflexivity; lia.
Qed.

Lemma ok_head_jalr u a rest : (a = 0x2048 \/ a = 0x206c) -> getr u 1 = ZToReg a -> Forall allowed rest ->
  ok_redR (Jalr 0 1 0 :: rest) u.
Proof.
  intros Ha H1 Hf. cbn [ok_redR]. split.
  - cbn [okR]. repeat split. rewrite (jv_const u a Ha H1), unsigned_zreg. destruct Ha as [-> | ->]; vm_compute; reflexivity.
  - apply ok_redR_alz; [exact Hf|]. exists a. split; [|destruct Ha as [-> | ->]; reflexivity].
    cbn [redR pc]. exact (jv_const u a Ha H1).
Qed.

Lemma ok_Lsr tk u : getr u 1 = ZToReg 0x2048 -> ok_redR (Lsr tk) u.
Proof.
  intros H. pose proof (allowed_tac_Lsr tk) as Hf.
  assert (E : Lsr tk = Jalr 0 1 0 :: tl (Lsr tk)) by (destruct tk; reflexivity).
  rewrite E. exact (ok_head_jalr u 0x2048 _ (or_introl eq_refl) H Hf).
Qed.

Lemma ok_Lyr u : getr u 1 = ZToReg 0x206c -> ok_redR Lyr u.
Proof.
  intros H. pose proof allowed_tac_Lyr as Hf.
  assert (E : Lyr = Jalr 0 1 0 :: tl Lyr) by reflexivity.
  rewrite E. exact (ok_head_jalr u 0x206c _ (or_intror eq_refl) H Hf).
Qed.

Print Assumptions ok_Lsr.
Print Assumptions ok_Lyr.
