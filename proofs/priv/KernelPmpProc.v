(** * C4a : PMP par processus.

    Deux configurations de [pmpcfg0] (les registres d'adresses sont communs : 0x800, 0x1000, 0x1800, 0x4004C00 en
    indices de mot, soit 0x2000, 0x4000, 0x6000, 0x10013000) :
    - [cfgP0] = 0x080B0D08 : [0, 0x2000) interdit, [0x2000, 0x4000) R+X (code et rodata des deux programmes),
      [0x4000, 0x6000) R+W (pile du producteur), [0x6000, 0x10013000) interdit ;
    - [cfgP1] = 0x0B080D08 : idem, mais [0x4000, 0x6000) interdit et [0x6000, 0x10013000) R+W (pile du
      consommateur et port de sortie).
    Les deux entrées basses sont celles de l ancien réglage unique : l'accès du noyau en mode M dans [0, 0x4000) est donc inchangé.
    Reste commun : le code de l'autre processus est lisible et exécutable (écart consigné dans [docs/tcb.md]). *)

From Coq Require Import ZArith List Lia.
Require Import riscv.Spec.Machine.
Require Import processor.PmpSpec.

Local Open Scope Z_scope.

Definition cfgP0 : Z := 0x080B0D08.
Definition cfgP1 : Z := 0x0B080D08.
Definition PA0 : Z := 0x800.
Definition PA1 : Z := 0x1000.
Definition PA2 : Z := 0x1800.
Definition PA3 : Z := 0x4004C00.

(** Les comparaisons de mots se règlent par [lia] une fois les quotients posés comme atomes. *)
Ltac cmp_rw :=
  repeat match goal with
  | |- context [(?x <? ?y)] =>
      first [ rewrite (proj2 (Z.ltb_lt x y) ltac:(lia)) | rewrite (proj2 (Z.ltb_ge x y) ltac:(lia)) ]
  | |- context [(?x <=? ?y)] =>
      first [ rewrite (proj2 (Z.leb_le x y) ltac:(lia)) | rewrite (proj2 (Z.leb_gt x y) ltac:(lia)) ]
  end.

Ltac pmp_prove :=
  cbv [pmp_ok entry_match entry_ok region pmp_cfg pmp_addr overlaps contains perm cfg_r cfg_w cfg_x
       cfgP0 cfgP1 PA0 PA1 PA2 PA3];
  cbn; cmp_rw; cbn; try reflexivity; try (match goal with a : AccessType |- _ => destruct a; reflexivity end).

(** Bornes en indices de mot d'un accès [addr, addr + sz). *)
Ltac wbounds addr sz :=
  assert (Hwa: 4 * (addr / 4) <= addr < 4 * (addr / 4) + 4) by (Z.div_mod_to_equations; lia);
  assert (Hwb: 4 * ((addr + sz - 1) / 4) <= addr + sz - 1 < 4 * ((addr + sz - 1) / 4) + 4)
    by (Z.div_mod_to_equations; lia);
  generalize (addr / 4) (( addr + sz - 1) / 4) Hwa Hwb; intros.

Section Cfg.
  Variable cfg : Z.
  Hypothesis Hcfg : cfg = cfgP0 \/ cfg = cfgP1.

  (** Mode M : les deux entrées basses ne changent pas, donc ni les accès dans [0, 0x4000) du noyau. *)
  Lemma pmp_p_machine_low addr sz at_ :
    0 <= addr -> addr + sz <= 0x2000 -> 1 <= sz -> pmp_ok cfg PA0 PA1 PA2 PA3 Machine at_ addr sz = true.
  Proof.
    intros Hlo Hhi Hsz. destruct Hcfg as [-> | ->]; wbounds addr sz; pmp_prove.
  Qed.

  Lemma pmp_p_machine_mid addr sz at_ :
    0x2000 <= addr -> addr + sz <= 0x4000 -> 1 <= sz -> pmp_ok cfg PA0 PA1 PA2 PA3 Machine at_ addr sz = true.
  Proof.
    intros Hlo Hhi Hsz. destruct Hcfg as [-> | ->]; wbounds addr sz; pmp_prove.
  Qed.

  Lemma pmp_p_code_load addr sz :
    0x2000 <= addr -> addr + sz <= 0x4000 -> 1 <= sz -> pmp_ok cfg PA0 PA1 PA2 PA3 User Load addr sz = true.
  Proof.
    intros Hlo Hhi Hsz. destruct Hcfg as [-> | ->]; wbounds addr sz; pmp_prove.
  Qed.

  Lemma pmp_p_code_store addr sz :
    0x2000 <= addr -> addr + sz <= 0x4000 -> 1 <= sz -> pmp_ok cfg PA0 PA1 PA2 PA3 User Store addr sz = false.
  Proof.
    intros Hlo Hhi Hsz. destruct Hcfg as [-> | ->]; wbounds addr sz; pmp_prove.
  Qed.

  Lemma pmp_p_low_denied addr sz at_ :
    0 <= addr -> addr + sz <= 0x2000 -> 1 <= sz -> pmp_ok cfg PA0 PA1 PA2 PA3 User at_ addr sz = false.
  Proof.
    intros Hlo Hhi Hsz. destruct Hcfg as [-> | ->]; wbounds addr sz; pmp_prove.
  Qed.
End Cfg.

(** Producteur : sa pile [0x4000, 0x6000) est accessible, celle du consommateur et le port de sortie ne le sont pas. *)
Lemma pmp_p0_stack addr sz at_ :
  (at_ = Load \/ at_ = Store) -> 0x4000 <= addr -> addr + sz <= 0x6000 -> 1 <= sz ->
  pmp_ok cfgP0 PA0 PA1 PA2 PA3 User at_ addr sz = true.
Proof.
  intros Hat Hlo Hhi Hsz. wbounds addr sz. destruct Hat as [-> | ->]; pmp_prove.
Qed.

Lemma pmp_p0_denied addr sz at_ :
  0x6000 <= addr -> addr + sz <= 0x10013000 -> 1 <= sz -> pmp_ok cfgP0 PA0 PA1 PA2 PA3 User at_ addr sz = false.
Proof.
  intros Hlo Hhi Hsz. wbounds addr sz. pmp_prove.
Qed.

(** Consommateur : sa pile [0x6000, 0x8000) et le port de sortie sont accessibles, la pile du producteur ne l'est pas. *)
Lemma pmp_p1_data addr sz at_ :
  (at_ = Load \/ at_ = Store) -> 0x6000 <= addr -> addr + sz <= 0x10013000 -> 1 <= sz ->
  pmp_ok cfgP1 PA0 PA1 PA2 PA3 User at_ addr sz = true.
Proof.
  intros Hat Hlo Hhi Hsz. wbounds addr sz. destruct Hat as [-> | ->]; pmp_prove.
Qed.

Lemma pmp_p1_denied addr sz at_ :
  0x4000 <= addr -> addr + sz <= 0x6000 -> 1 <= sz -> pmp_ok cfgP1 PA0 PA1 PA2 PA3 User at_ addr sz = false.
Proof.
  intros Hlo Hhi Hsz. wbounds addr sz. pmp_prove.
Qed.
