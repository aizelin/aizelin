(** * C4a, C4c : PMP par processus.

    Chaque processus a sa configuration [pmpcfg0] et ses registres d'adresses [pmpaddr0..3] (en indices de mot),
    écrits par sa routine de réglage (C4c, appelée par le stub de sortie) :
    - producteur, [cfgP0] = 0x0B000D00, adresses 0x800, 0xC00, 0x1000, 0x1800 (soit 0x2000, 0x3000, 0x4000, 0x6000) :
      entrée 0 éteinte, entrée 1 TOR R+X [0x2000, 0x3000) (son code et ses constantes), entrée 2 éteinte, entrée 3
      TOR R+W [0x4000, 0x6000) (sa pile) ; tout le reste est interdit en mode U (aucune entrée ne le couvre) ;
    - consommateur, [cfgP1] = 0x0B000D08, adresses 0xC00, 0x1000, 0x1800, 0x4004C00 (soit 0x3000, 0x4000, 0x6000,
      0x10013000) : entrée 0 TOR interdite [0, 0x3000), entrée 1 TOR R+X [0x3000, 0x4000) (son code), entrée 2
      éteinte, entrée 3 TOR R+W [0x6000, 0x10013000) (sa pile et le port de sortie).
    Le code d'un processus n'est donc ni lisible ni exécutable par l'autre (C4c).  En mode M (sans verrou), seul
    compte qu'aucun accès n'enjambe une frontière d'entrée allumée : [0, 0x2000), [0x2000, 0x3000) et [0x3000, 0x4000)
    sont chacun entièrement accessibles au noyau sous les deux réglages. *)

From Coq Require Import ZArith List Lia.
Require Import riscv.Spec.Machine.
Require Import processor.PmpSpec.

Local Open Scope Z_scope.

Definition cfgP0 : Z := 0x0B000D00.
Definition cfgP1 : Z := 0x0B000D08.
(** N = 3 : le processus 2 (boucle [yield] à 0x1C00) n'a que son code : entrée 1 TOR R+X [0x1C00, 0x1E00), les trois autres
    éteintes ; aucun accès en écriture, aucune pile. *)
Definition cfgP2 : Z := 0x00000D00.

(** Les registres d'adresses du processus de configuration [c]. *)
Definition adr0 (c: Z) : Z := if Z.eqb c cfgP0 then 0x800 else if Z.eqb c cfgP2 then 0x700 else 0xC00.
Definition adr1 (c: Z) : Z := if Z.eqb c cfgP0 then 0xC00 else if Z.eqb c cfgP2 then 0x780 else 0x1000.
Definition adr2 (c: Z) : Z := if Z.eqb c cfgP0 then 0x1000 else if Z.eqb c cfgP2 then 0x780 else 0x1800.
Definition adr3 (c: Z) : Z := if Z.eqb c cfgP0 then 0x1800 else if Z.eqb c cfgP2 then 0x780 else 0x4004C00.

(** La règle PMP sous le réglage complet du processus [c]. *)
Definition pmpP (c: Z) (md: PrivMode) (at_: AccessType) (addr sz: Z) : bool :=
  pmp_ok c (adr0 c) (adr1 c) (adr2 c) (adr3 c) md at_ addr sz.

(** Les comparaisons de mots se règlent par [lia] une fois les quotients posés comme atomes. *)
Ltac cmp_rw :=
  repeat match goal with
  | |- context [(?x <? ?y)] =>
      first [ rewrite (proj2 (Z.ltb_lt x y) ltac:(lia)) | rewrite (proj2 (Z.ltb_ge x y) ltac:(lia)) ]
  | |- context [(?x <=? ?y)] =>
      first [ rewrite (proj2 (Z.leb_le x y) ltac:(lia)) | rewrite (proj2 (Z.leb_gt x y) ltac:(lia)) ]
  end.

Ltac pmp_prove :=
  cbv [pmpP pmp_ok entry_match entry_ok region pmp_cfg pmp_addr overlaps contains perm cfg_r cfg_w cfg_x
       cfgP0 cfgP1 cfgP2 adr0 adr1 adr2 adr3];
  cbn; cmp_rw; cbn; try reflexivity; try (match goal with a : AccessType |- _ => destruct a; reflexivity end).

(** Bornes en indices de mot d'un accès [addr, addr + sz). *)
Ltac wbounds addr sz :=
  assert (Hwa: 4 * (addr / 4) <= addr < 4 * (addr / 4) + 4) by (Z.div_mod_to_equations; lia);
  assert (Hwb: 4 * ((addr + sz - 1) / 4) <= addr + sz - 1 < 4 * ((addr + sz - 1) / 4) + 4)
    by (Z.div_mod_to_equations; lia);
  generalize (addr / 4) (( addr + sz - 1) / 4) Hwa Hwb; intros.

Section Cfg.
  Variable cfg : Z.
  Hypothesis Hcfg : cfg = cfgP0 \/ cfg = cfgP1 \/ cfg = cfgP2.

  (** Mode M : [0, 0x1C00), [0x2000, 0x3000) et [0x3000, 0x4000) sont chacun accessibles en entier (la PMP du processus 2
      a ses frontières en 0x1C00 et 0x1E00). *)
  Lemma pmp_p_machine_low addr sz at_ :
    0 <= addr -> addr + sz <= 0x1C00 -> 1 <= sz -> pmpP cfg Machine at_ addr sz = true.
  Proof.
    intros Hlo Hhi Hsz. destruct Hcfg as [-> | [-> | ->]]; wbounds addr sz; pmp_prove.
  Qed.

  Lemma pmp_p_machine_idle addr sz at_ :
    0x1C00 <= addr -> addr + sz <= 0x1E00 -> 1 <= sz -> pmpP cfg Machine at_ addr sz = true.
  Proof.
    intros Hlo Hhi Hsz. destruct Hcfg as [-> | [-> | ->]]; wbounds addr sz; pmp_prove.
  Qed.

  Lemma pmp_p_machine_mid0 addr sz at_ :
    0x2000 <= addr -> addr + sz <= 0x3000 -> 1 <= sz -> pmpP cfg Machine at_ addr sz = true.
  Proof.
    intros Hlo Hhi Hsz. destruct Hcfg as [-> | [-> | ->]]; wbounds addr sz; pmp_prove.
  Qed.

  Lemma pmp_p_machine_mid1 addr sz at_ :
    0x3000 <= addr -> addr + sz <= 0x4000 -> 1 <= sz -> pmpP cfg Machine at_ addr sz = true.
  Proof.
    intros Hlo Hhi Hsz. destruct Hcfg as [-> | [-> | ->]]; wbounds addr sz; pmp_prove.
  Qed.

  Lemma pmp_p_low_denied addr sz at_ :
    0 <= addr -> addr + sz <= 0x1C00 -> 1 <= sz -> pmpP cfg User at_ addr sz = false.
  Proof.
    intros Hlo Hhi Hsz. destruct Hcfg as [-> | [-> | ->]]; wbounds addr sz; pmp_prove.
  Qed.
End Cfg.

(** Le code du processus : lisible et exécutable par lui seul. *)
Lemma pmp_p0_code addr sz at_ :
  (at_ = Load \/ at_ = Instr) -> 0x2000 <= addr -> addr + sz <= 0x3000 -> 1 <= sz ->
  pmpP cfgP0 User at_ addr sz = true.
Proof.
  intros Hat Hlo Hhi Hsz. wbounds addr sz. destruct Hat as [-> | ->]; pmp_prove.
Qed.

Lemma pmp_p1_code addr sz at_ :
  (at_ = Load \/ at_ = Instr) -> 0x3000 <= addr -> addr + sz <= 0x4000 -> 1 <= sz ->
  pmpP cfgP1 User at_ addr sz = true.
Proof.
  intros Hat Hlo Hhi Hsz. wbounds addr sz. destruct Hat as [-> | ->]; pmp_prove.
Qed.

Lemma pmp_p0_other_code addr sz at_ :
  0x3000 <= addr -> addr + sz <= 0x4000 -> 1 <= sz -> pmpP cfgP0 User at_ addr sz = false.
Proof.
  intros Hlo Hhi Hsz. wbounds addr sz. pmp_prove.
Qed.

Lemma pmp_p1_other_code addr sz at_ :
  0x2000 <= addr -> addr + sz <= 0x3000 -> 1 <= sz -> pmpP cfgP1 User at_ addr sz = false.
Proof.
  intros Hlo Hhi Hsz. wbounds addr sz. pmp_prove.
Qed.

(** Producteur : sa pile [0x4000, 0x6000) est accessible, celle du consommateur et le port de sortie ne le sont pas. *)
Lemma pmp_p0_stack addr sz at_ :
  (at_ = Load \/ at_ = Store) -> 0x4000 <= addr -> addr + sz <= 0x6000 -> 1 <= sz ->
  pmpP cfgP0 User at_ addr sz = true.
Proof.
  intros Hat Hlo Hhi Hsz. wbounds addr sz. destruct Hat as [-> | ->]; pmp_prove.
Qed.

Lemma pmp_p0_denied addr sz at_ :
  0x6000 <= addr -> addr + sz <= 0x10013000 -> 1 <= sz -> pmpP cfgP0 User at_ addr sz = false.
Proof.
  intros Hlo Hhi Hsz. wbounds addr sz. pmp_prove.
Qed.

(** Consommateur : sa pile [0x6000, 0x8000) et le port de sortie sont accessibles, la pile du producteur ne l'est pas. *)
Lemma pmp_p1_data addr sz at_ :
  (at_ = Load \/ at_ = Store) -> 0x6000 <= addr -> addr + sz <= 0x10013000 -> 1 <= sz ->
  pmpP cfgP1 User at_ addr sz = true.
Proof.
  intros Hat Hlo Hhi Hsz. wbounds addr sz. destruct Hat as [-> | ->]; pmp_prove.
Qed.

Lemma pmp_p1_denied addr sz at_ :
  0x4000 <= addr -> addr + sz <= 0x6000 -> 1 <= sz -> pmpP cfgP1 User at_ addr sz = false.
Proof.
  intros Hlo Hhi Hsz. wbounds addr sz. pmp_prove.
Qed.

(** ** Confinement : ce que la PMP autorise en mode U, réciproquement. *)
Ltac conf_prove addr sz H :=
  wbounds addr sz;
  cbv [pmpP pmp_ok entry_match entry_ok region pmp_cfg pmp_addr overlaps contains perm cfg_r cfg_w cfg_x
       cfgP0 cfgP1 cfgP2 adr0 adr1 adr2 adr3] in H;
  cbn in H;
  repeat match type of H with
  | context [ if ?c then _ else _ ] => destruct c eqn:?; cbn in H
  end;
  try discriminate H;
  repeat match goal with
  | E : (_ && _)%bool = true |- _ => apply Bool.andb_true_iff in E; destruct E
  | E : (_ && _)%bool = false |- _ => apply Bool.andb_false_iff in E
  | E : (_ <? _) = true |- _ => apply Z.ltb_lt in E
  | E : (_ <? _) = false |- _ => apply Z.ltb_ge in E
  | E : (_ <=? _) = true |- _ => apply Z.leb_le in E
  | E : (_ <=? _) = false |- _ => apply Z.leb_gt in E
  end;
  first [ lia | (repeat match goal with E : _ \/ _ |- _ => destruct E end; lia) ].

(** Un rangement du producteur tombe dans sa pile ; un rangement du consommateur dans [0x6000, 0x10013000). *)
Lemma pmp_p0_store_confined addr sz :
  1 <= sz -> pmpP cfgP0 User Store addr sz = true -> 0x4000 <= addr /\ addr + sz <= 0x6000.
Proof. intros Hsz H. conf_prove addr sz H. Qed.

Lemma pmp_p1_store_confined addr sz :
  1 <= sz -> pmpP cfgP1 User Store addr sz = true -> 0x6000 <= addr /\ addr + sz <= 0x10013000.
Proof. intros Hsz H. conf_prove addr sz H. Qed.

(** C4c : un chargement du producteur tombe dans son code ou sa pile ; son fetch, dans son code.  De même pour le
    consommateur (son code ; sa pile et le port). *)
Lemma pmp_p0_load_confined addr sz :
  1 <= sz -> pmpP cfgP0 User Load addr sz = true ->
  (0x2000 <= addr /\ addr + sz <= 0x3000) \/ (0x4000 <= addr /\ addr + sz <= 0x6000).
Proof. intros Hsz H. conf_prove addr sz H. Qed.

Lemma pmp_p0_fetch_confined addr sz :
  1 <= sz -> pmpP cfgP0 User Instr addr sz = true -> 0x2000 <= addr /\ addr + sz <= 0x3000.
Proof. intros Hsz H. conf_prove addr sz H. Qed.

Lemma pmp_p1_load_confined addr sz :
  1 <= sz -> pmpP cfgP1 User Load addr sz = true ->
  (0x3000 <= addr /\ addr + sz <= 0x4000) \/ (0x6000 <= addr /\ addr + sz <= 0x10013000).
Proof. intros Hsz H. conf_prove addr sz H. Qed.

Lemma pmp_p1_fetch_confined addr sz :
  1 <= sz -> pmpP cfgP1 User Instr addr sz = true -> 0x3000 <= addr /\ addr + sz <= 0x4000.
Proof. intros Hsz H. conf_prove addr sz H. Qed.

(** Processus 2 : son code [0x1C00, 0x1E00) est lisible et exécutable ; rien d'autre n'est accessible, aucun rangement. *)
Lemma pmp_p2_code addr sz at_ :
  (at_ = Load \/ at_ = Instr) -> 0x1C00 <= addr -> addr + sz <= 0x1E00 -> 1 <= sz ->
  pmpP cfgP2 User at_ addr sz = true.
Proof.
  intros Hat Hlo Hhi Hsz. wbounds addr sz. destruct Hat as [-> | ->]; pmp_prove.
Qed.

Lemma pmp_p2_store_none addr sz : 1 <= sz -> pmpP cfgP2 User Store addr sz = false.
Proof.
  intros Hsz. destruct (pmpP cfgP2 User Store addr sz) eqn:E; [exfalso | reflexivity]. conf_prove addr sz E.
Qed.

Lemma pmp_p2_load_confined addr sz :
  1 <= sz -> pmpP cfgP2 User Load addr sz = true -> 0x1C00 <= addr /\ addr + sz <= 0x1E00.
Proof. intros Hsz H. conf_prove addr sz H. Qed.

Lemma pmp_p2_fetch_confined addr sz :
  1 <= sz -> pmpP cfgP2 User Instr addr sz = true -> 0x1C00 <= addr /\ addr + sz <= 0x1E00.
Proof. intros Hsz H. conf_prove addr sz H. Qed.

(** Les codes des deux autres processus ne sont ni lisibles ni exécutables par le processus 2, et inversement. *)
Lemma pmp_p0_p2_code addr sz at_ :
  0x1C00 <= addr -> addr + sz <= 0x1E00 -> 1 <= sz -> pmpP cfgP0 User at_ addr sz = false.
Proof. intros Hlo Hhi Hsz. wbounds addr sz. pmp_prove. Qed.

Lemma pmp_p1_p2_code addr sz at_ :
  0x1C00 <= addr -> addr + sz <= 0x1E00 -> 1 <= sz -> pmpP cfgP1 User at_ addr sz = false.
Proof. intros Hlo Hhi Hsz. wbounds addr sz. pmp_prove. Qed.

Lemma pmp_p2_other_code addr sz at_ :
  0x2000 <= addr -> addr + sz <= 0x4000 -> 1 <= sz -> pmpP cfgP2 User at_ addr sz = false.
Proof. intros Hlo Hhi Hsz. wbounds addr sz. pmp_prove. Qed.

(** Aucun rangement du mode U dans le code des trois programmes. *)
Lemma pmp_p_code_store cfg addr sz :
  cfg = cfgP0 \/ cfg = cfgP1 \/ cfg = cfgP2 -> 0x1C00 <= addr -> addr + sz <= 0x4000 -> 1 <= sz ->
  pmpP cfg User Store addr sz = false.
Proof.
  intros Hcfg Hlo Hhi Hsz. destruct (pmpP cfg User Store addr sz) eqn:E; [exfalso | reflexivity].
  destruct Hcfg as [-> | [-> | ->]].
  - pose proof (pmp_p0_store_confined addr sz Hsz E). lia.
  - pose proof (pmp_p1_store_confined addr sz Hsz E). lia.
  - rewrite pmp_p2_store_none in E by lia. discriminate E.
Qed.
