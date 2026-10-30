(** * Règle de la protection mémoire (PMP), A4.1-A4.2 (docs/j3b-zicsr-traps.md §9).

    Partie pure : [pmp_ok cfg0 a0 a1 a2 a3 mode accès adresse taille] et ses lemmes.  La
    plateforme privilégiée ([PrivPlatform.v]) l'applique aux primitives d'accès aux données
    (décision P4 du §9.8) ; le matériel ([rv32MemFault] de [IsaRv32.v]) en est démontré égal.

    Choix (spécification privilégiée, §3.7, restreinte par les décisions du §9.2 et du §9.8) :
    - quatre entrées ([pmpcfg0] octet par octet, [pmpaddr0..3]) ; modes [OFF] et [TOR] seulement
      (décision P1 : le masque WARL 0x0F0F0F0F fixe à 0 le bit haut du champ A) ;
    - pas de verrou L (forcé à 0 par le masque) : le mode M n'est contraint que par la règle
      « une entrée qui ne couvre qu'une partie de l'accès le fait échouer » ;
    - l'entrée de plus petit numéro qui touche un octet de l'accès décide ; si aucune ne le touche,
      le mode M réussit et le mode U échoue ;
    - [pmpaddrN] porte les bits 33..2 de l'adresse physique : on raisonne en **indices de mot**
      (adresse / 4), toutes les régions sont des intervalles [lo, hi) de tels indices.

    L'accès instruction a sa règle (bit X) mais n'est pas vérifié (décision E1). *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Z.bitblast.
Require Import riscv.Spec.Machine.

Local Open Scope Z_scope.

(** ** Partie pure *)

(** Valeur gardée par une écriture de [pmpcfg0] (WARL) : le masque 0x0F0F0F0F (R, W, X et bit bas de A, décision P1),
    puis, isa-conf, un octet avec W = 1 et R = 0 (combinaison réservée par l'ISA) perd R, W et X, comme dans le modèle
    officiel Sail ; [wo] a un 1 au bit 1 des octets fautifs.  Le matériel calcule la même chose ([rv32PmpLegal],
    patches/kami/0015). *)
Definition pmp_legal (v: Z) : Z :=
  let wo := Z.land (Z.land v 33686018) (Z.lnot (Z.shiftl v 1)) in
  Z.land (Z.land v 252645135) (Z.lnot (Z.lor (Z.lor wo (Z.shiftr wo 1)) (Z.shiftl wo 1))).

Lemma pmp_legal_range (v: Z) : 0 <= pmp_legal v < 4294967296.
Proof.
  assert (E: Z.land (pmp_legal v) (Z.ones 32) = pmp_legal v).
  { unfold pmp_legal. Z.bitblast.
    (* au-delà du bit 27, le masque 0x0F0F0F0F est nul *)
    match goal with |- context [Z.testbit 252645135 ?i] =>
      replace (Z.testbit 252645135 i) with false
        by (symmetry; apply Z.bits_above_log2; [lia | change (Z.log2 252645135) with 27; lia]) end.
    rewrite ?Bool.andb_false_r, ?Bool.andb_false_l. reflexivity. }
  rewrite Z.land_ones in E by lia. rewrite <- E.
  pose proof (Z.mod_pos_bound (pmp_legal v) (2 ^ 32) ltac:(lia)) as B. change (2 ^ 32) with 4294967296 in B. exact B.
Qed.

(** Octet de configuration de l'entrée [i] et ses champs. *)
Definition pmp_cfg (cfg0: Z) (i: nat) : Z := Z.land (Z.shiftr cfg0 (8 * Z.of_nat i)) 255.
Definition cfg_r (c: Z) : bool := Z.testbit c 0.
Definition cfg_w (c: Z) : bool := Z.testbit c 1.
Definition cfg_x (c: Z) : bool := Z.testbit c 2.

Definition perm (c: Z) (at_: AccessType) : bool :=
  match at_ with
  | Load => cfg_r c
  | Store => cfg_w c
  | Instr => cfg_x c
  end.

Definition pmp_addr (a0 a1 a2 a3: Z) (i: nat) : Z :=
  match i with
  | O => a0
  | 1%nat => a1
  | 2%nat => a2
  | _ => a3
  end.

(** Région de l'entrée [i], en indices de mot : [None] si l'entrée est éteinte.  Le masque WARL
    de [pmpcfg0] (0x0F0F0F0F, A4.2) réduit le champ A à {OFF, TOR} : l'entrée est TOR si le bit
    bas de A (bit 3 de l'octet) vaut 1, et couvre alors [pmpaddr(i-1), pmpaddr(i)). *)
Definition region (cfg0 a0 a1 a2 a3: Z) (i: nat) : option (Z * Z) :=
  if Z.testbit (pmp_cfg cfg0 i) 3
  then Some (match i with O => 0 | S j => pmp_addr a0 a1 a2 a3 j end, pmp_addr a0 a1 a2 a3 i)
  else None.

(** L'accès touche les mots [w0..w1] (bornes incluses). *)
Definition overlaps (lo hi w0 w1: Z) : bool := (lo <? hi) && (lo <=? w1) && (w0 <? hi).
Definition contains (lo hi w0 w1: Z) : bool := (lo <=? w0) && (w1 <? hi).

Definition entry_match (cfg0 a0 a1 a2 a3: Z) (i: nat) (w0 w1: Z) : bool :=
  match region cfg0 a0 a1 a2 a3 i with
  | Some (lo, hi) => overlaps lo hi w0 w1
  | None => false
  end.

(** Verdict de l'entrée qui décide : elle doit couvrir tout l'accès ; en mode M (sans verrou)
    les bits R/W/X ne s'appliquent pas. *)
Definition entry_ok (cfg0 a0 a1 a2 a3: Z) (md: PrivMode) (at_: AccessType) (i: nat) (w0 w1: Z) : bool :=
  (match region cfg0 a0 a1 a2 a3 i with
   | Some (lo, hi) => contains lo hi w0 w1
   | None => false
   end) &&
  (match md with
   | Machine => true
   | _ => perm (pmp_cfg cfg0 i) at_
   end).

Definition no_match_ok (md: PrivMode) : bool :=
  match md with Machine => true | _ => false end.

(** Vérification d'un accès de [sz] octets à l'adresse [addr]. *)
Definition pmp_ok (cfg0 a0 a1 a2 a3: Z) (md: PrivMode) (at_: AccessType) (addr sz: Z) : bool :=
  let w0 := addr / 4 in
  let w1 := (addr + sz - 1) / 4 in
  if entry_match cfg0 a0 a1 a2 a3 0 w0 w1 then entry_ok cfg0 a0 a1 a2 a3 md at_ 0 w0 w1
  else if entry_match cfg0 a0 a1 a2 a3 1 w0 w1 then entry_ok cfg0 a0 a1 a2 a3 md at_ 1 w0 w1
  else if entry_match cfg0 a0 a1 a2 a3 2 w0 w1 then entry_ok cfg0 a0 a1 a2 a3 md at_ 2 w0 w1
  else if entry_match cfg0 a0 a1 a2 a3 3 w0 w1 then entry_ok cfg0 a0 a1 a2 a3 md at_ 3 w0 w1
  else no_match_ok md.

(** ** Lemmes de base *)

(** Un accès aligné de 1, 2 ou 4 octets reste dans un seul mot. *)
Lemma aligned_one_word addr sz :
  0 <= addr -> (sz = 1 \/ sz = 2 \/ sz = 4) -> addr mod sz = 0 ->
  (addr + sz - 1) / 4 = addr / 4.
Proof.
  intros H0 Hs Hm.
  destruct Hs as [-> | [-> | ->]]; Z.to_euclidean_division_equations; lia.
Qed.

Lemma overlaps_contains lo hi w : overlaps lo hi w w = true -> contains lo hi w w = true.
Proof.
  cbv [overlaps contains]. intros H.
  apply andb_prop in H as [H H3]. apply andb_prop in H as [_ H2].
  rewrite H2, H3. reflexivity.
Qed.

Lemma entry_ok_machine cfg0 a0 a1 a2 a3 at_ i w :
  entry_match cfg0 a0 a1 a2 a3 i w w = true -> entry_ok cfg0 a0 a1 a2 a3 Machine at_ i w w = true.
Proof.
  cbv [entry_match entry_ok]. destruct (region cfg0 a0 a1 a2 a3 i) as [[lo hi] |]; [|discriminate].
  intros H. rewrite (overlaps_contains _ _ _ H). reflexivity.
Qed.

(** Le mode M (sans verrou) n'est jamais contraint sur un accès aligné de 1, 2 ou 4 octets : la
    spécification PMP coïncide alors avec le [translate] identité des théorèmes actuels. *)
Lemma pmp_ok_machine cfg0 a0 a1 a2 a3 at_ addr sz :
  0 <= addr -> (sz = 1 \/ sz = 2 \/ sz = 4) -> addr mod sz = 0 ->
  pmp_ok cfg0 a0 a1 a2 a3 Machine at_ addr sz = true.
Proof.
  intros H0 Hs Hm. cbv [pmp_ok]. rewrite (aligned_one_word addr sz H0 Hs Hm).
  destruct (entry_match cfg0 a0 a1 a2 a3 0 _ _) eqn:E0; [exact (entry_ok_machine _ _ _ _ _ _ _ _ E0)|].
  destruct (entry_match cfg0 a0 a1 a2 a3 1 _ _) eqn:E1; [exact (entry_ok_machine _ _ _ _ _ _ _ _ E1)|].
  destruct (entry_match cfg0 a0 a1 a2 a3 2 _ _) eqn:E2; [exact (entry_ok_machine _ _ _ _ _ _ _ _ E2)|].
  destruct (entry_match cfg0 a0 a1 a2 a3 3 _ _) eqn:E3; [exact (entry_ok_machine _ _ _ _ _ _ _ _ E3)|].
  reflexivity.
Qed.

(** Toutes les entrées éteintes ([pmpcfg0] = 0, valeur de remise à zéro) : le mode U ne peut rien
    lire ni écrire. *)
Lemma pmp_ok_user_off a0 a1 a2 a3 at_ addr sz :
  pmp_ok 0 a0 a1 a2 a3 User at_ addr sz = false.
Proof. reflexivity. Qed.

Lemma entry_ok_user_sound cfg0 a0 a1 a2 a3 at_ i w0 w1 :
  entry_ok cfg0 a0 a1 a2 a3 User at_ i w0 w1 = true ->
  exists lo hi, region cfg0 a0 a1 a2 a3 i = Some (lo, hi) /\ lo <= w0 /\ w1 < hi /\
                perm (pmp_cfg cfg0 i) at_ = true.
Proof.
  cbv [entry_ok]. destruct (region cfg0 a0 a1 a2 a3 i) as [[lo hi] |]; [|discriminate].
  intros H. apply andb_prop in H as [Hc Hp]. cbv [contains] in Hc.
  apply andb_prop in Hc as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2.
  exists lo, hi. auto.
Qed.

(** Isolation : un accès permis en mode U est entièrement contenu dans la région d'une entrée
    allumée dont le bit de droit (R pour un chargement, W pour un rangement) vaut 1. *)
Lemma pmp_ok_user_sound cfg0 a0 a1 a2 a3 at_ addr sz :
  pmp_ok cfg0 a0 a1 a2 a3 User at_ addr sz = true ->
  exists i lo hi, (i <= 3)%nat /\ region cfg0 a0 a1 a2 a3 i = Some (lo, hi) /\
                  lo <= addr / 4 /\ (addr + sz - 1) / 4 < hi /\ perm (pmp_cfg cfg0 i) at_ = true.
Proof.
  cbv [pmp_ok].
  destruct (entry_match cfg0 a0 a1 a2 a3 0 _ _);
    [intros H; destruct (entry_ok_user_sound _ _ _ _ _ _ _ _ _ H) as (lo & hi & ?); exists 0%nat, lo, hi; intuition lia|].
  destruct (entry_match cfg0 a0 a1 a2 a3 1 _ _);
    [intros H; destruct (entry_ok_user_sound _ _ _ _ _ _ _ _ _ H) as (lo & hi & ?); exists 1%nat, lo, hi; intuition lia|].
  destruct (entry_match cfg0 a0 a1 a2 a3 2 _ _);
    [intros H; destruct (entry_ok_user_sound _ _ _ _ _ _ _ _ _ H) as (lo & hi & ?); exists 2%nat, lo, hi; intuition lia|].
  destruct (entry_match cfg0 a0 a1 a2 a3 3 _ _);
    [intros H; destruct (entry_ok_user_sound _ _ _ _ _ _ _ _ _ H) as (lo & hi & ?); exists 3%nat, lo, hi; intuition lia|].
  cbv [no_match_ok]. discriminate.
Qed.
