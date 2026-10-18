(** * Spécification de la protection mémoire (PMP), A4.1 (docs/j3b-zicsr-traps.md §9).

    riscv-coq passe toute adresse de chargement ou de rangement par [translate] (méthode de la
    classe [RiscvMachine]) ; l'instance utilisée jusqu'ici ([DefaultRiscvState]) la laisse en
    identité.  Ce fichier écrit la vérification PMP et une implémentation de [translate] qui la
    consulte ([pmp_translate]), sans encore la brancher sur les théorèmes : elle le sera avec le
    matériel (A4.2), en même temps que [trap_ok] acceptera les fautes d'accès (causes 5 et 7).

    Choix (spécification privilégiée, §3.7, restreinte par les décisions E1 à E4 du §9.2) :
    - quatre entrées ([pmpcfg0] octet par octet, [pmpaddr0..3]) ; modes [OFF], [TOR], [NA4], [NAPOT]
      (le masque WARL du matériel laisse passer les quatre valeurs du champ A, on les traite toutes) ;
    - pas de verrou L (forcé à 0 par le masque) : le mode M n'est contraint que par la règle
      « une entrée qui ne couvre qu'une partie de l'accès le fait échouer » ;
    - l'entrée de plus petit numéro qui touche un octet de l'accès décide ; si aucune ne le touche,
      le mode M réussit et le mode U échoue ;
    - [pmpaddrN] porte les bits 33..2 de l'adresse physique : on raisonne en **indices de mot**
      (adresse / 4), toutes les régions sont des intervalles [lo, hi) de tels indices.

    L'accès instruction ([Instr]) a sa règle (bit X) mais run1 ne passe pas le fetch par
    [translate] : il n'est donc pas vérifié (décision E1). *)

From Coq Require Import ZArith List.
Require Import coqutil.Map.Interface.
Require Import coqutil.Z.Lia.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.Monads.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.CSRField.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import processor.PrivPlatform.
Require Import processor.CsrSpec.

Local Open Scope Z_scope.

(** ** Partie pure *)

(** Octet de configuration de l'entrée [i] et ses champs. *)
Definition pmp_cfg (cfg0: Z) (i: nat) : Z := Z.land (Z.shiftr cfg0 (8 * Z.of_nat i)) 255.
Definition cfg_r (c: Z) : bool := Z.testbit c 0.
Definition cfg_w (c: Z) : bool := Z.testbit c 1.
Definition cfg_x (c: Z) : bool := Z.testbit c 2.
Definition cfg_a (c: Z) : Z := Z.land (Z.shiftr c 3) 3.

Definition perm (c: Z) (at_: AccessType) : bool :=
  match at_ with
  | Load => cfg_r c
  | Store => cfg_w c
  | Instr => cfg_x c
  end.

(** Nombre de bits à 1 de poids faible (codage NAPOT), sur [n] bits. *)
Fixpoint trailing_ones (n: nat) (x: Z) : Z :=
  match n with
  | O => 0
  | S n' => if Z.testbit x 0 then 1 + trailing_ones n' (Z.shiftr x 1) else 0
  end.

Definition pmp_addr (a0 a1 a2 a3: Z) (i: nat) : Z :=
  match i with
  | O => a0
  | 1%nat => a1
  | 2%nat => a2
  | _ => a3
  end.

(** Région de l'entrée [i], en indices de mot : [None] si l'entrée est éteinte. *)
Definition region (cfg0 a0 a1 a2 a3: Z) (i: nat) : option (Z * Z) :=
  let a := cfg_a (pmp_cfg cfg0 i) in
  let p := pmp_addr a0 a1 a2 a3 i in
  if Z.eqb a 1 then                                    (* TOR : [pmpaddr(i-1), pmpaddr(i)) *)
    Some (match i with O => 0 | S j => pmp_addr a0 a1 a2 a3 j end, p)
  else if Z.eqb a 2 then Some (p, p + 1)               (* NA4 : un mot *)
  else if Z.eqb a 3 then                               (* NAPOT : 2^(t+1) mots *)
    let t := trailing_ones 32 p in
    let base := Z.land p (Z.lnot (2 ^ t - 1)) in
    Some (base, base + 2 ^ (t + 1))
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

Definition pmp_okR (r: PrivRegs) (md: PrivMode) (at_: AccessType) (addr sz: Z) : bool :=
  pmp_ok r.(r_pmpcfg0) r.(r_pmpaddr0) r.(r_pmpaddr1) r.(r_pmpaddr2) r.(r_pmpaddr3) md at_ addr sz.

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

(** ** [translate] avec vérification PMP, sur la plateforme privilégiée avec métriques *)

Section Translate.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Local Notation M := (free action result).

  (** Cause d'une faute d'accès : 1 (instruction), 5 (chargement), 7 (rangement). *)
  Definition pmp_cause (at_: AccessType) : Z :=
    match at_ with Instr => 1 | Load => 5 | Store => 7 end.

  (** [alignment] vaut la taille de l'accès (1, 2 ou 4 dans [ExecuteI]) ; [mtval] = l'adresse. *)
  Definition pmp_translate (at_: AccessType) (alignment addr: word) : M word :=
    Bind getPrivMode (fun md =>
    Bind (getCSRField PMPCfg0) (fun c =>
    Bind (getCSRField PMPAddr0) (fun a0 =>
    Bind (getCSRField PMPAddr1) (fun a1 =>
    Bind (getCSRField PMPAddr2) (fun a2 =>
    Bind (getCSRField PMPAddr3) (fun a3 =>
    if pmp_ok c a0 a1 a2 a3 md at_ (regToZ_unsigned addr) (regToZ_unsigned alignment)
    then Return addr
    else raiseExceptionWithInfo (ZToReg 0) (ZToReg (pmp_cause at_)) addr)))))).

  (** Implémentation de [RiscvMachine] avec cette vérification ; les autres méthodes sont celles de
      [DefaultRiscvState].  Ce n'est pas une instance déclarée : les théorèmes actuels gardent
      [DefaultRiscvState] tant que le matériel ne vérifie rien (A4.2). *)
  Definition PmpRiscvMachine : @riscv.Spec.Machine.RiscvMachine M word _ _ _ := {|
    riscv.Spec.Machine.translate := pmp_translate;
    riscv.Spec.Machine.flushTLB := Return tt;
    riscv.Spec.Machine.getCSR_InstRet := raiseException (ZToReg 0) (ZToReg 2);
    riscv.Spec.Machine.getCSR_Time := raiseException (ZToReg 0) (ZToReg 2);
    riscv.Spec.Machine.getCSR_Cycle := raiseException (ZToReg 0) (ZToReg 2);
  |}.

  (** En mode M, sur un accès aligné, [pmp_translate] se comporte comme le [translate] identité de
      [DefaultRiscvState] : la vérification PMP ne change rien au noyau. *)
  Lemma pmp_translate_machine at_ alignment addr (k: word -> M unit) b cs postF postA :
    (regToZ_unsigned alignment = 1 \/ regToZ_unsigned alignment = 2 \/ regToZ_unsigned alignment = 4) ->
    regToZ_unsigned addr mod regToZ_unsigned alignment = 0 ->
    0 <= regToZ_unsigned addr ->
    mcomp_sat_priv (Bind (pmp_translate at_ alignment addr) k) (mkMPrivMachine b cs Machine) postF postA <->
    mcomp_sat_priv (k addr) (mkMPrivMachine b cs Machine) postF postA.
  Proof.
    intros Hs Hm H0. rewrite sat_bind. cbv [pmp_translate].
    rewrite sat_bind, sat_getPrivMode. cbn [mpmode].
    rewrite sat_bind, sat_getCSRField. cbn [mpcsrs regs_get].
    rewrite sat_bind, sat_getCSRField. cbn [mpcsrs regs_get].
    rewrite sat_bind, sat_getCSRField. cbn [mpcsrs regs_get].
    rewrite sat_bind, sat_getCSRField. cbn [mpcsrs regs_get].
    rewrite sat_bind, sat_getCSRField. cbn [mpcsrs regs_get].
    rewrite (pmp_ok_machine _ _ _ _ _ at_ _ _ H0 Hs Hm).
    rewrite sat_ret. reflexivity.
  Qed.

  (** En mode U, un accès que [pmp_translate] laisse passer vérifie [pmp_okR] ; sinon c'est une
      faute d'accès (trap de cause 5 ou 7, [mtval] = l'adresse). *)
  Lemma pmp_translate_user_ok at_ alignment addr (k: word -> M unit) b cs postF postA :
    pmp_okR cs User at_ (regToZ_unsigned addr) (regToZ_unsigned alignment) = true ->
    mcomp_sat_priv (Bind (pmp_translate at_ alignment addr) k) (mkMPrivMachine b cs User) postF postA <->
    mcomp_sat_priv (k addr) (mkMPrivMachine b cs User) postF postA.
  Proof.
    intros Hok. rewrite sat_bind. cbv [pmp_translate].
    rewrite sat_bind, sat_getPrivMode. cbn [mpmode].
    rewrite sat_bind, sat_getCSRField. cbn [mpcsrs regs_get].
    rewrite sat_bind, sat_getCSRField. cbn [mpcsrs regs_get].
    rewrite sat_bind, sat_getCSRField. cbn [mpcsrs regs_get].
    rewrite sat_bind, sat_getCSRField. cbn [mpcsrs regs_get].
    rewrite sat_bind, sat_getCSRField. cbn [mpcsrs regs_get].
    cbv [pmp_okR] in Hok. rewrite Hok.
    rewrite sat_ret. reflexivity.
  Qed.

End Translate.
