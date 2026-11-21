#!/usr/bin/env python3
"""Engendre proofs/sail/SailCsrUndef.v : pour tout numéro de CSR que la spécification ne connaît pas ([ExecuteCSR.csr_exists] faux), le contrôle d'accès
[check_CSR] du modèle Sail, en privilège Machine, rend faux (accès refusé) pour tout type d'accès.

Trois parties : (1) un lemme par numéro « spécial » (les numéros qui figurent dans [is_CSR_accessible] ou dans une de ses tranches), prouvé par calcul ;
(2) un lemme pour tous les autres numéros, par la liste [SS] : aucune comparaison de [is_CSR_accessible] ne les atteint ; (3) la réunion.

Usage : sail-gen-csr-undef.py > proofs/sail/SailCsrUndef.v   (lit le modèle Sail pour la liste des numéros spéciaux : variable MODEL obligatoire : chemin de rv32d.v)
"""
import os, re, sys

MODEL = os.environ.get('MODEL') or sys.exit('MODEL obligatoire (chemin de rv32d.v, ex. $WORK/model/rv32d.v)')
src = open(MODEL, encoding='utf-8').read()
a = src.index('Definition is_CSR_accessible (p0_')
b = src.index('\nDefinition ', a + 10)
t = src[a:b]
ks = sorted(set(int(x, 16) for x in re.findall(r'eq_vec \(p0_\) \(\(Ox"([0-9A-Fa-f]{3})"\)\)', t)))

def bs(x, s, e): return (x >> s) & ((1 << (e - s)) - 1)
def spec(c):
    hi7 = bs(c, 5, 12); lo5 = bs(c, 0, 5); hi9 = bs(c, 3, 12); lo3 = bs(c, 0, 3)
    return (c in (768, 769, 772, 773, 774, 778, 784, 794)
            or (hi7 == 25 and lo5 not in (0, 1, 2)) or (hi9 == 104 and lo3 not in (5, 6, 7))
            or bs(c, 2, 12) == 232 or bs(c, 4, 12) == 59
            or (hi7 in (88, 92) and lo5 != 1) or (hi9 == 482 and lo3 not in (0, 6, 7)))

hpm_hi7 = [0b0011001, 0b0111001, 0b1011000, 0b1011100, 0b1100000, 0b1100100]
hpm4 = [0x3A, 0x3B, 0x3C, 0x3D, 0x3E]
slice_nums = set(c for c in range(4096) if (c >> 5) in hpm_hi7 or (c >> 4) in hpm4)
special = sorted(c for c in range(4096) if not spec(c) and (c in ks or c in slice_nums))

HDR = r'''(** * CSR inconnu de la spécification : le contrôle d'accès de Sail refuse (engendré par scripts/sail-gen-csr-undef.py)

    [csr_undef_check] : pour tout numéro [c] avec [ExecuteCSR.csr_exists (uint c) = false], [check_CSR c Machine acc = returnM false] pour tout [acc] :
    le modèle Sail refuse l'accès, comme la spécification (qui lève l'exception 2).  Les numéros que [is_CSR_accessible] mentionne ou que ses tranches
    atteignent (%(nsp)d) sont traités un par un par calcul ; les %(nrest)d autres par [SS].

    Axiomes : aucun. *)

Set Default Timeout 900.
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import riscv.Spec.ExecuteCSR.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailDecode Aizelin.Sail.SailCsr Aizelin.Sail.SailIllegalSail.
Import Defs.
Local Open Scope Z_scope.

Definition SPECIAL : list Z := [%(sp)s].

Definition SS : list Z :=
  List.filter (fun z => negb (ExecuteCSR.csr_exists z) && negb (existsb (Z.eqb z) SPECIAL)) (List.map Z.of_nat (List.seq 0 4096)).

Definition mwc (z: Z) : mword 12 := @mword_of_int 12 z.

Definition KS : list Z := [%(ks)s].
Definition SLK : list Z := [%(slk)s].
Definition SLK4 : list Z := [58; 59; 60; 61; 62].

Lemma ssk : forallb (fun k => negb (existsb (Z.eqb k) SS)) KS = true.
Proof. vm_compute. reflexivity. Qed.

Lemma sslk : forallb (fun k => forallb (fun z => negb (Z.eqb (z / 32) k)) SS) SLK = true.
Proof. vm_compute. reflexivity. Qed.

Opaque SS.

Lemma kfalse (z: Z) : existsb (Z.eqb z) KS = true -> existsb (Z.eqb z) SS = false.
Proof.
  intros Hb. assert (H: In z KS) by (apply existsb_exists in Hb; destruct Hb as (x & Hx & Hq); apply Z.eqb_eq in Hq; subst x; exact Hx).
  pose proof (proj1 (forallb_forall _ _) ssk _ H) as E. apply Bool.negb_true_iff in E. exact E.
Qed.

Lemma slkfalse (z: Z) : existsb (Z.eqb z) SLK = true -> forallb (fun y => negb (Z.eqb (y / 32) z)) SS = true.
Proof. intros Hb. assert (H: In z SLK) by (apply existsb_exists in Hb; destruct Hb as (x & Hx & Hq); apply Z.eqb_eq in Hq; subst x; exact Hx).
  exact (proj1 (forallb_forall _ _) sslk _ H). Qed.

'''
body = []
for z in special:
    body.append('Lemma undef_%03X (acc: CSRAccessType) : check_CSR (mwc %d) Machine acc = returnM false.\nProof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.' % (z, z))
cases = "".join("  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_%03X acc) | ].\n" % z for z in special)
REST = r'''
Lemma special_case (z: Z) (acc: CSRAccessType) : In z SPECIAL -> check_CSR (mwc z) Machine acc = returnM false.
Proof.
  unfold SPECIAL. intros Hz. cbn in Hz.
%(cases)s  contradiction.
Qed.

Definition in_set12 (S: list Z) (c: mword 12) : Prop := In (uint c) S.

Lemma set12_false_w S (c K: mword 12) : in_set12 S c -> existsb (Z.eqb (uint K)) S = false -> eq_vec c K = false.
Proof.
  intros Hs Hb. destruct (eq_vec c K) eqn:E; [|reflexivity].
  exfalso. apply eq_vec_true_iff in E. subst K. unfold in_set12 in Hs.
  assert (existsb (Z.eqb (uint c)) S = true) by (apply existsb_exists; exists (uint c); split; [exact Hs | apply Z.eqb_refl]).
  congruence.
Qed.

Lemma set12_false_slg S (c: mword 12) (hi lo: Z) (K: mword (hi - lo + 1)) : 0 <= lo -> lo <= hi -> hi < 12 -> in_set12 S c ->
  forallb (fun z => negb (Z.eqb ((z / 2 ^ lo) mod 2 ^ (hi - lo + 1)) (uint K))) S = true ->
  eq_vec (subrange_vec_dec c hi lo) K = false.
Proof.
  intros Hlo Hlh Hh Hs Hb. destruct (eq_vec (subrange_vec_dec c hi lo) K) eqn:E; [|reflexivity].
  exfalso. apply eq_vec_true_iff in E. unfold in_set12 in Hs.
  pose proof (proj1 (forallb_forall _ _) Hb _ Hs) as H. apply Bool.negb_true_iff in H.
  assert (Hu: uint (subrange_vec_dec c hi lo : mword (hi - lo + 1)) = uint K) by (rewrite E; reflexivity).
  rewrite (uint_subrange c hi lo ltac:(lia) ltac:(lia)) in Hu.
  rewrite Z.shiftr_div_pow2 in Hu by lia. rewrite Hu in H. rewrite Z.eqb_refl in H. discriminate.
Qed.

Transparent SS.

Definition slgok (hi lo: Z) (L: list Z) : bool :=
  forallb (fun k => forallb (fun z => negb (Z.eqb ((z / 2 ^ lo) mod 2 ^ (hi - lo + 1)) k)) SS) L.

Lemma sl5ok : slgok 11 5 SLK = true. Proof. vm_compute. reflexivity. Qed.
Lemma sl4ok : slgok 11 4 SLK4 = true. Proof. vm_compute. reflexivity. Qed.

Opaque SS.

Lemma slg5 (z: Z) : existsb (Z.eqb z) SLK = true -> forallb (fun y => negb (Z.eqb ((y / 2 ^ 5) mod 2 ^ (11 - 5 + 1)) z)) SS = true.
Proof.
  intros Hb. assert (H: In z SLK) by (apply existsb_exists in Hb; destruct Hb as (x & Hx & Hq); apply Z.eqb_eq in Hq; subst x; exact Hx).
  exact (proj1 (forallb_forall _ _) sl5ok _ H).
Qed.

Lemma slg4 (z: Z) : existsb (Z.eqb z) SLK4 = true -> forallb (fun y => negb (Z.eqb ((y / 2 ^ 4) mod 2 ^ (11 - 4 + 1)) z)) SS = true.
Proof.
  intros Hb. assert (H: In z SLK4) by (apply existsb_exists in Hb; destruct Hb as (x & Hx & Hq); apply Z.eqb_eq in Hq; subst x; exact Hx).
  exact (proj1 (forallb_forall _ _) sl4ok _ H).
Qed.

Ltac killC Hs :=
  repeat multimatch goal with
  | |- context [eq_vec (subrange_vec_dec ?c 11 5) ?K] => rewrite (set12_false_slg SS c 11 5 K ltac:(lia) ltac:(lia) ltac:(lia) Hs (slg5 (uint K) ltac:(vm_compute; reflexivity)))
  | |- context [eq_vec (subrange_vec_dec ?c 11 4) ?K] => rewrite (set12_false_slg SS c 11 4 K ltac:(lia) ltac:(lia) ltac:(lia) Hs (slg4 (uint K) ltac:(vm_compute; reflexivity)))
  | |- context [eq_vec ?c ?K] => rewrite (set12_false_w SS c K Hs (kfalse (uint K) ltac:(vm_compute; reflexivity)))
  end.

Lemma access_false_ss (c: mword 12) (acc: CSRAccessType) : in_set12 SS c -> is_CSR_accessible c Machine acc = returnM false.
Proof.
  intros Hs. unfold is_CSR_accessible. killC Hs. cbv beta iota delta [andb orb negb]. reflexivity.
Qed.

Lemma check_undef_ss (c: mword 12) (acc: CSRAccessType) : in_set12 SS c -> check_CSR c Machine acc = returnM false.
Proof.
  intros Hs. unfold check_CSR. rewrite (access_false_ss c acc Hs). unfold check_CSR_priv.
  rewrite priv_bits_M, ret_bind, csrPriv_ge. cbv beta iota.
  unfold and_boolM. cbv beta iota. destruct (check_CSR_access c acc); reflexivity.
Qed.

Lemma mwc_uint (c: mword 12) : mwc (uint c) = c.
Proof.
  apply mw_ext_gen. unfold mwc. rewrite uint_of_int by lia. change (2 ^ 12) with 4096.
  pose proof (uint_range c ltac:(lia)) as R. change (2 ^ 12) with 4096 in R. apply Z.mod_small. lia.
Qed.

Transparent SS.

Theorem csr_undef_check (c: mword 12) (acc: CSRAccessType) : ExecuteCSR.csr_exists (uint c) = false -> check_CSR c Machine acc = returnM false.
Proof.
  intros He. rewrite <- (mwc_uint c).
  pose proof (uint_range c ltac:(lia)) as R. change (2 ^ 12) with 4096 in R.
  destruct (existsb (Z.eqb (uint c)) SPECIAL) eqn:Esp.
  - apply existsb_exists in Esp. destruct Esp as (x & Hx & Hq). apply Z.eqb_eq in Hq. subst x.
    exact (special_case (uint c) acc Hx).
  - assert (Hin: in_set12 SS (mwc (uint c))).
    { unfold in_set12. rewrite mwc_uint. unfold SS. apply filter_In. split.
      - apply in_map_iff. exists (Z.to_nat (uint c)). split; [rewrite Z2Nat.id by lia; reflexivity | apply in_seq; lia].
      - rewrite He, Esp. reflexivity. }
    exact (check_undef_ss _ acc Hin).
Qed.
'''
out = HDR % dict(nsp=len(special), nrest=4096 - 129 - len(special), sp='; '.join(str(z) for z in special), ks='; '.join(str(k) for k in ks), slk='; '.join(str(h) for h in hpm_hi7)) + '\n\n'.join(body) + '\n' + REST % dict(cases=cases)
sys.stdout.write(out)
