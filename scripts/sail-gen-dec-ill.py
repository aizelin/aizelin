#!/usr/bin/env python3
"""Engendre proofs/sail/SailDecIll_<XX>.v : pour chaque valeur d'opcode (7 bits) qu'aucune des instructions traitées n'utilise, le décodeur
encdec_backwards du modèle Sail rend ILLEGAL w sur tout mot dont les sept bits bas valent cet opcode.

Les opcodes utilisés par les instructions traitées (OP, OP-IMM, LUI, AUIPC, BRANCH, JAL, JALR, LOAD, STORE, MISC-MEM, SYSTEM) ne sont pas engendrés
ici : leurs mots se décodent par les SailDec_*.v et par les cellules de SailDecCls (voir le cadrage, §5 quater).

Usage : sail-gen-dec-ill.py            liste des opcodes (hexadécimal sur deux chiffres)
        sail-gen-dec-ill.py XX         > proofs/sail/SailDecIll_XX.v
        sail-gen-dec-ill.py --lib      > proofs/sail/SailDecIllLib.v
"""
import sys

HANDLED = {0x33, 0x13, 0x37, 0x17, 0x63, 0x6F, 0x67, 0x03, 0x23, 0x0F, 0x73}
ILL = [op for op in range(128) if op not in HANDLED]

LIB = r'''(** * Décodage de Sail : outils pour les cellules d'opcode illégal (engendré par scripts/sail-gen-dec-ill.py)

    [skip_last] : dernier bloc de [encdec_backwards] (le repli [ILLEGAL w]) ; [slice_false_60] et [kill_uop] : les prédicats [*_matches] dont
    l'argument est un mot de sept bits (déclaré [mword 7], donc [eq_vec] d'indice 7 et non [6 - 0 + 1]) ; [pn] : saut d'un bloc de
    [encdec_backwards] qui ne rend [None] que sur un mot dont les sept bits bas sont connus.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailDecode.
Import Defs.
Local Open Scope Z_scope.

Lemma skip_last (M1: M (option instruction)) (d: instruction) st :
  run M1 st = Some (None, st) ->
  run (M1 >>= (fun r => returnM (match r with Some x => x | None => d end))) st = Some (d, st).
Proof. intros H. rewrite run_bind, H. cbv beta iota. apply run_ret. Qed.

Lemma slice_false_60 (w: mword 32) M V (K: mword 7) : known w M V ->
  bad_from 7 0 0 (uint K) M V = true -> @eq_vec 7 (subrange_vec_dec w 6 0) K = false.
Proof. intros Hk Hb. exact (slice_false w M V 6 0 K Hk ltac:(lia) ltac:(lia) Hb). Qed.

Ltac kill_uop Hk :=
  unfold encdec_uop_backwards_matches;
  rewrite (slice_false_60 _ _ _ ('b"0110111" : mword 7) Hk ltac:(vm_compute; reflexivity));
  rewrite (slice_false_60 _ _ _ ('b"0010111" : mword 7) Hk ltac:(vm_compute; reflexivity));
  cbv iota; simpb2; reflexivity.

Ltac pn Hk := first [prove_none Hk | kill_uop Hk].

(** Bloc dont le test reste indécidé (extension absente) mais qui rend [None] dans les deux cas. *)
Ltac skip_ext :=
  cbv zeta; apply if_skip; intros Hc;
  repeat (first [ rewrite !reg_bw | rewrite run_bind | rewrite run_ret | rewrite bind_retm | cbv beta iota ]);
  try apply run_ret.
'''

CELL = r'''(** * Décodage de Sail : opcode 0x%(h)s, aucune instruction traitée (engendré par scripts/sail-gen-dec-ill.py)

    Sur tout mot [w] dont les sept bits bas valent 0x%(h)s, [encdec_backwards] du modèle Sail rend [ILLEGAL w] et ne change pas l'état :
    les extensions qui utilisent cet opcode sont absentes de la configuration du cœur.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailDecode Aizelin.Sail.SailDecIllLib.
Import Defs.
Local Open Scope Z_scope.

Lemma dec_ill_%(h)s (w: mword 32) (st: sstate) : known w 0x7F 0x%(h)s ->
  run (encdec_backwards w) st = Some (ILLEGAL w, st).
Proof.
  intros Hk. pre. repeat (rewrite skip_block; [|first [pn Hk | skip_cl | skip_ext]]).
  rewrite skip_last; [reflexivity | first [pn Hk | skip_ext]].
Qed.
'''

if len(sys.argv) == 1:
    print(" ".join("%02X" % o for o in ILL))
elif sys.argv[1] == "--lib":
    sys.stdout.write(LIB)
else:
    h = sys.argv[1].upper()
    assert int(h, 16) in ILL, "opcode traité ou hors limites : " + h
    sys.stdout.write(CELL % dict(h=h))
