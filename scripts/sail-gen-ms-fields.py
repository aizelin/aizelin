#!/usr/bin/env python3
"""Engendre SailMsFields.v : lemmes de projection des écrivains de [PrivRegs] (set_mie, set_mpie, set_mprv, set_tw, set_mpp).

Chaque lemme [<écrivain>_<champ>] dit ce que vaut un champ après l'écriture ; ils évitent de déplier les écrivains imbriqués de [wr_ms]
(le dépliement par [cbv] ou [cbn] fait exploser la mémoire : le terme croît avec l'imbrication des cinq écrivains et des vingt et un champs).
Usage : sail-gen-ms-fields.py   (le dépôt contient exactement la sortie).
"""
import sys

fields = ["mscratch", "mepc", "mtval", "mtvb", "mtvm", "mcc", "mci", "mie", "mpie", "mpp", "mtie", "msie", "meie", "msip",
          "pmpcfg0", "pmpaddr0", "pmpaddr1", "pmpaddr2", "pmpaddr3", "tw", "mprv"]
setters = ["mie", "mpie", "mprv", "tw"]

out = ["""(** * Projections des écrivains de [PrivRegs] (lemmes engendrés)

    Pour chaque écrivain [set_<X>] ([mie], [mpie], [mprv], [tw], [mpp]) et chaque champ [r_<f>] : la valeur du champ après l'écriture.
    La base de réécriture [msk] les rassemble : [autorewrite with msk] évalue une projection de [wr_ms] sans déplier les écrivains.
    Fichier engendré par [scripts/sail-gen-ms-fields.py].

    Axiomes : aucun. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
Require Import processor.PrivPlatform.
Local Open Scope Z_scope.

Create HintDb msk.
"""]
for s in setters:
    for f in fields:
        if f == s:
            out.append("Lemma set_%s_%s (r: PrivRegs) (v: Z) : r_%s (set_%s r v) = v. Proof. reflexivity. Qed.\n#[global] Hint Rewrite set_%s_%s : msk.\n" % (s, f, f, s, s, f))
        else:
            out.append("Lemma set_%s_%s (r: PrivRegs) (v: Z) : r_%s (set_%s r v) = r_%s r. Proof. reflexivity. Qed.\n#[global] Hint Rewrite set_%s_%s : msk.\n" % (s, f, f, s, f, s, f))
for f in fields:
    if f == "mpp":
        out.append("Lemma set_mpp_mpp (r: PrivRegs) (v: Z) : r_mpp (set_mpp r v) = if orb (Z.eqb v 0) (Z.eqb v 3) then v else r_mpp r.\n"
                   "Proof. unfold set_mpp. destruct (orb (Z.eqb v 0) (Z.eqb v 3)); reflexivity. Qed.\n#[global] Hint Rewrite set_mpp_mpp : msk.\n")
    else:
        out.append("Lemma set_mpp_%s (r: PrivRegs) (v: Z) : r_%s (set_mpp r v) = r_%s r.\n"
                   "Proof. unfold set_mpp. destruct (orb (Z.eqb v 0) (Z.eqb v 3)); reflexivity. Qed.\n#[global] Hint Rewrite set_mpp_%s : msk.\n" % (f, f, f, f))
sys.stdout.write("\n".join(out))
