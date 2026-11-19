#!/usr/bin/env python3
"""Engendre proofs/sail/SailMemMachL4.v et SailMemMachW4.v : chargement LW et rangement SW alignés en privilège Machine, sous une PMP qui accepte l'accès.

Même transformation que scripts/sail-gen-user-ld.py / sail-gen-user-st.py avec --mach, pour l'accès de quatre octets : les lemmes de SailMemChecked,
SailMemAccess, SailMemCheckedW et SailMemAccessW, où l'hypothèse « seize pmpcfg à A = OFF » est remplacée par
[run (pmpCheck (Physaddr a) 4 (Load Data | Store Data) Machine) st = Some (None, st)] ; les noms reçoivent le suffixe _P.

Usage : sail-gen-mach-4.py L   > proofs/sail/SailMemMachL4.v
        sail-gen-mach-4.py W   > proofs/sail/SailMemMachW4.v
"""
import re, sys

import os
d = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "proofs", "sail") + "/"
def rd(f): return open(d + f, encoding="utf-8").read()

def block(s, name):
    a = s.index("Lemma " + name + " ")
    b = s.index("Qed.", a) + 4
    return s[a:b]

OLDH = "(forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b\"00\") : mword 2)) ->"
which = sys.argv[1]
if which == "L":
    ck, ac = rd("SailMemChecked.v"), rd("SailMemAccess.v")
    items = [
        (ck, "run_cpwpp_load", None),
        (ck, "runm_checked_mem_read4", "Physaddr (bits_of_physaddr paddr)"),
        (ac, "runm_mem_read4", "Physaddr (bits_of_physaddr paddr)"),
        (ac, "runm_translate_and_read4", "Physaddr (zero_extend' 34 (bits_of_virtaddr gva))"),
        (ac, "runm_vmem_read_addr4", "Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr))"),
        (ac, "run_gtda", None),
        (ac, "runm_vmem_read_explicit4", "Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))"),
        (ac, "runm_vmem_read4", "Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))"),
        (ac, "runm_execute_LW", "Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) off))"),
    ]
    access, what, ids = "Load Data", "chargement LW", "LW"
    imports = ("Require Import Riscv.rv32d_types Riscv.rv32d Riscv.riscv_extras.\n"
      "Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailDecode Aizelin.Sail.SailJump Aizelin.Sail.SailRegTac Aizelin.Sail.SailExec Aizelin.Sail.SailArith\n"
      "  Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPma Aizelin.Sail.SailMemRead Aizelin.Sail.SailRunMem Aizelin.Sail.SailBytes Aizelin.Sail.SailMemRam\n"
      "  Aizelin.Sail.SailMemChecked Aizelin.Sail.SailMemTrans Aizelin.Sail.SailMemAccess Aizelin.Sail.SailMemUser Aizelin.Sail.SailMemUserA.\n")
    src_doc = "SailMemAccess.runm_execute_LW"
    out_name = "SailMemMachL4.v"
else:
    ck, ac = rd("SailMemCheckedW.v"), rd("SailMemAccessW.v")
    items = [
        (ck, "run_cpwpp_store", None),
        (ck, "runm_checked_mem_write4", "Physaddr (bits_of_physaddr paddr)"),
        (ck, "runm_mem_write_ea4", "Physaddr (bits_of_physaddr paddr)"),
        (ck, "runm_mem_write_value4", "Physaddr (bits_of_physaddr paddr)"),
        (ac, "run_gtda_S", None),
        (ac, "runm_vmem_write_addr4", "Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr))"),
        (ac, "runm_vmem_write_explicit4", "Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))"),
        (ac, "runm_vmem_write4", "Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))"),
        (ac, "runm_execute_SW", "Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) off))"),
    ]
    access, what, ids = "Store Data", "rangement SW", "SW"
    imports = ("Require Import riscv.Utility.BitSlice.\n"
      "Require Import Riscv.rv32d_types Riscv.rv32d Riscv.riscv_extras.\n"
      "Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailDecode Aizelin.Sail.SailJump Aizelin.Sail.SailRegTac Aizelin.Sail.SailExec\n"
      "  Aizelin.Sail.SailArith Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPma Aizelin.Sail.SailMemRead Aizelin.Sail.SailRunMem Aizelin.Sail.SailBytes\n"
      "  Aizelin.Sail.SailMemRam Aizelin.Sail.SailMemChecked Aizelin.Sail.SailMemTrans Aizelin.Sail.SailMemTransS Aizelin.Sail.SailMemPmaS\n"
      "  Aizelin.Sail.SailMemWrite Aizelin.Sail.SailMemCheckedW Aizelin.Sail.SailMemAccess Aizelin.Sail.SailMemAccessW\n"
      "  Aizelin.Sail.SailMemUser Aizelin.Sail.SailMemUserA Aizelin.Sail.SailMemUserL2.\n")
    src_doc = "SailMemAccessW.runm_execute_SW"
    out_name = "SailMemMachW4.v"

ren = {n: n + "_P" for _, n, _ in items}
out = []
for src, n, ad in items:
    b = block(src, n)
    if ad is not None:
        assert b.count(OLDH) == 1, n
        b = b.replace(OLDH, "run (pmpCheck (%s) 4 (%s) Machine) st = Some (None, st) ->" % (ad, access))
        b = b.replace("(run_pmpCheck_off _ _ _ st Hp)", "Hp")
    for k in sorted(ren, key=len, reverse=True):
        b = re.sub(r"\b" + re.escape(k) + r"\b", ren[k], b)
    if n == "runm_vmem_write_addr4":
        PA = "(Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr)))"
        e = "(runm_mem_write_ea4_P _ st"
        v = "(runm_mem_write_value4_P _ (autocast"
        assert b.count(e) == 1 and b.count(v) == 1, n
        b = b.replace(e, "(runm_mem_write_ea4_P %s st" % PA).replace(v, "(runm_mem_write_value4_P %s (autocast" % PA)
    out.append(b)

hdr = '''(** * Mode M : %s sous une PMP qui accepte l'accès (engendré par scripts/sail-gen-mach-4.py)

    Comme [%s] (privilège courant Machine, [mstatus.MPRV] = 0, pas de MMU), avec, à la place des seize [pmpcfg] à A = OFF, l'hypothèse
    [run (pmpCheck (Physaddr a) 4 (%s) Machine) st = Some (None, st)] (accès permis par la PMP), que [SailPmpAllowM.pmpCheck_machine_aligned]
    établit pour un accès aligné.  Hypothèses inchangées : adresse alignée sur quatre octets, région PMA %s, [htif_tohost_base = None].

    Axiomes : ceux de [SailMemAccess] (extensionnalité fonctionnelle, fonctions du modèle [rv32d.*] mentionnées). *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
''' % (what, src_doc, access, "lisible" if which == "L" else "inscriptible")
sys.stdout.write(hdr + imports + "Import Defs.\nLocal Open Scope Z_scope.\n\n" + "\n\n".join(out) + "\n")
