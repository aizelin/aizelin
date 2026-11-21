import re
d = str(__import__("pathlib").Path(__file__).resolve().parent.parent / "proofs" / "sail") + "/"
c = open(d + "SailFullMem.v", encoding="utf-8").read()
NL = chr(10)
info = {"LB": (1, "Load"), "LH": (2, "Load"), "LW": (4, "Load"), "LBU": (1, "Load"), "LHU": (2, "Load"),
        "SB": (1, "Store"), "SH": (2, "Store"), "SW": (4, "Store")}
OLDH = "(forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b\"00\") : mword 2)) ->"
REL = ("pmp_csr_rel st (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) ->")
blocks = []
for variant in ("U", "U2"):
    for n in ["LB", "LH", "LW", "LBU", "LHU", "SB", "SH", "SW"]:
        a = c.index("  Theorem full_%s " % n)
        b = c.index("  Qed.", a) + len("  Qed.")
        t = c[a:b]
        N, kind = info[n]
        t = t.replace("Theorem full_%s " % n, "Theorem full_%s_%s " % (n, variant), 1)
        assert t.count("st cur_privilege = Machine ->") == 1
        t = t.replace("st cur_privilege = Machine ->", "st cur_privilege = User ->" + NL + "    s.(mpmode) = Spec.Machine.User ->")
        assert t.count(OLDH) == 1
        if variant == "U":
            t = t.replace(OLDH, "run (pmpCheck (Physaddr (zero_extend' 34 va)) %d (%s Data) User) st = Some (None, st) ->" % (N, kind))
        else:
            t = t.replace(OLDH, REL)
        assert t.count("Hk Hrel Hmr Hc Hmp") == 1
        t = t.replace("Hk Hrel Hmr Hc Hmp", "Hk Hrel Hmr Hc Hsm Hmp")
        old = "(equiv_%s st mem s " % n
        assert t.count(old) == 1, n
        t = t.replace(old, "(equiv_%s_%s st mem s " % (n, variant))
        assert t.count("Hrel Hmr Hc Hmp Hal") == 1, n
        t = t.replace("Hrel Hmr Hc Hmp Hal", "Hrel Hmr Hc Hsm Hmp Hal")
        blocks.append(t)
hdr = '''(** * Décodage puis exécution des accès mémoire en mode U (engendré par scripts/sail-gen-full-mem-u.py)

    [full_X_U] et [full_X_U2] pour les huit accès mémoire (LB, LH, LW, LBU, LHU, SB, SH, SW) : comme [SailFullMem.full_X], avec
    les hypothèses de [equiv_X_U] (privilège courant User, mode de la machine de la spécification User, [MPRV] = 0, pas de MMU,
    [pmpCheck] de Sail accepte l'accès) ou de [equiv_X_U2] ([pmp_csr_rel] à la place de l'hypothèse sur [pmpCheck]).
    Restrictions : celles du §4 quinquies du cadrage ; ni refus, ni [MPRV] = 1, ni accès mal aligné.

    Axiomes : ceux de [SailFullMem]. *)

From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Memory coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.BitSlice riscv.Spec.Decode riscv.Spec.Execute riscv.Spec.Machine.
Require Import riscv.Platform.Memory riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine riscv.Platform.MinimalMMIO.
Require Import processor.PrivPlatform processor.SpecExec.
Require processor.PmpSpec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailExec Aizelin.Sail.SailArith
  Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailDecode Aizelin.Sail.SailDecodeZLemmas Aizelin.Sail.SailDecodeBridge
  Aizelin.Sail.SailDecodeZMem Aizelin.Sail.SailRegs Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailMemAccess
  Aizelin.Sail.SailMemAccessW Aizelin.Sail.SailMemLoad1 Aizelin.Sail.SailMemLoad2
  Aizelin.Sail.SailEquivMem Aizelin.Sail.SailEquivLoad1 Aizelin.Sail.SailEquivLoad2 Aizelin.Sail.SailEquivStore1 Aizelin.Sail.SailEquivStore2
  Aizelin.Sail.SailDec_LW Aizelin.Sail.SailDec_LB Aizelin.Sail.SailDec_LH Aizelin.Sail.SailDec_LBU Aizelin.Sail.SailDec_LHU
  Aizelin.Sail.SailDec_SW Aizelin.Sail.SailDec_SB Aizelin.Sail.SailDec_SH Aizelin.Sail.SailFullMem
  Aizelin.Sail.SailEquivMemU Aizelin.Sail.SailEquivMemU2 Aizelin.Sail.SailEquivMemUn1 Aizelin.Sail.SailEquivMemUn2 Aizelin.Sail.SailPmpRel2.
Import Defs.
Local Open Scope Z_scope.

Section Full.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

'''
open(d + "SailFullMemU.v", "w", encoding="utf-8").write(hdr + (NL + NL).join(blocks) + NL + "End Full." + NL)
