#!/usr/bin/env python3
"""Engendre proofs/sail/SailStepWitNM.v (MODE = M) ou SailStepWitNU.v (MODE = U) : les témoins des pas LB, LH, LBU, LHU, SB, SH.

M : à l'état du reset ([st_m], pc = 0), d'après SailStepWitD (LW) et SailStepWitE (SW) : le mot de l'instruction est lu à l'adresse 0 et l'accès porte sur la même adresse (lecture ou écriture de ses propres octets).
U : à l'état de SailStepWitU ([st_pu], pc = 0x2000, x1 = 0x4000), d'après SailStepWitU3 (LW et SW) : le mot est à 0x2000 (fenêtre de code), l'accès à 0x4000 (fenêtre de données, quatre octets nuls).
Usage : sail-gen-wit-narrow.py M|U > proofs/sail/SailStepWitN<M|U>.v
"""
import os
import re
import sys

_PS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "proofs", "sail")

mode = sys.argv[1]
assert mode in ("M", "U")

# nom : (largeur n, mot M, mot U, type)
INSTR = {
    "LB": (1, 0x00000083, 0x00008103, "L"),
    "LH": (2, 0x00001083, 0x00009103, "L"),
    "LBU": (1, 0x00004083, 0x0000C103, "L"),
    "LHU": (2, 0x00005083, 0x0000D103, "L"),
    "SB": (1, 0x00000023, 0x00008023, "S"),
    "SH": (2, 0x00001023, 0x00009023, "S"),
}

def rd(path):
    return open(path, encoding="utf-8").read()

def bytes_of(w):
    return [w & 255, (w >> 8) & 255]

def load_le(bs, n):
    return sum(bs[i] << (8 * i) for i in range(n))

def renames(t, old, new, names):
    for nm in names:
        t = re.sub(r"\b%s\b" % re.escape(nm + old), nm + new, t)
    return t

if mode == "M":
    srcL = rd(_PS + "/SailStepWitD.v")
    srcS = rd(_PS + "/SailStepWitE.v")
    head = srcS[srcS.index("From Stdlib Require"):srcS.index("(** Mémoire de Sail")]
    secL = srcL[srcL.index("(** Mémoire de Sail"):srcL.index("End WitL.") + len("End WitL.\n")]
    secS = srcS[srcS.index("(** Mémoire de Sail"):srcS.index("End WitS.") + len("End WitS.\n")]
    # WitE répète la ligne de memS : une seule définition
    secS = secS.replace("Definition memS : pmem := fun a => if Z.eqb a 0 then 35 else if Z.eqb a 1 then 32 else 0.\nDefinition memS", "Definition memS")
    OLD = {"L": "L", "S": "S"}
else:
    src = rd(_PS + "/SailStepWitU3.v")
    head = src[src.index("From Stdlib Require"):src.index("Definition memL")]
    nb0 = src.index("Lemma nth_big")
    nb1 = src.index("Qed.", nb0) + 5
    nth_big = src[nb0:nb1]
    secL = src[src.index("Definition memL"):src.index("End WitL.") + len("End WitL.\n")]
    secL = secL.replace(nth_big, "")
    secS = src[src.index("Definition memW"):src.index("End WitW.") + len("End WitW.\n")]
    OLD = {"L": "L", "S": "W"}

head = head.replace("Aizelin.Sail.SailStepA", "Aizelin.Sail.SailStepA", 1)
out_parts = []
for X, (n, wM, wU, kind) in INSTR.items():
    w = wM if mode == "M" else wU
    bs = bytes_of(w)
    base = "00000000"[: 8 - len("%X" % w)] + "%X" % w
    xl = X.lower()
    if kind == "L":
        t = secL
        suf_old = OLD["L"]
    else:
        t = secS
        suf_old = OLD["S"]
    suf = X
    # identifiants à suffixe
    ids = ["mem", "bytes", "code", "m_", "s_", "mrel_", "load_", "load_code_", "load_data_", "store_ex_", "m_pc", "sgetr_", "rel_", "va_eq_", "addr_eq_", "get_", "getF_"]
    t = re.sub(r"\b(mem|bytes|code|mrel_|load_|load_code_|load_data_|store_ex_|va_eq_|addr_eq_|get_|getF_|m_|s_|m_pc|rel_)%s\b" % suf_old, lambda m: m.group(1) + suf, t)
    t = t.replace("sgetr_%s1" % suf_old, "sgetr_%s1" % suf)
    t = t.replace("Wit%s" % suf_old, "Wit%s" % suf)
    # mot, valeurs
    old_hex = "00002083" if (mode == "M" and kind == "L") else "00002023" if mode == "M" else ("0000A103" if kind == "L" else "0000A023")
    assert old_hex in t, (mode, kind, old_hex)
    t = t.replace(old_hex, base)
    if mode == "M":
        old_z = "8323" if kind == "L" else "8227"
        zl = load_le(bs, n)
        memdef = "Definition mem%s : pmem := fun a => %s.\n" % (suf, " else ".join(["if Z.eqb a %d then %d" % (i, bs[i]) for i in range(2) if bs[i]] + ["0"]))
        t = re.sub(r"Definition mem%s : pmem := fun a => [^\n]*\n" % suf, memdef, t)
        t = re.sub(r"Definition bytes%s : list Init.Byte.byte := [^\n]*\n" % suf,
                   "Definition bytes%s : list Init.Byte.byte := %s :: Byte.x00 :: Byte.x00 :: nil.\n" % (suf, " :: ".join("Byte.x%02x" % b for b in bs[:2])), t)
        z = w
        if kind == "L":
            t = t.replace("Some 8323", "Some %d" % z)
            t = t.replace("8323 8323", "%d %d" % (z, zl))
        else:
            t = t.replace("Some 8227", "Some %d" % z)
            t = t.replace("ram_region 8227 m2", "ram_region %d m2" % z)
    else:
        z = w
        memdef = "Definition mem%s : pmem := fun a => %s.\n" % (suf, " else ".join(["if Z.eqb a 8192 then %d" % bs[0], "if Z.eqb a 8193 then %d" % bs[1], "0"]))
        t = re.sub(r"Definition mem%s : pmem := fun a => [^\n]*\n" % suf, memdef, t)
        t = re.sub(r"Definition code%s : list Init.Byte.byte := [^\n]*\n" % suf,
                   "Definition code%s : list Init.Byte.byte := %s :: Byte.x00 :: Byte.x00 :: nil.\n" % (suf, " :: ".join("Byte.x%02x" % b for b in bs)), t)
        t = t.replace("Some %d." % (0xA103 if kind == "L" else 0xA023), "Some %d." % z)
        t = t.replace("ram_region %d 0" % (0xA103), "ram_region %d 0" % z)
        t = t.replace("ram_region %d m2" % (0xA023), "ram_region %d m2" % z)
    # noms des théorèmes et hypothèses
    if kind == "L":
        t = t.replace("step_wit_lw_%s" % mode, "step_wit_%s_%s" % (xl, mode))
        t = t.replace("sail_step_lw_%s" % mode, "sail_step_%s_%s" % (xl, mode))
        t = t.replace("lw_hyp", "%s_hyp" % xl)
    else:
        t = t.replace("step_wit_sw_%s" % mode, "step_wit_%s_%s" % (xl, mode))
        t = t.replace("sail_step_sw_%s" % mode, "sail_step_%s_%s" % (xl, mode))
        t = t.replace("sw_hyp", "%s_hyp" % xl)
        t = t.replace("regToInt32", "regToInt%d" % (8 * n))
    # largeur de l'accès sur la donnée
    if kind == "L":
        if mode == "M":
            # lecture de n octets à l'adresse 0, par get + map_ext
            t = t.replace("exact load_%s." % suf, "exact load_%s." % suf)  # code (4 octets)
            t = t.replace("rewrite Ea. exact load_%s." % suf, "rewrite Ea. exact load_data_%s." % suf)
            add = """
  Lemma get_%(s)s (k: W) : map.get m_%(s)s k = nth_error bytes%(s)s (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 0 : W)))).
  Proof. unfold m_%(s)s. rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)). reflexivity. Qed.

  Lemma load_data_%(s)s : @coqutil.Map.Memory.load_Z 32 _ m_%(s)s (ZToReg 0 : W) %(n)d = Some %(zl)d.
  Proof.
    unfold coqutil.Map.Memory.load_Z, coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_%(s)s) (fun k: W => nth_error bytes%(s)s (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 0 : W))))) get_%(s)s).
    vm_compute. reflexivity.
  Qed.
""" % {"s": suf, "n": n, "zl": zl}
            mk = "  Lemma m_pc%s" % suf
            assert mk in t, mk
            t = t.replace(mk, add + "\n" + mk, 1)
        else:
            t = t.replace("(ZToReg 16384 : W) 4 = Some 0", "(ZToReg 16384 : W) %d = Some 0" % n)
    else:
        if mode == "M":
            # store_ex_S : charge de n octets
            i0 = t.index("  Lemma store_ex_%s" % suf)
            i1 = t.index("  Qed.", i0) + len("  Qed.\n")
            new = """  Lemma get_%(s)s (k: W) : map.get m_%(s)s k = nth_error bytes%(s)s (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 0 : W)))).
  Proof. unfold m_%(s)s. rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)). reflexivity. Qed.

  Lemma store_ex_%(s)s (v: ZmodDef.bits (8 * Z.of_nat %(n)d)) : exists m2, Memory.store_bytes %(n)d m_%(s)s (ZToReg 0 : W) v = Some m2.
  Proof.
    unfold Memory.store_bytes. unfold coqutil.Map.Memory.store_Z, coqutil.Map.Memory.store_bytes.
    rewrite LittleEndianList.length_le_split.
    unfold coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_%(s)s) (fun k: W => nth_error bytes%(s)s (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 0 : W))))) get_%(s)s).
    assert (Hl: List.option_all (List.map (fun k: W => nth_error bytes%(s)s (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 0 : W))))) (coqutil.Map.Memory.footprint (ZToReg 0 : W) %(n)d)) = Some (List.firstn %(n)d bytes%(s)s)) by (vm_compute; reflexivity).
    rewrite Hl. eexists. reflexivity.
  Qed.
""" % {"s": suf, "n": n}
            t = t[:i0] + new + t[i1:]
        else:
            t = t.replace("Memory.store_bytes 4 m_%s" % suf, "Memory.store_bytes %d m_%s" % (n, suf))
            t = t.replace("ZmodDef.bits (8 * Z.of_nat 4)", "ZmodDef.bits (8 * Z.of_nat %d)" % n)
            t = t.replace("(coqutil.Map.Memory.footprint (ZToReg 16384 : W) 4)) = Some (List.repeat Byte.x00 4))", "(coqutil.Map.Memory.footprint (ZToReg 16384 : W) %d)) = Some (List.repeat Byte.x00 %d))" % (n, n))
    out_parts.append(t)

hdr = """(** * Témoins des pas LB, LH, LBU, LHU, SB, SH en mode %s (engendré par scripts/sail-gen-wit-narrow.py %s)

    %s

    Même méthode que [%s] ; toutes les hypothèses des théorèmes sont vraies ensemble ; le mot de l'instruction est celui du nom du témoin.

    Axiomes : ceux des pas correspondants et de [SailDecExecWitM] ou [SailStepWitU]. *)

""" % (
    "Machine" if mode == "M" else "Utilisateur",
    mode,
    "À l'état du reset (pc = 0) : le mot est lu à l'adresse 0 et l'accès (lecture ou écriture de n octets) porte sur la même adresse." if mode == "M"
    else "À l'état de [SailStepWitU] ([st_pu], pc = 0x2000, x1 = 0x4000) : le mot est à 0x2000 (fenêtre de code), l'accès à 0x4000 (fenêtre de données, octets nuls).",
    "SailStepWitD et SailStepWitE" if mode == "M" else "SailStepWitU3",
)
imports = "\nRequire Import " + " ".join("Aizelin.Sail.SailStep%s%s" % (("" if mode == "M" else "U"), X) for X in INSTR) + \
    ((" " + " ".join("Aizelin.Sail.SailStep%s" % X for X in INSTR) + " Aizelin.Sail.SailStepWitU3") if mode == "U" else "") + ".\nImport Defs.\nLocal Open Scope Z_scope.\n\n"
body = head.rstrip("\n")
# retirer « Import Defs. Local Open Scope Z_scope. » éventuels déjà dans head (ils sont réémis après les Require)
body = re.sub(r"\nImport Defs\.\nLocal Open Scope Z_scope\.", "", body)
body = re.sub(r"\nImport Defs\.", "", body)
body = re.sub(r"\nLocal Open Scope Z_scope\.", "", body)
if mode == "U":
    body = body + "\n"
out = hdr + body + imports
if mode == "U":
    out += nth_big + "\n"
out += "\n".join(out_parts)
# l'en-tête hérité de LW/SW donnait toujours les octets de LW/SW : on recalcule les octets du mot cité
def _bytes_le(m):
    w = int(m.group(1), 16)
    return "les octets de %s (petit-boutiste : %s)" % (m.group(1), ", ".join("0x%02X" % ((w >> (8 * i)) & 255) for i in range(4)))
out = re.sub(r"les octets de (0x[0-9A-Fa-f]{8}) \(petit-boutiste : [^)]*\)", _bytes_le, out)
sys.stdout.write(out)
