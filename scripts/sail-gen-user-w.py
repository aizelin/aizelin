import re
d = str(__import__("pathlib").Path(__file__).resolve().parent.parent / "proofs" / "sail") + "/"
cw = open(d + "SailMemCheckedW.v", encoding="utf-8").read()
aw = open(d + "SailMemAccessW.v", encoding="utf-8").read()

def block(s, name, kind="Lemma"):
    a = s.index(kind + " " + name + " ")
    b = s.index("Qed.", a) + 4
    return s[a:b]

OLDH = "(forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b\"00\") : mword 2)) ->"
items = [  # (source, nom, adresse pour la PMP ou None)
    (cw, "run_cpwpp_store", None),
    (cw, "runm_checked_mem_write4", "Physaddr (bits_of_physaddr paddr)"),
    (cw, "runm_mem_write_ea4", "Physaddr (bits_of_physaddr paddr)"),
    (cw, "runm_mem_write_value4", "Physaddr (bits_of_physaddr paddr)"),
    (aw, "run_default_access_info_MS", None),
    (aw, "run_gtda_S", None),
    (aw, "runm_vmem_write_addr4", "Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr))"),
    (aw, "runm_vmem_write_explicit4", "Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))"),
    (aw, "runm_vmem_write4", "Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))"),
    (aw, "runm_execute_SW", "Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) off))"),
]
ren = {
    "run_cpwpp_store": "run_cpwpp_store_U", "runm_checked_mem_write4": "runm_checked_mem_write4_U",
    "runm_mem_write_ea4": "runm_mem_write_ea4_U", "runm_mem_write_value4": "runm_mem_write_value4_U",
    "run_default_access_info_MS": "run_default_access_info_US", "run_gtda_S": "run_gtda_SU",
    "runm_vmem_write_addr4": "runm_vmem_write_addr4_U", "runm_vmem_write_explicit4": "runm_vmem_write_explicit4_U",
    "runm_vmem_write4": "runm_vmem_write4_U", "runm_execute_SW": "runm_execute_SW_U",
    "run_translateAddr_MS": "run_translateAddr_US", "run_is_vmem_active_M": "run_is_vmem_active_U",
    "run_transform_M": "run_transform_U", "infoM": "infoU",
}
out = []
for src, n, ad in items:
    b = block(src, n)
    if ad is not None:
        assert b.count(OLDH) == 1, n
        b = b.replace(OLDH, "run (pmpCheck (%s) 4 (Store Data) User) st = Some (None, st) ->" % ad)
        b = b.replace("(run_pmpCheck_off _ _ _ st Hp)", "Hp")
    b = b.replace("Machine", "User")
    if n == "run_default_access_info_MS":
        assert b.count("rsteps. reflexivity.") == 1
        b = b.replace("rsteps. reflexivity.", "rsteps. change (xlen =? 64) with false. repeat rewrite Bool.andb_false_r. cbv iota. reflexivity.")
    for k in sorted(ren, key=len, reverse=True):
        b = re.sub(r"\b" + re.escape(k) + r"\b", ren[k], b)
    if n == "runm_vmem_write_addr4":
        PA = "(Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr)))"
        assert b.count("(runm_mem_write_ea4_U _ st") == 1 and b.count("(runm_mem_write_value4_U _ (autocast") == 1
        b = b.replace("(runm_mem_write_ea4_U _ st", "(runm_mem_write_ea4_U " + PA + " st").replace("(runm_mem_write_value4_U _ (autocast", "(runm_mem_write_value4_U " + PA + " (autocast")
    out.append(b)
hdr = '''(** * Mode U : rangement SW sous une PMP qui accepte l'accès

    Comme [SailMemAccessW.runm_execute_SW] en privilège User : [checked_mem_write], [mem_write_ea], [mem_write_value],
    [vmem_write_addr], [vmem_write_explicit], [vmem_write] puis [execute_STORE] pour un mot aligné, privilège courant User,
    [mstatus.MPRV] = 0, pas de MMU.  À la place des seize [pmpcfg] à A = OFF, l'hypothèse
    [run (pmpCheck (Physaddr a) 4 (Store Data) User) st = Some (None, st)] (accès permis par la PMP), que
    [SailPmpRel2.pmpCheck_user_of_pmp_ok] établit sous [pmp_csr_rel] (réglages des deux processus : [SailPmpSys2.sail_p0_data], [sail_p1_data]).  Hypothèses inchangées : adresse alignée sur
    quatre octets, région PMA inscriptible, [htif_tohost_base = None].

    Axiomes : ceux de [SailMemAccessW] (extensionnalité fonctionnelle, fonctions du modèle [rv32d.*] mentionnées). *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
'''
# reprendre les imports de SailMemAccessW.v tels quels
m = re.search(r"(From Stdlib Require Import[^\n]*\n(?:.*\n)*?)Import Defs\.", aw)
imports = aw[aw.index("Require Import riscv.Utility.BitSlice."):aw.index("Import Defs.")]
open(d + "SailMemUserW.v", "w", encoding="utf-8").write(
    hdr + imports.rstrip() + "\n  Aizelin.Sail.SailMemAccessW Aizelin.Sail.SailMemCheckedW Aizelin.Sail.SailMemUser Aizelin.Sail.SailMemUserA Aizelin.Sail.SailMemUserL Aizelin.Sail.SailMemUserL2.\nImport Defs.\nLocal Open Scope Z_scope.\n\n" + "\n\n".join(out) + "\n")
q = d + "SailMemUserW.v"
x = open(q, encoding="utf-8").read().replace("SailMemAccess.\n  Aizelin.Sail.SailMemAccessW", "SailMemAccess\n  Aizelin.Sail.SailMemAccessW")
open(q, "w", encoding="utf-8").write(x)
