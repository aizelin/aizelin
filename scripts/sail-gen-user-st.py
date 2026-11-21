import re, sys
N = int(sys.argv[1])
MACH = len(sys.argv) > 2 and sys.argv[2] == "--mach"
PRIV = "Machine" if MACH else "User"
SUF = "_P" if MACH else "_U"
d = str(__import__("pathlib").Path(__file__).resolve().parent.parent / "proofs" / "sail") + "/"
def rd(f): return open(d + f, encoding="utf-8").read()
cw, aw = rd("SailMemCheckedW%d.v" % N), rd("SailMemAccessW%d.v" % N)

def block(s, name):
    a = s.index("Lemma " + name + " ")
    b = s.index("Qed.", a) + 4
    return s[a:b]

OLDH = "(forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b\"00\") : mword 2)) ->"
items = [
    (cw, "run_cpwpp_store_%d" % N, None),
    (cw, "runm_checked_mem_write%d" % N, "Physaddr (bits_of_physaddr paddr)"),
    (cw, "runm_mem_write_ea%d" % N, "Physaddr (bits_of_physaddr paddr)"),
    (cw, "runm_mem_write_value%d" % N, "Physaddr (bits_of_physaddr paddr)"),
    (aw, "run_gtda_S_%d" % N, None),
    (aw, "runm_vmem_write_addr%d" % N, "Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr))"),
    (aw, "runm_vmem_write_explicit%d" % N, "Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))"),
    (aw, "runm_vmem_write%d" % N, "Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))"),
    (aw, "runm_execute_STORE%d" % N, "Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) off))"),
]
ren = {} if MACH else {"run_default_access_info_MS": "run_default_access_info_US", "run_translateAddr_MS": "run_translateAddr_US",
       "run_is_vmem_active_M": "run_is_vmem_active_U", "run_transform_M": "run_transform_U", "infoM": "infoU"}
for _, n, _ in items:
    ren[n] = n + SUF
out = []
for src, n, ad in items:
    b = block(src, n)
    if ad is not None:
        assert b.count(OLDH) == 1, n
        b = b.replace(OLDH, "run (pmpCheck (%s) %d (Store Data) %s) st = Some (None, st) ->" % (ad, N, PRIV))
        b = b.replace("(run_pmpCheck_off _ _ _ st Hp)", "Hp")
    if not MACH:
        b = b.replace("Machine", "User")
    for k in sorted(ren, key=len, reverse=True):
        b = re.sub(r"\b" + re.escape(k) + r"\b", ren[k], b)
    if n == "runm_vmem_write_addr%d" % N:
        PA = "(Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr)))"
        e = "(runm_mem_write_ea%d%s _ st" % (N, SUF)
        v = "(runm_mem_write_value%d%s _ (autocast" % (N, SUF)
        assert b.count(e) == 1 and b.count(v) == 1, n
        b = b.replace(e, "(runm_mem_write_ea%d%s %s st" % (N, SUF, PA)).replace(v, "(runm_mem_write_value%d%s %s (autocast" % (N, SUF, PA))
    out.append(b)
imports = ("Require Import riscv.Utility.BitSlice.\n"
 "Require Import Riscv.rv32d_types Riscv.rv32d Riscv.riscv_extras.\n"
 "Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailDecode Aizelin.Sail.SailJump Aizelin.Sail.SailRegTac Aizelin.Sail.SailExec\n"
 "  Aizelin.Sail.SailArith Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPma Aizelin.Sail.SailMemRead Aizelin.Sail.SailRunMem Aizelin.Sail.SailBytes\n"
 "  Aizelin.Sail.SailMemRam Aizelin.Sail.SailMemChecked Aizelin.Sail.SailMemTrans Aizelin.Sail.SailMemTransS Aizelin.Sail.SailMemPmaS\n"
 "  Aizelin.Sail.SailMemWrite Aizelin.Sail.SailMemCheckedW Aizelin.Sail.SailMemAccess Aizelin.Sail.SailMemAccessW\n"
 "  Aizelin.Sail.SailMemWrite%d Aizelin.Sail.SailMemCheckedW%d Aizelin.Sail.SailMemAccess%d Aizelin.Sail.SailMemChecked%d Aizelin.Sail.SailMemAccessW%d\n"
 "  Aizelin.Sail.SailMemUser Aizelin.Sail.SailMemUserA Aizelin.Sail.SailMemUserL2 Aizelin.Sail.SailMemUserW.\n" % (N, N, N, N, N))
hdr = '''(** * Mode %s : rangement de %d octet(s) sous une PMP qui accepte l'accès (engendré par scripts/sail-gen-user-st.py)

    Comme [SailMemAccessW%d.runm_execute_STORE%d] en privilège %s : de [checked_mem_write] à [execute_STORE] pour un accès de %d octet(s),
    privilège courant %s, [mstatus.MPRV] = 0, pas de MMU.  À la place des seize [pmpcfg] à A = OFF, l'hypothèse
    [run (pmpCheck (Physaddr a) %d (Store Data) %s) st = Some (None, st)].

    Axiomes : ceux de [SailMemAccessW%d]. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
''' % (PRIV[0], N, N, N, PRIV, N, PRIV, N, PRIV, N)
open(d + ("SailMemMachSt%d.v" if MACH else "SailMemUserSt%d.v") % N, "w", encoding="utf-8").write(hdr + imports + "Import Defs.\nLocal Open Scope Z_scope.\n\n" + "\n\n".join(out) + "\n")
