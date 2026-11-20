import re, sys
N = int(sys.argv[1])
MACH = len(sys.argv) > 2 and sys.argv[2] == "--mach"
PRIV = "Machine" if MACH else "User"
SUF = "_P" if MACH else "_U"
d = str(__import__("pathlib").Path(__file__).resolve().parent.parent / "proofs" / "sail") + "/"
def rd(f): return open(d + f, encoding="utf-8").read()
ck, ac, ld = rd("SailMemChecked%d.v" % N), rd("SailMemAccess%d.v" % N), rd("SailMemLoad%d.v" % N)

def block(s, name):
    a = s.index("Lemma " + name + " ")
    b = s.index("Qed.", a) + 4
    return s[a:b]

OLDH = "(forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b\"00\") : mword 2)) ->"
items = [
    (ck, "run_cpwpp_load_%d" % N, None),
    (ck, "runm_checked_mem_read%d" % N, "Physaddr (bits_of_physaddr paddr)"),
    (ac, "runm_mem_read%d" % N, "Physaddr (bits_of_physaddr paddr)"),
    (ac, "runm_translate_and_read%d" % N, "Physaddr (zero_extend' 34 (bits_of_virtaddr gva))"),
    (ac, "runm_vmem_read_addr%d" % N, "Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr))"),
    (ac, "run_gtda_%d" % N, None),
    (ac, "runm_vmem_read_explicit%d" % N, "Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))"),
    (ac, "runm_vmem_read%d" % N, "Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))"),
    (ld, "runm_execute_LOAD%d" % N, "Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) off))"),
]
ren = {} if MACH else {"run_default_access_info_M": "run_default_access_info_U", "run_is_vmem_active_M": "run_is_vmem_active_U",
       "run_transform_M": "run_transform_U", "run_translateAddr_M": "run_translateAddr_U", "infoM": "infoU"}
for _, n, _ in items:
    ren[n] = n + SUF
out = []
for src, n, ad in items:
    b = block(src, n)
    if ad is not None:
        assert b.count(OLDH) == 1, n
        b = b.replace(OLDH, "run (pmpCheck (%s) %d (Load Data) %s) st = Some (None, st) ->" % (ad, N, PRIV))
        b = b.replace("(run_pmpCheck_off _ _ _ st Hp)", "Hp").replace("(run_pmpCheck_off _ _ _ st Hp)", "Hp")
    if not MACH:
        b = b.replace("Machine", "User")
    for k in sorted(ren, key=len, reverse=True):
        b = re.sub(r"\b" + re.escape(k) + r"\b", ren[k], b)
    out.append(b)
imports = ("Require Import Riscv.rv32d_types Riscv.rv32d Riscv.riscv_extras.\n"
 "Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailDecode Aizelin.Sail.SailJump Aizelin.Sail.SailRegTac Aizelin.Sail.SailExec Aizelin.Sail.SailArith Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPma Aizelin.Sail.SailMemRead Aizelin.Sail.SailRunMem Aizelin.Sail.SailBytes Aizelin.Sail.SailMemRam Aizelin.Sail.SailMemChecked Aizelin.Sail.SailMemTrans\n"
 "  Aizelin.Sail.SailMemAccess Aizelin.Sail.SailMemChecked%d Aizelin.Sail.SailMemAccess%d Aizelin.Sail.SailMemLoad%d Aizelin.Sail.SailMemUser Aizelin.Sail.SailMemUserA Aizelin.Sail.SailMemUserL2 Aizelin.Sail.SailMemRam%d.\n" % (N, N, N, N))
hdr = '''(** * Mode %s : chargement de %d octet(s) sous une PMP qui accepte l'accès (engendré par scripts/sail-gen-user-ld.py)

    Comme [SailMemLoad%d.runm_execute_LOAD%d] en privilège User : de [checked_mem_read] à [execute_LOAD] pour un accès de %d octet(s),
    privilège courant %s, [mstatus.MPRV] = 0, pas de MMU.  À la place des seize [pmpcfg] à A = OFF, l'hypothèse
    [run (pmpCheck (Physaddr a) %d (Load Data) %s) st = Some (None, st)].

    Axiomes : ceux de [SailMemLoad%d]. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
''' % (PRIV[0], N, N, N, N, PRIV, N, PRIV, N)
open(d + ("SailMemMachLd%d.v" if MACH else "SailMemUserLd%d.v") % N, "w", encoding="utf-8").write(hdr + imports + "Import Defs.\nLocal Open Scope Z_scope.\n\n" + "\n\n".join(out) + "\n")
