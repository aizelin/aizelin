import re
d = str(__import__("pathlib").Path(__file__).resolve().parent.parent / "proofs" / "sail") + "/"
c = open(d + "SailMemAccess.v", encoding="utf-8").read()

def block(name):
    a = c.index("Lemma " + name + " ")
    b = c.index("Qed.", a) + 4
    return c[a:b]

names = ["runm_mem_read4", "runm_translate_and_read4", "runm_vmem_read_addr4", "runm_vmem_read_explicit4", "runm_vmem_read4", "runm_execute_LW"]
addr = {
    "runm_mem_read4": "Physaddr (bits_of_physaddr paddr)",
    "runm_translate_and_read4": "Physaddr (zero_extend' 34 (bits_of_virtaddr gva))",
    "runm_vmem_read_addr4": "Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr))",
    "runm_vmem_read_explicit4": "Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))",
    "runm_vmem_read4": "Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))",
    "runm_execute_LW": "Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) off))",
}
OLDH = "(forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b\"00\") : mword 2)) ->"
ren = {n: n + "_U" for n in names}
ren["runm_checked_mem_read4"] = "runm_checked_mem_read4_U"
ren["run_translateAddr_M"] = "run_translateAddr_U"
ren["run_default_access_info_M"] = "run_default_access_info_U"
ren["run_is_vmem_active_M"] = "run_is_vmem_active_U"
ren["run_transform_M"] = "run_transform_U"
ren["infoM"] = "infoU"
out = []
for n in names:
    b = block(n)
    assert b.count(OLDH) == 1, n
    b = b.replace(OLDH, "run (pmpCheck (%s) 4 (Load Data) User) st = Some (None, st) ->" % addr[n])
    b = b.replace("Machine", "User")
    for k in sorted(ren, key=len, reverse=True):
        b = re.sub(r"\b" + re.escape(k) + r"\b", ren[k], b)
    out.append(b)
hdr = '''(** * Mode U : chargement LW sous une PMP qui accepte l'accès

    Comme [SailMemAccess.runm_execute_LW] en privilège User : [mem_read], [translate_and_read_value], [vmem_read_addr],
    [vmem_read_explicit], [vmem_read] puis [execute_LOAD] pour un mot aligné, le privilège courant est User, [mstatus.MPRV] = 0
    (privilège effectif User, pas de MMU : le modèle compilé n'a pas l'extension S).  À la place des seize [pmpcfg] à A = OFF,
    l'hypothèse [run (pmpCheck (Physaddr a) 4 (Load Data) User) st = Some (None, st)] (accès permis par la PMP), que
    [SailPmpRel2.pmpCheck_user_of_pmp_ok] établit sous [pmp_csr_rel] (réglages des deux processus : [SailPmpSys2.sail_p0_data], [sail_p1_data]).  Hypothèses inchangées : adresse alignée sur
    quatre octets, région PMA lisible, [htif_tohost_base = None].

    Axiomes : ceux de [SailMemAccess] (extensionnalité fonctionnelle, fonctions du modèle [rv32d.*] mentionnées). *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d Riscv.riscv_extras.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailDecode Aizelin.Sail.SailJump Aizelin.Sail.SailRegTac Aizelin.Sail.SailExec Aizelin.Sail.SailArith Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPma Aizelin.Sail.SailMemRead Aizelin.Sail.SailRunMem Aizelin.Sail.SailBytes Aizelin.Sail.SailMemRam Aizelin.Sail.SailMemChecked Aizelin.Sail.SailMemTrans
  Aizelin.Sail.SailMemAccess Aizelin.Sail.SailMemUser Aizelin.Sail.SailMemUserA Aizelin.Sail.SailMemUserL.
Import Defs.
Local Open Scope Z_scope.

Definition infoU : AccessInfo := {| AccessInfo_eff_privilege := User; AccessInfo_pmlen := 0; AccessInfo_as_guest := false |}.

Lemma run_is_vmem_active_U (st: sstate) : run (is_vmem_active User) st = Some (false, st).
Proof. apply run_is_vmem_active_P. reflexivity. Qed.

Lemma run_transform_U (st: sstate) (v: virtaddr) :
  run (transform_effective_address v {| AccessInfo_eff_privilege := User; AccessInfo_pmlen := 0; AccessInfo_as_guest := false |}) st = Some (v, st).
Proof. apply run_transform_P. reflexivity. Qed.

'''
# run_gtda doit exister en version U
gt = block("run_gtda") if False else None
a = c.index("Lemma run_gtda ")
b = c.index("Qed.", a) + 4
g = c[a:b].replace("Machine", "User")
for k in sorted(ren, key=len, reverse=True):
    g = re.sub(r"\b" + re.escape(k) + r"\b", ren[k], g)
g = g.replace("run_gtda", "run_gtda_U")
# les blocs utilisent run_gtda
out = [re.sub(r"\brun_gtda\b", "run_gtda_U", x) for x in out]
open(d + "SailMemUserL2.v", "w", encoding="utf-8").write(hdr + g + "\n\n" + "\n\n".join(out) + "\n")
