import re, sys
N = int(sys.argv[1])
d = str(__import__("pathlib").Path(__file__).resolve().parent.parent / "proofs" / "sail") + "/"
def rd(f): return open(d + f, encoding="utf-8").read()
ld, st = rd("SailEquivLoad%d.v" % N), rd("SailEquivStore%d.v" % N)
L_NAMES = {1: ["equiv_LOAD1", "equiv_LB", "equiv_LBU"], 2: ["equiv_LOAD2", "equiv_LH", "equiv_LHU"]}[N]
S_NAME = {1: "equiv_SB", 2: "equiv_SH"}[N]
CONC_L = L_NAMES[1:]

def thm(s, name):
    a = s.index("  Theorem %s " % name)
    b = s.index("  Qed.", a) + len("  Qed.")
    return s[a:b]

OLDH = "(forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b\"00\") : mword 2)) ->"
NL = chr(10)
ren = {n: n + "_U" for n in L_NAMES + [S_NAME]}
ren["runm_execute_LOAD%d" % N] = "runm_execute_LOAD%d_U" % N
ren["runm_execute_STORE%d" % N] = "runm_execute_STORE%d_U" % N

def to_u(t, kind):
    assert t.count(OLDH) == 1
    t = t.replace(OLDH, "run (pmpCheck (Physaddr (zero_extend' 34 va)) %d (%s Data) User) st = Some (None, st) ->" % (N, kind))
    assert t.count("st cur_privilege = Machine ->") == 1
    t = t.replace("st cur_privilege = Machine ->", "st cur_privilege = User ->" + NL + "    s.(mpmode) = Spec.Machine.User ->")
    t = re.sub(r"intros (.*?) Hc Hmp Hal Hp Hm", lambda m: "intros " + m.group(1) + " Hc Hsm Hmp Hal Hp Hm", t)
    for k in sorted(ren, key=len, reverse=True):
        t = re.sub(r"\b" + re.escape(k) + r"\b", ren[k], t)
    return t

REL = ("pmp_csr_rel st (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) ->")

def u2(tu, name, kind, args, last, hyps):
    # tu : théorème U ; produit la variante U2
    a = tu.index("  Proof.")
    head = tu[:a]
    H = "run (pmpCheck (Physaddr (zero_extend' 34 va)) %d (%s Data) User) st = Some (None, st) ->" % (N, kind)
    assert head.count(H) == 1
    head = head.replace(H, REL).replace("Theorem %s_U " % name, "Theorem %s_U2 " % name, 1)
    other = {"Load": "Load", "Store": "Store"}[kind]
    left = "left" if kind == "Load" else "right"
    proof = '''  Proof.
    intros off va addr Hrel Hmr Hc Hsm Hmp Hal Hcsr %(h)s.
    pose proof (sget_rel st s Hrel _ (ridx_range rs1)) as G1.
    assert (Hva: va = to_mw addr) by (subst va addr off; rewrite G1, br_ext, br_add; reflexivity).
    assert (Hua: uint va = Zmod.unsigned addr) by (rewrite Hva, uint_to_mw; reflexivity).
    assert (Hz: uint (zero_extend' 34 va : mword 34) = uint va).
    { unfold zero_extend'. change 34 with 34. erewrite uint_zext; [reflexivity|lia|lia]. }
    assert (HF: exists f, run (accessFaultFromAccessType (%(k)s Data)) st = Some (f, st)) by (eexists; reflexivity).
    destruct HF as [f HF].
    assert (Hok: PmpSpec.pmp_ok (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) Spec.Machine.User Spec.Machine.%(k)s (uint (zero_extend' 34 va : mword 34)) %(n)d = true).
    { rewrite Hz, Hua. unfold pmp_gate, pmp_okR in Hg. rewrite Hsm in Hg. cbn [data_mode ld_access] in Hg. exact Hg. }
    pose proof (pmpCheck_user_of_pmp_ok st _ _ _ _ _ (zero_extend' 34 va) %(n)d (%(k)s Data) Spec.Machine.%(k)s f Hcsr ltac:(lia) ltac:(%(lr)s; split; reflexivity) HF Hok) as HP.
    exact (%(nm)s_U st mem s imm %(args)s reg %(last)s Hrel Hmr Hc Hsm Hmp Hal HP %(hyps)s).
  Qed.
''' % dict(h=("Hm Hr Hpal Hh Hg Hl" if kind == "Load" else "Hm Hw Hpal Hh Hg Hs"), k=kind, n=N, lr=left, nm=name, args=args, last=last, hyps=hyps)
    return head + proof

blocks = []
us = {}
for n in L_NAMES:
    us[n] = to_u(thm(ld, n), "Load"); blocks.append(us[n])
us[S_NAME] = to_u(thm(st, S_NAME), "Store"); blocks.append(us[S_NAME])
for n in CONC_L:
    blocks.append(u2(us[n], n, "Load", "rs1 rd", "z", "Hm Hr Hpal Hh Hg Hl"))
blocks.append(u2(us[S_NAME], S_NAME, "Store", "rs2 rs1", "m2", "Hm Hw Hpal Hh Hg Hs"))

hdr = '''(** * Chargements et rangements de %d octet(s) en mode U : équivalence Sail / spécification (engendré par scripts/sail-gen-user-eq.py)

    Comme [SailEquivMemU.equiv_LW_U] / [equiv_SW_U] et [SailEquivMemU2.equiv_LW_U2] / [equiv_SW_U2] pour la largeur %d :
    [%s_U] (et le théorème générique [%s_U]), [%s_U] ; variantes [_U2] où l'hypothèse sur [pmpCheck] de Sail est remplacée par
    [SailPmpRel2.pmp_csr_rel] (une seule hypothèse de PMP, celle de la spécification).  Restrictions : celles de
    [equiv_LW_U] au §4 quinquies du cadrage, pour la largeur %d.

    Axiomes : ceux de [%s] et [%s]. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Memory coqutil.Word.Bitwidth coqutil.Word.Bitwidth32 coqutil.Word.LittleEndianList.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Utility.FreeMonad.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require processor.PmpSpec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv
  Aizelin.Sail.SailBits Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailMemAccess Aizelin.Sail.SailMemAccessW Aizelin.Sail.SailSpecMem
  Aizelin.Sail.SailEquivMem Aizelin.Sail.SailMemRelW Aizelin.Sail.SailEquivLoad%d Aizelin.Sail.SailEquivStore%d
  Aizelin.Sail.SailSpecMem%d Aizelin.Sail.SailSpecStore%d Aizelin.Sail.SailMemLoad%d Aizelin.Sail.SailMemAccessW%d
  Aizelin.Sail.SailMemUserLd%d Aizelin.Sail.SailMemUserSt%d Aizelin.Sail.SailPmpRel2.
Import Defs.
Local Open Scope Z_scope.

Section T.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

''' % (N, N, CONC_L[0], L_NAMES[0], S_NAME, N, "SailEquivLoad%d" % N, "SailEquivStore%d" % N, N, N, N, N, N, N, N, N)
open(d + "SailEquivMemUn%d.v" % N, "w", encoding="utf-8").write(hdr + (NL + NL).join(blocks) + NL + "End T.\n")
