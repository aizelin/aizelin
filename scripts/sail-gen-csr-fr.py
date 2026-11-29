#!/usr/bin/env python3
"""Engendre, pour les CSR de table (mscratch, mepc, mcause, pmpaddr0..3, pmpcfg0), le pas complet de CSRRW en mode Machine.

Usage : sail-gen-csr-fr.py fr     > proofs/sail/SailInvTblFr.v      (InvM_CSR_<num>_reg_fr : instance de SailInvTbl.inv_CSR_reg_fr, d'après SailInvTblInst.v)
        sail-gen-csr-fr.py step   > proofs/sail/SailStepCsrInst.v   (sail_step_csrrw_<num>_M : instance de SailStepCsr.sail_step_csrrw_M)
        sail-gen-csr-fr.py stepi  > proofs/sail/SailStepCsrImmInst.v (sail_step_<op>i_<num>_M : instance de SailStepCsrI.sail_step_csri_M)
Le dépôt contient exactement la sortie (contrôle de sail-proof.sh)."""
import os
import re
import sys

d = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "proofs", "sail") + "/"
inst = open(d + "SailInvTblInst.v", encoding="utf-8").read()

# numéro -> (registres Sail dont la précondition dépend, numéro décimal)
NUMS = [("340", []), ("341", []), ("342", ["mcause"]), ("3B0", ["pmpaddr_n"]), ("3B1", ["pmpaddr_n"]), ("3B2", ["pmpaddr_n"]),
        ("3B3", ["pmpaddr_n"]), ("3A0", ["pmpcfg_n"])]

HNX = "(fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate))"
OLD_CONCL = "/\\ rel st' s' /\\ InvM st' s'.(mpcsrs) /\\ st' cur_privilege = Machine."
NEW_CONCL = OLD_CONCL[:-1] + """
      /\\ st' PC = st PC /\\ st' nextPC = st nextPC /\\ st' minstret = st minstret /\\ st' minstret_increment = st minstret_increment
      /\\ spc s' = spc s /\\ snpc s' = snpc s /\\ mpmode s' = mpmode s
      /\\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase s))
      /\\ getXAddrs (MetricRiscvMachine.getMachine (mpbase s')) = getXAddrs (MetricRiscvMachine.getMachine (mpbase s))."""


def theorem(num, kind="reg"):
    a = inst.index("Theorem InvM_CSR_%s_%s " % (num, kind))
    b = inst.index("Qed.", a) + 4
    return inst[a:b]


def fr_text(num, kind="reg"):
    t = theorem(num, kind)
    t = t.replace("InvM_CSR_%s_%s" % (num, kind), "InvM_CSR_%s_%s_fr" % (num, kind), 1)
    assert OLD_CONCL in t
    t = t.replace(OLD_CONCL, NEW_CONCL, 1)
    assert "exact (inv_CSR_%s " % kind in t
    t = t.replace("exact (inv_CSR_%s " % kind, "exact (inv_CSR_%s_fr " % kind, 1)
    opnd = "rs1" if kind == "reg" else "imm"
    assert t.count(" op %s rd st s" % opnd) == 1
    t = t.replace(" op %s rd st s" % opnd, " " + HNX + " op %s rd st s" % opnd, 1)
    return t


def precond(num, opname="CSRRW", kind="reg"):
    """Texte de la précondition d'écriture de l'instance (entre les hypothèses de mode et [exists]), avec op := CSRRW."""
    t = theorem(num, kind)
    m = re.search(r"s\.\(mpmode\) = Spec\.Machine\.Machine ->\n\s+(\(wr_needed op .*?\)) ->\n\s+exists", t, re.S)
    if m is None:
        return None
    return m.group(1).replace("op", opname)


def gen_fr():
    hdr = open(d + "SailInvTblInst.v", encoding="utf-8").read()
    hdr = hdr[hdr.index("Set Default Timeout"):hdr.index("Section InstI.")]
    top = """(** * Zicsr sur les CSR de table avec cadre (pas complet) : [InvM_CSR_<num>_reg_fr] et [InvM_CSR_<num>_imm_fr] (engendré par scripts/sail-gen-csr-fr.py)

    [InvM_CSR_<num>_reg] ([SailInvTblInst]) et, en plus, le cadre : [PC], [nextPC], [minstret], [minstret_increment] inchangés côté Sail ; pc, pc suivant, mode, mémoire et
    adresses exécutables inchangés côté spécification.  Instances de [SailInvTbl.inv_CSR_reg_fr] et [SailInvTbl.inv_CSR_imm_fr].

    Axiomes : ceux de [SailInvTbl] et [SailCsrInst]. *)

"""
    body = "\n\n".join("  " + fr_text(n, k) for k in ("reg", "imm") for n, _ in NUMS)
    return top + hdr + "Section InstI.\n  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.\n  Context {Regs_ok: map.ok Registers}.\n\n" + body + "\nEnd InstI.\n"


def gen_step():
    top = """(** * Le pas complet de CSRRW, CSRRS et CSRRC en mode Machine sur les CSR de table (engendré par scripts/sail-gen-csr-fr.py)

    [sail_step_<op>_<num>_M] (<op> = csrrw, csrrs, csrrc) : instance de [SailStepCsr.sail_step_csr_M] pour mscratch (340), mepc (341), mcause (342), pmpaddr0..3 (3B0..3B3) et pmpcfg0 (3A0), avec
    [InvM_CSR_<num>_reg_fr] ([SailInvTblFr]).  La précondition d'écriture est celle de l'équivalence d'exécution (valeur de mcause acceptée, pmpaddr sous 2^30, octets de pmpcfg0
    sous 16), vérifiée sur la valeur du registre source.

    Axiomes : ceux de [SailStepCsr] et [SailInvTblFr]. *)

Set Default Timeout 900.
From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute.
Require Import riscv.Spec.ExecuteCSR riscv.Spec.CSR riscv.Spec.CSRField riscv.Spec.CSRGetSet.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv
  Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrSpec Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailCsrGen Aizelin.Sail.SailCsrSpecGen Aizelin.Sail.SailEquivCsrGen Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailCsrCause Aizelin.Sail.SailCsrPmpAddr Aizelin.Sail.SailCsrPmpCfg
  Aizelin.Sail.SailCsrPmpCfgZ Aizelin.Sail.SailCsrPmpCfgReg Aizelin.Sail.SailCsrInstCfg Aizelin.Sail.SailStepA Aizelin.Sail.SailStepCsr Aizelin.Sail.SailInvTblFr
  Aizelin.Sail.SailDecCsr_CSRRW Aizelin.Sail.SailDecCsr_CSRRS Aizelin.Sail.SailDecCsr_CSRRC Aizelin.Sail.SailStepCsrDec.
Import Defs.
Local Open Scope Z_scope.

"""
    out = []
    ops = [("CSRRW", "csrrw", "0x1073"), ("CSRRS", "csrrs", "0x2073"), ("CSRRC", "csrrc", "0x3073")]
    for num, regs in NUMS:
        dec = str(int(num, 16))
        out.append("Lemma uint_ox_%s : uint (Ox\"%s\" : mword 12) = %s.\nProof. vm_compute. reflexivity. Qed." % (num, num, dec))
        for OP, op, kv in ops:
            pc = precond(num, OP)
            nm = "%s_%s" % (num, op)
            if pc is None:
                pre = "Definition pre_%s (_: sstate) (_: regidx) : Prop := True." % nm
                stab = "Lemma stab_%s (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_%s st0 rs1 -> pre_%s st1 rs1.\nProof. intros _ P. exact P. Qed." % (nm, nm, nm)
            else:
                pre = "Definition pre_%s (st: sstate) (rs1: regidx) : Prop := %s." % (nm, pc)
                rw = ", ".join(["(sget_stab st0 st1 (ridx rs1) H)"] + ["(H %s ltac:(discriminate) ltac:(discriminate))" % r for r in regs])
                stab = ("Lemma stab_%s (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_%s st0 rs1 -> pre_%s st1 rs1.\n"
                        "Proof. intros H P. unfold pre_%s in *. rewrite %s. exact P. Qed.") % (nm, nm, nm, nm, rw)
            out.append(pre + "\n\n" + stab)
    sec = "Section InstS.\n  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.\n  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.\n\n"
    for num, regs in NUMS:
        dec = str(int(num, 16))
        for OP, op, kv in ops:
            nm = "%s_%s" % (num, op)
            sec += ("  Definition sail_step_%s_M := @sail_step_csr_M Mem Registers (Ox\"%s\") %s pre_%s %s %s (eq_refl : Z.land %s 3 = 3)\n"
                    "    (fun w st Hk => dec_%s w st Hk) (fun z Hk => rdec_%s z Hk) uint_ox_%s stab_%s\n"
                    "    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_%s_reg_fr %s rs1 rd st0 s0 HI Hr Hp Hm%s).\n\n") % (
                        nm, num, dec, nm, OP, kv, kv, OP, OP, num, nm, num, OP, "" if precond(num, OP) is None else " Hpre")
    sec += "End InstS.\n"
    return top + "\n\n".join(out) + "\n\n" + sec


def gen_stepi():
    step = gen_step()
    top = step[:step.index("Lemma uint_ox_")]
    top = top.replace("Le pas complet de CSRRW, CSRRS et CSRRC", "Le pas complet de CSRRWI, CSRRSI et CSRRCI")
    top = top.replace("[sail_step_<op>_<num>_M] (<op> = csrrw, csrrs, csrrc) : instance de [SailStepCsr.sail_step_csr_M]",
                      "[sail_step_<op>i_<num>_M] (<op> = csrrw, csrrs, csrrc) : instance de [SailStepCsrI.sail_step_csri_M]")
    top = top.replace("[InvM_CSR_<num>_reg_fr]", "[InvM_CSR_<num>_imm_fr]")
    top = top.replace("vérifiée sur la valeur du registre source", "vérifiée sur l'immédiat")
    top = top.replace("Aizelin.Sail.SailStepCsr Aizelin.Sail.SailInvTblFr", "Aizelin.Sail.SailStepCsr Aizelin.Sail.SailStepCsrI Aizelin.Sail.SailStepCsrInst Aizelin.Sail.SailInvTblFr")
    top = top.replace("Aizelin.Sail.SailDecCsr_CSRRW Aizelin.Sail.SailDecCsr_CSRRS Aizelin.Sail.SailDecCsr_CSRRC",
                      "Aizelin.Sail.SailDecCsr_CSRRWI Aizelin.Sail.SailDecCsr_CSRRSI Aizelin.Sail.SailDecCsr_CSRRCI")
    out = []
    ops = [("CSRRW", "csrrw", "0x5073"), ("CSRRS", "csrrs", "0x6073"), ("CSRRC", "csrrc", "0x7073")]
    for num, regs in NUMS:
        for OP, op, kv in ops:
            pc = precond(num, OP, "imm")
            nm = "%s_%s" % (num, op)
            if pc is None:
                pre = "Definition prei_%s (_: sstate) (_: mword 5) : Prop := True." % nm
                stab = "Lemma stabi_%s (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_%s st0 imm -> prei_%s st1 imm.\nProof. intros _ P. exact P. Qed." % (nm, nm, nm)
            else:
                pre = "Definition prei_%s (st: sstate) (imm: mword 5) : Prop := %s." % (nm, pc)
                rw = ", ".join("(H %s ltac:(discriminate) ltac:(discriminate))" % r for r in regs)
                stab = ("Lemma stabi_%s (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_%s st0 imm -> prei_%s st1 imm.\n"
                        "Proof. intros H P. unfold prei_%s in *. rewrite %s. exact P. Qed.") % (nm, nm, nm, nm, rw)
            out.append(pre + "\n\n" + stab)
    sec = "Section InstSI.\n  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.\n  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.\n\n"
    for num, regs in NUMS:
        dec = str(int(num, 16))
        for OP, op, kv in ops:
            nm = "%s_%s" % (num, op)
            sec += ("  Definition sail_step_%si_%s_M := @sail_step_csri_M Mem Registers (Ox\"%s\") %s prei_%s %s %s (eq_refl : Z.land %s 3 = 3)\n"
                    "    (fun w st Hk => dec_%sI w st Hk) (fun z Hk => rdec_%sI z Hk) uint_ox_%s stabi_%s\n"
                    "    (fun imm rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_%s_imm_fr %s imm rd st0 s0 HI Hr Hp Hm%s).\n\n") % (
                        op, num, num, dec, nm, OP, kv, kv, OP, OP, num, nm, num, OP, "" if precond(num, OP, "imm") is None else " Hpre")
    sec += "End InstSI.\n"
    return top + "\n\n".join(out) + "\n\n" + sec


if len(sys.argv) != 2 or sys.argv[1] not in ("fr", "step", "stepi"):
    sys.exit(__doc__)
sys.stdout.write({"fr": gen_fr, "step": gen_step, "stepi": gen_stepi}[sys.argv[1]]())
