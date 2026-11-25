#!/usr/bin/env python3
"""Engendre proofs/sail/SailStepU<F>.v : les pas des familles de calcul (A), de FENCE (C) et des sauts (B) en mode Utilisateur.

Le théorème du mode U est celui du mode Machine (proofs/sail/SailStepA.v, SailStepC.v, SailStepB.v) où le lien de fetch est [SailFetchLinkU.fetch_link_U] :
privilège User et [mpmode s = User] au lieu de Machine, plus d'hypothèse [pmp_hi_off] (c'est [pmp_gate Fetch] en mode U qui accepte les deux lectures de Sail).
Les théorèmes [InvM_decexec_compute], [InvM_decexec_fence], [InvM_decexec_jump] ne portent aucune hypothèse de mode : ils servent tels quels.
Usage : sail-gen-step-u.py A|B|C|LW|SW|ECALL|LB|LH|LBU|LHU|SB|SH > proofs/sail/SailStepU<F>.v
"""
import re
import sys

fam = sys.argv[1]
cfg = {
    "A": ("SailStepA", "sail_step_compute_M", "sail_step_compute_U", "calcul", "la famille de calcul", ""),
    "B": ("SailStepB", "sail_step_jump_M", "sail_step_jump_U", "sauts", "les branchements, JAL et JALR", "  Local Notation rel2 := (@rel2 Mem Registers).\n"),
    "C": ("SailStepC", "sail_step_fence_M", "sail_step_fence_U", "fence", "FENCE, FENCE.TSO et FENCE.I", ""),
    "LW": ("SailStepLW", "sail_step_lw_M", "sail_step_lw_U", "lw", "LW", ""),
    "SW": ("SailStepSW", "sail_step_sw_M", "sail_step_sw_U", "sw", "SW", ""),
    "LB": ("SailStepLB", "sail_step_lb_M", "sail_step_lb_U", "lb", "LB", ""),
    "LH": ("SailStepLH", "sail_step_lh_M", "sail_step_lh_U", "lh", "LH", ""),
    "LBU": ("SailStepLBU", "sail_step_lbu_M", "sail_step_lbu_U", "lbu", "LBU", ""),
    "LHU": ("SailStepLHU", "sail_step_lhu_M", "sail_step_lhu_U", "lhu", "LHU", ""),
    "SB": ("SailStepSB", "sail_step_sb_M", "sail_step_sb_U", "sb", "SB", ""),
    "SH": ("SailStepSH", "sail_step_sh_M", "sail_step_sh_U", "sh", "SH", ""),
    "ECALL": ("SailStepEcall", "sail_step_ecall_M_cond", "sail_step_ecall_U_cond", "ecall", "ECALL (entree en trap depuis le mode U, [mcause] = 8)",
              "  Variable dec_ECALL_h : forall (w: mword 32) (st: sstate), known w 0xFFFFFFFF 0x73 -> run (encdec_backwards w) st = Some (ECALL tt, st).\n"),
}[fam]
mod, oldname, newname, short, long_, extra_ctx = cfg
src = open(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), "..", "proofs", "sail") + "/%s.v" % mod, encoding="utf-8").read()
a = src.index("  Theorem %s " % oldname)
b = src.index("  Qed.", a) + len("  Qed.\n")
thm = src[a:b]
pre = src[src.index("Set Default Timeout"):src.index("Local Open Scope Z_scope.") + len("Local Open Scope Z_scope.")]

thm = thm.replace(oldname, newname)
if fam == "ECALL":
    old = "st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine -> uint (st PC) mod 4 = 0 -> st htif_tohost_base = None -> pmp_hi_off st ->"
    new = "st cur_privilege = User -> mpmode s = Spec.Machine.User -> uint (st PC) mod 4 = 0 -> st htif_tohost_base = None ->"
    assert old in thm
    thm = thm.replace(old, new)
    thm, n = re.subn(r"intros HI Hrel Hmr Hc Hsm Ha Hh Hhi Hm1", "intros HI Hrel Hmr Hc Hsm Ha Hh Hm1", thm)
    assert n == 1
else:
    old = "st cur_privilege = Machine -> uint (st PC) mod 4 = 0 -> st htif_tohost_base = None -> pmp_hi_off st ->"
    new = "st cur_privilege = User -> s.(mpmode) = Spec.Machine.User -> uint (st PC) mod 4 = 0 -> st htif_tohost_base = None ->"
    assert old in thm
    thm = thm.replace(old, new)
    thm, n = re.subn(r"intros HI Hrel Hmr Hc Ha Hh Hhi Hm1", "intros HI Hrel Hmr Hc Hsm Ha Hh Hm1", thm)
    assert n == 1
old = "fetch_link_M st1 mem s reg1 reg2 z HI1 Hrel1 Hmr"
assert old in thm
thm = thm.replace(old, "fetch_link_U st1 mem s reg1 reg2 z HI1 Hrel1 Hmr")
old = """      | unfold st1; rewrite supd_other by discriminate; exact Ha
      | unfold st1; rewrite supd_other by discriminate; exact Hh
      | exact (hi_off_prot_same st st1 Hps1 Hhi)
"""
new = """      | exact Hsm
      | unfold st1; rewrite supd_other by discriminate; exact Ha
      | unfold st1; rewrite supd_other by discriminate; exact Hh
"""
assert old in thm
thm = thm.replace(old, new)

if fam == "ECALL":
    for o, n, cnt in [
        ("assert (Hc2: st2 cur_privilege = Machine)", "assert (Hc2: st2 cur_privilege = User)", 1),
        ("(Hsm3: forall s3, same5 s s3 -> mpmode s3 = Spec.Machine.Machine)", "(Hsm3: forall s3, same5 s s3 -> mpmode s3 = Spec.Machine.User)", 1),
        ("InvM_ecall st2 s3 Machine", "InvM_ecall st2 s3 User", 2),
        ("(or_introl eq_refl) Hc2", "(or_intror eq_refl) Hc2", 2),
        ("exec_Ecall s3 11 (or_introl (conj (Hsm3 s3 S3) eq_refl))", "exec_Ecall s3 8 (or_intror (conj (Hsm3 s3 S3) eq_refl))", 1),
        ("hyps_ecall Machine", "hyps_ecall User", 1),
        ("ctx_ecall Machine", "ctx_ecall User", 5),
        ("st2 Machine (or_intror eq_refl)", "st2 User (or_intror eq_refl)", 1),
        ("Trap (Machine, ", "Trap (User, ", 1),
        ("(ECALL tt) Machine (ctx_ecall User)", "(ECALL tt) User (ctx_ecall User)", 1),
        ("uint (st'' mcause) = 11", "uint (st'' mcause) = 8", 1),
        ("trap_ms (st mstatus) Machine", "trap_ms (st mstatus) User", 1),
        ("z = 0x73 ->", "z = 0x73 ->", 1),
    ]:
        assert thm.count(o) >= 1, o
        thm = thm.replace(o, n)
    mod2 = ""
elif fam in ("LW", "LB", "LH", "LBU", "LHU"):
    xl = fam.lower()
    for o, n in [
        ("    assert (Hhi2: pmp_hi_off st2) by exact (hi_off_prot_same st st2 Hps12 Hhi).\n", ""),
        ("assert (Hc2: st2 cur_privilege = Machine)", "assert (Hc2: st2 cur_privilege = User)"),
        ("    assert (Hspec3:", "    assert (Hsm3: forall s3, same5 s s3 -> mpmode s3 = Spec.Machine.User) by (intros s3 (_ & _ & _ & A4 & _); rewrite A4; exact Hsm).\n    assert (Hspec3:"),
        ("InvM_decexec_%s_M W st2 mem s3 reg zl HkW (Hrel2 s3 S3 G3) Hm3 Hc2 Hmpr2 HalL Hhi2 Hma2 HrW Hpal2 Hh2 Hg3 Hl3" % fam,
         "InvM_decexec_%s_U W st2 mem s3 reg zl HkW (Hrel2 s3 S3 G3) Hm3 Hc2 (Hsm3 s3 S3) Hmpr2 HalL Hma2 HrW Hpal2 Hh2 Hg3 Hl3" % fam),
        ("runm_%s_explicit W st2 mem s3 reg HkW HI3 Hc2 Hmpr2 HalL Hhi2 Hma2 HrW Hpal2 Hh2" % xl,
         "runm_%s_explicit_U W st2 mem s3 reg HkW (Hrel2 s3 S3 G3) Hc2 (Hsm3 s3 S3) Hmpr2 HalL (inv_pmp st2 _ (proj1 HI3)) Hma2 HrW Hpal2 Hh2 Hg3" % xl),
    ]:
        assert o in thm, o[:50]
        thm = thm.replace(o, n)
    mod2 = "SailStepLWU" if fam == "LW" else "SailStepLdU_" + fam
elif fam in ("SW", "SB", "SH"):
    for o, n in [
        ("    assert (Hhi2: pmp_hi_off st2) by exact (hi_off_prot_same st st2 Hps12 Hhi).\n", ""),
        ("assert (Hc2: st2 cur_privilege = Machine)", "assert (Hc2: st2 cur_privilege = User)"),
        ("    assert (Hspec3:", "    assert (Hsm3: forall s3, same5 s s3 -> mpmode s3 = Spec.Machine.User) by (intros s3 (_ & _ & _ & A4 & _); rewrite A4; exact Hsm).\n    assert (Hspec3:"),
        ("InvM_decexec_%s_M W st2 mem s3 reg m2 HkW (Hrel2 s3 S3 G3) Hm3 Hc2 Hmpr2 HalL Hhi2 Hma2 HwrW Hpal2 Hh2 Hg3 Hs3" % fam,
         "InvM_decexec_%s_U W st2 mem s3 reg m2 HkW (Hrel2 s3 S3 G3) Hm3 Hc2 (Hsm3 s3 S3) Hmpr2 HalL Hma2 HwrW Hpal2 Hh2 Hg3 Hs3" % fam),
    ]:
        assert o in thm, o[:50]
        thm = thm.replace(o, n)
    mod2 = ""
else:
    mod2 = ""

hdr = '''(** * Le pas de %s en mode Utilisateur (engendré par scripts/sail-gen-step-u.py %s)

    Même énoncé que [%s.%s] (voir ce fichier : transcription à la main de [try_step], omissions, hypothèse [elp], [minstret]) pour %s, avec le lien de fetch de
    [SailFetchLinkU.fetch_link_U] : privilège [User] des deux côtés, [pmp_gate Fetch] de la spécification (PMP acceptante pour le fetch) à la place de [pmp_hi_off].

    Axiomes : ceux de [%s] et de [SailFetchLinkU]. *)

''' % (long_, fam, mod, oldname, long_, mod)
out = hdr + pre + "\nRequire Import Aizelin.Sail.SailFetchLinkU Aizelin.Sail.%s%s.\nImport Defs.\n" % (mod, (" Aizelin.Sail." + mod2) if mod2 else "")
out += """
Section S.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).
""" + extra_ctx + "\n" + thm + "End S.\n"
sys.stdout.write(out)
