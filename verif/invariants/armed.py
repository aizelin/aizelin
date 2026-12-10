from . import Pred, CFGP0, CFGP1, CFGP2, cur


def armed_user(ctx):
    """ArmedHW dans tout état utilisateur (ArmedS le dit de toute décomposition Dyn de l'état) : pmpcfg0 = cfgP0,
    MEIE = 0, mode de mtvec = 0."""
    c = ctx.cpu
    if c.priv != 0:
        return None
    bad = []
    if c.csr[0x3A0] != CFGP0:
        bad.append("pmpcfg0 = %#x (cfgP0 %#x) avec cur = %d" % (c.csr[0x3A0], CFGP0, cur(c)))
    if c.csr[0x304] & 0x800:
        bad.append("MEIE = 1")
    if c.csr[0x305] & 3:
        bad.append("mode de mtvec = %d" % (c.csr[0x305] & 3))
    return "; ".join(bad) or None


def armed_user_cur0(ctx):
    """ArmedHW restreint aux états utilisateur du producteur (cur = 0), seul usage de ArmedS dans KOutQD6.v:85-90, KOutQD10.v:54."""
    if ctx.cpu.priv == 0 and cur(ctx.cpu) == 0:
        return armed_user(ctx)


def pmpany_user(ctx):
    c = ctx.cpu
    if c.priv == 0 and c.csr[0x3A0] not in (CFGP0, CFGP1, CFGP2):
        return "pmpcfg0 = %#x hors {cfgP0, cfgP1, cfgP2}" % c.csr[0x3A0]


PREDICATES = [
    Pred("ArmedHW_user", "proofs/kernel/KStepIC.v:48-49 (ArmedHW), 58-60 (ArmedS) ; cfgP0 : proofs/priv/KernelPmpProc.v:21", armed_user,
         known="ArmedS n'est qu'une prémisse sur l'état de départ (Good2LAr_ArmedS, KOutQP.v:76), pas un invariant"),
    Pred("ArmedHW_user_cur0", "proofs/kernel/KStepIC.v:48-49 ; usages RISC-V-portkhw-d:proofs/kernel/KOutQD6.v:85-90, KOutQD10.v:54", armed_user_cur0),
    Pred("PmpAny_user", "proofs/priv/KernelUProd.v:40 (PmpAny)", pmpany_user),
]
