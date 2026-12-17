from . import Pred


def mier(ctx):
    """MieR : en mode M, mstatus.MIE = 0 et (MPP = 3 -> MPIE = 0)."""
    c = ctx.cpu
    if c.priv != 3:
        return None
    ms = c.csr[0x300]
    mie, mpie, mpp = (ms >> 3) & 1, (ms >> 7) & 1, (ms >> 11) & 3
    if mie != 0 or (mpp == 3 and mpie != 0):
        return "mode M avec MIE=%d MPIE=%d MPP=%d" % (mie, mpie, mpp)


def irqoff_after_kernel(ctx):
    """IrqOffI (mtie = 0 et msie = 0) dans tout état utilisateur atteint après une première entrée du noyau (le tremplin
    0x270 écrit mie = 0).  Le prologue du producteur, avant, tourne avec MTIE = 1 (H_prol_irqoff)."""
    c, st = ctx.cpu, ctx.st
    if ctx.pc0 == 0x270 and ctx.priv0 == 3:
        st["kernel_entered"] = True
    if st.get("kernel_entered") and c.priv == 0 and (c.csr[0x304] & 0x88):
        return "état utilisateur après entrée du noyau avec mie = %#x" % c.csr[0x304]


PREDICATES = [
    Pred("MieR", "proofs/priv/KernelMie.v:43-45 (MieR, MieInv)", mier),
    Pred("IrqOffI_after_kernel", "proofs/kernel/KStepIA.v:36 (IrqOffI), usage KOutQD6.v:85", irqoff_after_kernel),
]
