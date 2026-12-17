from . import Pred, w32


def img(ctx):
    c, bad = ctx.cpu, []
    for a, v, n in ((0, 268436115, "boot : addi sp"), (0x270, 809504883, "tremplin : csrw mie, zero"), (0x2074, 115, "ecall du premier envoi")):
        if w32(c, a) != v:
            bad.append("mot %#x = %d, attendu %d (%s)" % (a, w32(c, a), v, n))
    return "; ".join(bad) or None


def reset(ctx):
    c = ctx.cpu
    ok = (c.pc == 0 and c.priv == 3 and c.csr[0x304] == 0 and c.csr[0x3A0] == 0 and c.csr[0x3B0] == 0 and c.csr[0x300] == 0)
    return None if ok else "reset : pc %#x priv %d mie %#x pmpcfg0 %#x pmpaddr0 %#x" % (c.pc, c.priv, c.csr[0x304], c.csr[0x3A0], c.csr[0x3B0])


PREDICATES = [
    Pred("smoke_img", "proofs/kernel/Smoke.v:19-24 (smoke_img_boot, _tramp, _ecall)", img, "init"),
    Pred("smoke_reset", "proofs/kernel/Smoke.v:27-29, 49-51 (h_mie, h_mtie, pmpcfg0, pmpaddr0 nuls ; pc 0, mode M)", reset, "init"),
]
