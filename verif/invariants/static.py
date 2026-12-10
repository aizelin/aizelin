from . import Pred


# xranges de KHwIrq.v:46-47 (plages exécutables de xs_img2) : check_l ne regarde que les fenêtres de 4 octets qui y commencent.
XR = [(0, 92), (96, 216), (256, 628), (640, 1852), (1984, 2044), (7168, 7208), (8192, 8348), (12288, 12412)]


def in_xr(pc):
    return any(lo <= pc <= hi - 4 for lo, hi in XR)


def static_ok(ctx):
    """Aucune instruction EXÉCUTÉE n'écrit mie (champ CSR 0x304, toute forme csrr[wsc][i]) : version dynamique de
    check_l (les fenêtres exécutables de l'image), qui exclut tout mot de ce genre."""
    i = ctx.ins
    if i is not None and in_xr(ctx.pc0) and (i & 0x7F) == 0x73 and ((i >> 12) & 7) != 0 and (i >> 20) == 0x304:
        return "pc %#x : mot %#010x = écriture de mie (csr 0x304), f3=%d" % (ctx.pc0, i, (i >> 12) & 7)


def mie_write_anywhere(ctx):
    """Même test sans la restriction aux xranges : un mot exécuté hors des plages de check_l qui écrit mie (info)."""
    i = ctx.ins
    if i is not None and (i & 0x7F) == 0x73 and ((i >> 12) & 7) != 0 and (i >> 20) == 0x304:
        return "pc %#x : mot %#010x écrit mie (dans xranges : %s)" % (ctx.pc0, i, in_xr(ctx.pc0))


PREDICATES = [Pred("mie_write_anywhere", "proofs/kernel/KHwIrq.v:46-47 (xranges) : information, pas un énoncé Rocq", mie_write_anywhere,
                   known="information : écritures de mie hors des xranges"),
              Pred("static_ok", "proofs/kernel/KHwIrq.v:28-32 (mieb), 51-54 (check_l, static_ok)", static_ok,
                   known="faux sur l'image (csrw mie à 0x270) ; KHwIrq est exclu du build du noyau")]
