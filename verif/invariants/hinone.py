from . import Pred


def hinone(ctx):
    """HiNone / UHi : aucun accès mémoire hors de la RAM [0, 0x10000) et du port de sortie (l'émulateur lève Violation)."""
    return ctx.violation


PREDICATES = [Pred("HiNone_access", "proofs/kernel/KMemHi.v:86,99 (HiNoneM, HiNone) ; KChain8.v:99 (UHi)", hinone)]
