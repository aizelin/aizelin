from . import Pred, cur, ctx_pc

PROL = (0x2000, 0x2078)     # prologue 0x2000..0x202c et site du premier envoi 0x2030..0x2074 (KOutQD.v:60-62, KUConProl.v:102)


def axs(ctx):
    """Traduction exécutable de « AXs ou QInfoAX » : à chaque entrée en mode utilisateur (mret) tant que la sortie est vide et que le producteur n'a pas fait son ecall de 0x2074,
    - cur = 1 ou 2 : le producteur (processus 0) est sauvé, son pc sauvé dans le prologue (ProdSavedX) ;
    - cur = 0 : le pc est dans le prologue (QInfoAX : ProlPc).
    Journal vide = aucun mot écrit sur le port (getLog m0 = outlog 0).  Non traduit : Dyn, les files vides (q0of, q1of), RchX."""
    c, st = ctx.cpu, ctx.st
    if ctx.priv0 == 0 and ctx.pc0 == 0x2074 and ctx.ins == 0x73:
        st["ecall"] = True          # premier ecall du producteur : AXs n'est plus requis (relais par QOfin)
    if st.get("ecall"):
        return None
    if not (ctx.priv0 == 3 and c.priv == 0 and ctx.is_mret) or c.out:
        return None
    k = cur(c)
    if k in (1, 2):
        pc0 = ctx_pc(c, 0)
        if not PROL[0] <= pc0 <= PROL[1]:
            return "AXs : cur = %d mais pc sauvé du producteur = %#x hors du prologue %s" % (k, pc0, tuple(map(hex, PROL)))
    elif k == 0:
        if not PROL[0] <= c.pc <= PROL[1]:
            return "QInfoAX : cur = 0, pc = %#x hors du prologue" % c.pc
    else:
        return "cur = %d hors de 0..2" % k


PREDICATES = [Pred("AXs_or_prolog", "RISC-V-portkhw-d:proofs/kernel/KOutQD.v:58-81 (ProdSavedX, QXfld, AXsInfo, AXs) ; KUConProlQI.v:135 (QInfoAX) ; QOfinD KOutQD6.v:52 (même arbre portkhw-d)", axs)]
