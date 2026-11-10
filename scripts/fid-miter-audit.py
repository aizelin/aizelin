#!/usr/bin/env python3
"""T3, palier 20 : audit du branchement des miters de fidélité (docs/t3-fidelite-cadrage.md, §5.10).

Relit le texte des miters que SymbiYosys prouve (fid_miter_<règle>.v, écrits par scripts/formal-fid.py) sans rien
importer de formal-fid.py, et contrôle, règle par règle :
  (B1) chaque entrée de la référence de Kami est branchée comme le veut une correspondance recalculée ici d'après les
       noms et les largeurs : registre r_k <-> l'unique registre « proc_m<i>_k » de mkTop.v, de même largeur ; files à
       un élément full_X/elt_X <-> l'unique registre pff_rv de mkTop.v dont la largeur vaut celle de elt_X plus un (bit
       de présence en haut, contrôlé par contre-épreuve : fid-mut-miter.sh) ; les autres entrées sont dans une liste
       blanche écrite ici avec leur branchement attendu (mémoire programme, lecture de la file rss, mtip) ou sont des
       opérateurs M coupés, laissés libres ;
  (B2) l'état de mkTop est quelconque : chaque registre d'état de mkTop_ns reçoit S_<reg>, une constante libre
       ((* anyconst *)) ; chaque entrée libre est déclarée (* anyconst *) et n'est jamais affectée ;
  (B3) une seule hypothèse (assume) : la lecture combinatoire de la mémoire programme ;
  (B4) mkTop_ns est forcé à la seule règle étudiée (un seul WILL_FIRE à 1, nommé d'après la règle ; aucun pour
       irqSample), reset inactif, aucune méthode de l'environnement appelée sauf setMtip pour irqSample ;
  (B5) chaque sortie de la référence (garde, écritures, appels) figure dans la garde ou une assertion ;
  (B6) chaque registre d'état de mkTop est comparé par une assertion (N_<reg> == …), ou figure dans la liste NONCOMP
       ci-dessous avec la raison pour laquelle il ne l'est pas ; un registre de Kami écrit par la règle est toujours
       comparé.

Usage : fid-miter-audit.py <dossier des références> <mkTop.v> <mkTop_ns.v> <dossier des miters (m_<règle>/)>
Code de retour 1 au premier écart (tous les écarts sont listés).
"""
import os
import re
import sys

RULES = ("modifyPc wrongEpoch decodeLd decodeSt decodeNm execBypass execNm reqLd reqSt reqLdF reqStF repLd repLdZ "
         "repSt wbNm wbNmZ pgmInitRq pgmInitRqEnd pgmInitRs pgmInitRsEnd instFetchRq instFetchRs instFetchRsIgnore "
         "irqSample").split()

# Registres d'état de mkTop_ns qui ne sont comparés à aucun registre de Kami, et pourquoi. Toute différence entre
# cette liste et le calcul est un écart.
NONCOMP = {
    "proc_m13_mtip": "écrit à chaque cycle par la méthode setMtip (fil du timer, oracle de docs/tcb.md) ; comparé "
                     "pour irqSample seulement",
}

# Entrées de la référence hors r_<registre> : branchement attendu (expression exacte dans le miter) et raison.
WHITE = {
    "r_bram_pgm": ("S_bram_pgm", "tableau bram.pgm de Kami (1 024 mots) : le banc RegFile de mkTop, quelconque, "
                                 "lu par l'hypothèse de lecture"),
    "rvv_readVal_pgm": ("S_proc_m1_readRq", "validité de readVal.pgm = registre readRq de mkBramInst"),
    "rvd_readVal_pgm": ("F_bram_s_data", "charge de readVal.pgm = registre de données de mkBramInst"),
    "nd0": ("F_EN_setMtip && F_setMtip_v", "irqSample : la lecture non déterministe de Kami = ce que "
                                           "l'environnement présente à setMtip"),
}
DEQ = re.compile(r"c\d+_deq_rsToProc")      # tête de la file rss (FIFO2, prouvée file en ordre : T6)
CUT = re.compile(r"cut\d+_(mul|div|rem)")   # opérateurs M coupés : libres


def ports(text, module):
    m = re.search(r"module\s+" + re.escape(module) + r"\b(.*?)\);", text, re.S)
    out = {}
    for d, w, n in re.findall(r"\b(input|output)\s+wire\s+(?:\[(\d+)\s*:\s*0\]\s+)?([A-Za-z_][A-Za-z0-9_$]*)",
                              m.group(1)):
        out[n] = (d, int(w) + 1 if w else 1)
    return out


def nsports(text):
    """ports de mkTop_ns, déclarés hors de l'en-tête (style de bsc) : « input  [31 : 0] nom; »"""
    out = {}
    for d, w, n in re.findall(r"^\s*(input|output)\s+(?:wire\s+)?(?:\[(\d+)\s*:\s*0\]\s*)?([A-Za-z_][A-Za-z0-9_$]*)\s*;",
                              text, re.M):
        out[n] = (d, int(w) + 1 if w else 1)
    return out


def regs(text):
    """registres déclarés dans mkTop.v : nom -> largeur"""
    out = {}
    for w, n in re.findall(r"^\s*reg\s+(?:\[(\d+)\s*:\s*0\]\s+)?([A-Za-z_][A-Za-z0-9_$]*)\s*;", text, re.M):
        out[n] = int(w) + 1 if w else 1
    return out


def inst(text, mod, name):
    m = re.search(r"^\s*" + re.escape(mod) + r"\s+" + re.escape(name) + r"\((.*)\);\s*$", text, re.M)
    if not m:
        return None
    out = {}
    for p, e in re.findall(r"\.([A-Za-z_][A-Za-z0-9_$]*)\(((?:[^()]|\([^()]*\))*)\)", m.group(1)):
        out[p] = e.strip()
    return out


def main():
    refdir, topv, nsv, mdir = sys.argv[1:5]
    top = regs(open(topv, encoding="utf-8").read())
    ns = nsports(open(nsv, encoding="utf-8").read())
    state = sorted(n for n, (d, w) in ns.items() if d == "input" and n + "$D_IN" in ns)
    # (B0) l'état de mkTop.v : les cibles de ses affectations synchrones (un seul bloc « posedge CLK » chez bsc) sont
    # exactement les registres d'état de mkTop_ns ; les autres « reg » de mkTop.v sont des temporaires combinatoires
    toptext = open(topv, encoding="utf-8").read()
    seq = set(re.findall(r"^\s*([A-Za-z_][A-Za-z0-9_$]*)\s*<=\s*`BSV_ASSIGNMENT_DELAY", toptext, re.M))
    if toptext.count("posedge CLK") != 1 or seq != set(state):
        print("ÉCART état : registres de mkTop.v %s, état de mkTop_ns %s" % (sorted(seq), state))
        sys.exit(1)
    refs = {r: open(os.path.join(refdir, "fid_%s.v" % r), encoding="utf-8").read() for r in RULES}
    rp = {r: ports(refs[r], "fid_" + r) for r in RULES}
    # largeurs des éléments des files, d'après les références
    eltw = {}
    for r in RULES:
        for n, (d, w) in rp[r].items():
            if n.startswith("r_elt_") or n.startswith("wv_elt_"):
                eltw.setdefault(n.split("elt_", 1)[1], set()).add(w)
    err = []

    def bad(r, msg):
        err.append("%s : %s" % (r, msg))

    def kmap(r, k):
        """correspondance recalculée : (registre de mkTop, tranche ou None, file pour un élément)"""
        c = [n for n in top if re.fullmatch(r"proc_m\d+_" + re.escape(k), n)]
        if len(c) == 1:
            return c[0], None, None
        if c:
            bad(r, "%s : plusieurs registres de mkTop portent ce nom : %s" % (k, c))
            return None
        m = re.fullmatch(r"(full|elt)_(\w+)", k)
        if not m:
            bad(r, "%s : aucun registre de mkTop de ce nom" % k)
            return None
        q = m.group(2)
        if len(eltw.get(q, ())) != 1:
            bad(r, "file %s : largeur d'élément inconnue ou ambiguë %s" % (q, eltw.get(q)))
            return None
        we = next(iter(eltw[q]))
        c = [n for n, w in top.items() if re.fullmatch(r"proc_m\d+_pff_rv", n) and w == we + 1]
        if len(c) != 1:
            bad(r, "file %s : %d registres pff_rv de largeur %d" % (q, len(c), we + 1))
            return None
        if m.group(1) == "full":
            return c[0], str(we), None
        return c[0], "%d:0" % (we - 1), "full_" + q

    used = set()
    for r in RULES:
        p = os.path.join(mdir, "m_%s" % r, "fid_miter_%s.v" % r)
        if not os.path.exists(p):
            bad(r, "miter absent : " + p)
            continue
        t = open(p, encoding="utf-8").read()
        rc = inst(t, "fid_" + r, "r")
        hc = inst(t, "mkTop_ns", "h")
        if rc is None or hc is None:
            bad(r, "instance de la référence ou de mkTop_ns introuvable")
            continue
        anyc = set(re.findall(r"\(\* anyconst \*\) reg\s+(?:\[\d+:0\]\s+)?([A-Za-z_][A-Za-z0-9_]*);", t))
        # (B1) entrées de la référence
        for n, (d, w) in rp[r].items():
            if d != "input":
                continue
            e = rc.get(n)
            if e is None:
                bad(r, "entrée %s non branchée" % n)
                continue
            if n.startswith("r_") and n not in WHITE:
                km = kmap(r, n[2:])
                if km is None:
                    continue
                v, sl, _ = km
                want = "S_%s%s" % (v, "[%s]" % sl if sl else "")
                wv = top[v] if sl is None else (1 if ":" not in sl else int(sl.split(":")[0]) + 1)
                if wv != w:
                    bad(r, "%s : largeur %d, registre %s de largeur %d" % (n, w, want, wv))
                if e != want:
                    bad(r, "%s branchée sur %s, attendu %s" % (n, e, want))
            elif n in WHITE:
                if e != WHITE[n][0]:
                    bad(r, "%s branchée sur %s, attendu %s" % (n, e, WHITE[n][0]))
            elif DEQ.fullmatch(n):
                if e != "F_rss_s_data0":
                    bad(r, "%s branchée sur %s, attendu F_rss_s_data0" % (n, e))
            elif CUT.fullmatch(n):
                if e != "X_" + n or ("X_" + n) not in anyc:
                    bad(r, "opérateur coupé %s : %s n'est pas une entrée libre" % (n, e))
            else:
                bad(r, "entrée %s hors de toute catégorie (branchée sur %s)" % (n, e))
        # (B2) état et entrées libres de mkTop_ns
        for v in state:
            if hc.get(v) != "S_" + v.replace("$", "_") or ("S_" + v.replace("$", "_")) not in anyc:
                bad(r, "registre d'état %s : branché sur %s, pas sur une constante libre" % (v, hc.get(v)))
        for n, e in hc.items():
            if n.startswith("WILL_FIRE_RL_") or n in state or n.endswith("$D_IN") or n.endswith("$EN") or \
                    ns.get(n, ("?",))[0] != "input" or n in ("CLK", "RST_N", "EN_obtain_rq_get", "EN_send_rs_put",
                                                              "EN_setMtip"):
                continue
            if e != "F_" + n.replace("$", "_") or e not in anyc:
                bad(r, "entrée %s de mkTop_ns branchée sur %s" % (n, e))
        for x in anyc:
            if re.search(r"\b" + re.escape(x) + r"\s*(<=|=[^=])", t) or re.search(r"assign\s+" + re.escape(x) + r"\b", t):
                bad(r, "constante libre %s affectée" % x)
        # (B3) une seule hypothèse
        asm = re.findall(r"\bassume\s*\((.*?)\);", t)
        if asm != ["F_bram_rf_D_OUT_1 == S_bram_pgm[H_bram_rf_ADDR_1 * 32 +: 32]"]:
            bad(r, "hypothèses inattendues : %s" % asm)
        # (B4) une seule règle, environnement inactif
        fires = [n for n, e in hc.items() if n.startswith("WILL_FIRE_RL_") and n.endswith("$i") and e == "1'b1"]
        zeros = [n for n, e in hc.items() if n.startswith("WILL_FIRE_RL_") and n.endswith("$i") and e != "1'b1"]
        if any(hc[n] != "1'b0" for n in zeros):
            bad(r, "WILL_FIRE non constant")
        if r == "irqSample":
            if fires:
                bad(r, "irqSample : règle forcée %s" % fires)
            if hc.get("EN_setMtip") != "F_EN_setMtip":
                bad(r, "irqSample : setMtip non libre")
        else:
            if len(fires) != 1 or not re.fullmatch(r"WILL_FIRE_RL_proc_m\d+_%s\$i" % r, fires[0]):
                bad(r, "règle forcée %s" % fires)
            if hc.get("EN_setMtip") != "1'b0":
                bad(r, "setMtip appelée")
        for n in ("EN_obtain_rq_get", "EN_send_rs_put"):
            if hc.get(n) != "1'b0":
                bad(r, "%s = %s" % (n, hc.get(n)))
        if hc.get("RST_N") != "1'b1":
            bad(r, "reset actif")
        # (B5) sorties de la référence utilisées
        body = t.split(" r(", 1)[1]
        for n, (d, w) in rp[r].items():
            if d == "output" and not re.search(r"\bR_%s\b" % re.escape(n), body):
                bad(r, "sortie %s jamais lue" % n)
        if r != "irqSample" and "R_guard" not in re.search(r"wire G = (.*);", t).group(1):
            bad(r, "garde de Kami absente de G")
        # (B6) registres comparés
        comp = set(re.findall(r"a_[A-Za-z0-9_]+: assert \(N_([A-Za-z0-9_$]+?)(?:\[[^\]]*\])? ==", t))
        comp |= set(re.findall(r"assert \(N_([A-Za-z0-9_$]+?)\[[0-9:]+\] == K_", t))
        written = {n[3:] for n, (d, w) in rp[r].items() if d == "output" and n.startswith("we_")}
        for k in written:
            if k in ("bram_pgm", "readVal_pgm"):
                if not re.search(r"a_(bram_wv|readVal_v):", t):
                    bad(r, "écriture de %s non comparée" % k)
                continue
            km = kmap(r, k)
            if km and km[0] not in comp:
                bad(r, "registre %s écrit par Kami non comparé" % k)
        nc = {v for v in state if v not in comp}
        if r == "irqSample" and "proc_m13_mtip" not in comp:
            bad(r, "mtip non comparé")
        used |= nc
        extra = nc - set(NONCOMP)
        if extra:
            bad(r, "registres d'état ni comparés ni justifiés : %s" % sorted(extra))
        print("%-18s entrées %3d, état %d dont %d comparés, %d assertions" % (
            r, sum(1 for d, w in rp[r].values() if d == "input"), len(state), len(comp & set(state)),
            len(re.findall(r"\ba_[A-Za-z0-9_]+: assert", t))))
    stale = set(NONCOMP) - used
    if stale:
        err.append("NONCOMP cite des registres toujours comparés : %s" % sorted(stale))
    for e in err:
        print("ÉCART", e)
    print("audit : %d règles, %d écarts" % (len(RULES), len(err)))
    sys.exit(1 if err else 0)


if __name__ == "__main__":
    main()
