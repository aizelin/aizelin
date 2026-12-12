#!/usr/bin/env python3
"""T3, fidélité de mkTop.v au processeur de p4mm (docs/t3-fidelite-cadrage.md) : miter d'une règle.

Pour la règle r, compare la référence fid_r.v (calculée en Coq depuis le processeur de Kami aplati,
proofs/fid/FidRun.v) à mkTop_ns.v (fonction d'état suivant de mkTop.v, scripts/formal-sched.py de t3-sched) forcé
à n'exécuter que r. L'état est quelconque (anyconst) ; le contrôle est combinatoire (profondeur 1).

Assertions :
  (G) la garde de Kami vaut la décision de bsc pour r quand r seule est candidate ;
  (W) sous la garde, chaque registre de Kami a, après r, la même valeur que sa tranche dans mkTop ; pour les files à un
      élément (full.X / elt.X de Kami, registre pff_rv de bsc), l'élément n'est comparé que si la file est pleine
      après la règle (sinon il est sans signification des deux côtés).

Usage : formal-fid.py <fid_r.v> <mkTop_ns.v> <règle> <dossier de sortie>

Palier 20 (contrôle du branchement : scripts/fid-miter-audit.py, fid-cover.sh, fid-mut-miter.sh) ; sans ces variables,
le miter écrit est inchangé :
  FID_COVER=1    ajoute un « cover » par cas (la garde, chaque branche conditionnelle, chaque écriture de Kami), à
                 atteindre en mode cover (non-vacuité, scripts/fid-cover.sh) ;
  FID_MUT=<m>    fausse volontairement le branchement (contre-épreuve, le miter doit échouer) : fullbas:<file> (bit de
                 présence pris en bas de pff_rv), permute:<a>:<b> (deux registres de Kami échangés), sansgarde (garde
                 supplémentaire de la BRAM retirée), bramdecal (lecture de la mémoire programme à l'adresse suivante),
                 eltsansfull (élément comparé même file vide), mtip (mtip comparé hors irqSample), sansism (résultat M
                 de execNm comparé), vide:<file> (garde du miter trop forte : file supposée vide, contre-épreuve de
                 fid-cover.sh).
"""
import os
import re
import sys

# registre de Kami -> (registre de mkTop, tranche ou None, file associée pour un élément)
KMAP = {
    "pc": ("proc_m10_pc", None, None), "fEpoch": ("proc_m10_fEpoch", None, None),
    "pcUpdated": ("proc_m10_pcUpdated", None, None), "pinit": ("proc_m10_pinit", None, None),
    "pinitRq": ("proc_m10_pinitRq", None, None), "pinitRqOfs": ("proc_m10_pinitRqOfs", None, None),
    "pinitRsOfs": ("proc_m10_pinitRsOfs", None, None),
    "btbValid": ("proc_m2_btbValid", None, None), "btbTags": ("proc_m2_btbTags", None, None),
    "btbTargets": ("proc_m2_btbTargets", None, None),
    "rf": ("proc_m4_rf", None, None), "sbFlags": ("proc_m5_sbFlags", None, None),
    "eEpoch": ("proc_m8_eEpoch", None, None),
    "priv": ("proc_m13_priv", None, None), "stall": ("proc_m13_stall", None, None),
    "stalled": ("proc_m13_stalled", None, None), "mtip": ("proc_m13_mtip", None, None),
    "lastPc": ("proc_m13_lastPc", None, None),
    "full_f2d": ("proc_m3_pff_rv", "97", None), "elt_f2d": ("proc_m3_pff_rv", "96:0", "full_f2d"),
    "full_d2e": ("proc_m6_pff_rv", "204", None), "elt_d2e": ("proc_m6_pff_rv", "203:0", "full_d2e"),
    "full_w2d": ("proc_m7_pff_rv", "64", None), "elt_w2d": ("proc_m7_pff_rv", "63:0", "full_w2d"),
    "full_e2w": ("proc_m9_pff_rv", "236", None), "elt_e2w": ("proc_m9_pff_rv", "235:0", "full_e2w"),
}


# registres que mkTop écrit hors des règles : mtip suit la méthode setMtip à chaque cycle (fil du timer, oracle de
# docs/tcb.md, ajouté par scripts/patch-top-bsv.py) ; il n'est pas comparé.
SKIP = {"mtip"}  # sauf pour irqSample

COVER = os.environ.get("FID_COVER") == "1"
MUT = os.environ.get("FID_MUT", "")
if MUT.startswith("fullbas:"):
    _q = MUT.split(":")[1]
    _v, _top, _ = KMAP["full_" + _q]
    _ev, _esl, _ef = KMAP["elt_" + _q]
    KMAP["full_" + _q] = (_v, "0", None)
    KMAP["elt_" + _q] = (_ev, "%s:1" % _top, _ef)
elif MUT.startswith("permute:"):
    _a, _b = MUT.split(":")[1:3]
    KMAP[_a], KMAP[_b] = KMAP[_b], KMAP[_a]
elif MUT == "mtip":
    SKIP = set()
elif MUT and not MUT.startswith("vide:") and MUT not in ("sansgarde", "bramdecal", "eltsansfull", "sansism"):
    sys.exit("FID_MUT inconnu : " + MUT)


def ports(text, module):
    """(direction, largeur, nom) des ports d'un module écrit en style « input wire [w:0] nom » ou ANSI de bsc"""
    m = re.search(r"module\s+" + re.escape(module) + r"\b(.*?)endmodule", text, re.S)
    body = m.group(1)
    out = []
    pat = r"\b(input|output)\b\s*(?:wire\s+)?(?:\[\s*(\d+)\s*:\s*0\s*\]\s*)?(.*?)(?=\binput\b|\boutput\b|;|\)\s*;)"
    for d, w, names in re.findall(pat, body, re.S):
        for n in names.split(","):
            n = n.strip()
            if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_$]*", n):
                out.append((d, int(w) + 1 if w else 1, n))
    return out


def main():
    ref_path, ns_path, rule, outdir = sys.argv[1:5]
    ref = open(ref_path, encoding="utf-8").read()
    ns = open(ns_path, encoding="utf-8").read()
    rmod = "fid_" + rule
    rports = ports(ref, rmod)
    nsports = ports(ns, "mkTop_ns")
    nsw = {n: w for d, w, n in nsports}
    rules = sorted({n[len("WILL_FIRE_RL_"):-2] for d, w, n in nsports if n.startswith("WILL_FIRE_RL_") and n.endswith("$i")})
    vrule = [r for r in rules if r.endswith("_" + rule)]
    # irqSample (lecture non déterministe du fil du timer, écrite dans mtip) n'a pas de signal WILL_FIRE : bsc l'a
    # réduite à une écriture inconditionnelle de mtip (EN = 1, D_IN = EN_setMtip && setMtip_v) ; elle est comparée
    # sans aucune autre règle, la valeur lue par Kami étant celle que l'environnement présente à setMtip
    irq = rule == "irqSample"
    if irq:
        assert not vrule, vrule
        vrule = None
    else:
        assert len(vrule) == 1, (rule, vrule)
        vrule = vrule[0]
    IA = [w for d, w, n in nsports if n == "bram_rf_ADDR_1"][0]  # IADDR (14 par defaut ; fid-scale.sh en essaie d'autres)
    state = sorted({n for d, w, n in nsports if d == "input" and n + "$D_IN" in nsw})
    L = ["`default_nettype none", "module fid_miter_%s(input wire CLK);" % rule]
    for v in state:
        L.append("  (* anyconst *) reg %s S_%s;" % ("[%d:0]" % (nsw[v] - 1) if nsw[v] > 1 else "", v.replace("$", "_")))
        L.append("  wire %s %s$D_IN_h; wire %s$EN_h;" % ("[%d:0]" % (nsw[v] - 1) if nsw[v] > 1 else "", v, v))
    # entrées libres restantes de mkTop_ns (files, BRAM, opérateurs coupés) : quelconques
    others = [(w, n) for d, w, n in nsports if d == "input" and n not in state and not n.startswith("WILL_FIRE_RL_")
              and n not in ("CLK", "RST_N", "EN_obtain_rq_get", "EN_send_rs_put", "EN_setMtip")]
    for w, n in others:
        L.append("  (* anyconst *) reg %s F_%s;" % ("[%d:0]" % (w - 1) if w > 1 else "", n.replace("$", "_")))
    conns = [".CLK(CLK)", ".RST_N(1'b1)", ".EN_obtain_rq_get(1'b0)", ".EN_send_rs_put(1'b0)", ".EN_setMtip(%s)" % ("F_EN_setMtip" if irq else "1'b0")]
    for v in state:
        conns += [".%s(S_%s)" % (v, v.replace("$", "_")), ".%s$D_IN(%s$D_IN_h)" % (v, v), ".%s$EN(%s$EN_h)" % (v, v)]
    for r in rules:
        conns.append(".WILL_FIRE_RL_%s$i(1'b%d)" % (r, 1 if r == vrule else 0))
    if irq:
        L.append("  (* anyconst *) reg F_EN_setMtip;")
        L.append("  wire fire_h = 1'b1;")
    else:
        L.append("  wire fire_h;")
        conns.append(".WILL_FIRE_RL_%s$o(fire_h)" % vrule)
    for w, n in others:
        conns.append(".%s(F_%s)" % (n, n.replace("$", "_")))
    houts = [(w, n) for d, w, n in nsports if d == "output" and not n.endswith("$D_IN") and not n.endswith("$EN")
             and not n.startswith("WILL_FIRE_RL_")]
    for w, n in houts:
        L.append("  wire %s H_%s;" % ("[%d:0]" % (w - 1) if w > 1 else "", n.replace("$", "_")))
        conns.append(".%s(H_%s)" % (n, n.replace("$", "_")))
    L.append("  mkTop_ns h(" + ", ".join(conns) + ");")
    # référence
    rconns = []
    kin = []
    for d, w, n in rports:
        if d == "input":
            if n == "r_bram_pgm":
                rconns.append(".r_bram_pgm(S_bram_pgm)")
            elif n == "rvv_readVal_pgm":
                rconns.append(".rvv_readVal_pgm(S_proc_m1_readRq)")
            elif n == "rvd_readVal_pgm":
                rconns.append(".rvd_readVal_pgm(F_bram_s_data)")
            elif n.startswith("r_"):
                k = n[2:]
                v, sl, _ = KMAP[k]
                rconns.append(".%s(S_%s%s)" % (n, v, "[%s]" % sl if sl else ""))
                kin.append(k)
            elif irq and n == "nd0":
                rconns.append(".nd0(F_EN_setMtip && F_setMtip_v)")
            elif re.fullmatch(r"c\d+_deq_rsToProc", n):
                rconns.append(".%s(F_rss_s_data0)" % n)
            else:
                L.append("  (* anyconst *) reg %s X_%s;" % ("[%d:0]" % (w - 1) if w > 1 else "", n))
                rconns.append(".%s(X_%s)" % (n, n))
        else:
            L.append("  wire %s R_%s;" % ("[%d:0]" % (w - 1) if w > 1 else "", n))
            rconns.append(".%s(R_%s)" % (n, n))
    L.append("  %s r(%s);" % (rmod, ", ".join(rconns)))
    # état suivant de mkTop
    for v in state:
        L.append("  wire %s N_%s = %s$EN_h ? %s$D_IN_h : S_%s;" % ("[%d:0]" % (nsw[v] - 1) if nsw[v] > 1 else "", v, v, v, v))
    written = {n[3:] for d, w, n in rports if d == "output" and n.startswith("we_")}
    pre = []
    COV = []  # cas de non-vacuité (FID_COVER=1)
    KC = {}   # cas vu du seul côté de Kami, quand il diffère (élément d'une file : présence d'après Kami)

    def kfull(fk):  # bit de présence de la file fk après la règle, d'après Kami
        fv2, fsl2, _ = KMAP[fk]
        return ("(R_we_%s ? R_wv_%s : S_%s[%s])" % (fk, fk, fv2, fsl2)) if fk in written else "S_%s[%s]" % (fv2, fsl2)
    # appels externes : enq_rqFromProc (file rqs de Top.bsv) et deq_rsToProc (file rss) ; la règle ne tire que si la
    # file est prête (FULL_N = s_full, EMPTY_N = s_empty dans FIFO2) : ce sont les méthodes de l'environnement de Kami
    calls = [n for d, w, n in rports if d == "output" and n.startswith("ce")]
    enq = [n[2:] for n in calls if n.endswith("_enq_rqFromProc")]
    deq = [n[2:] for n in calls if n.endswith("_deq_rsToProc")]
    gx = "R_guard"
    for c in enq:
        gx += " && (!R_ce%s || F_rqs_s_full)" % c
    for c in deq:
        gx += " && (!R_ce%s || F_rss_s_empty)" % c
    # garde supplémentaire de bsc : l'imprimeur Bluespec de Kami (PP.ml, ppBram) garde la méthode putRq de la BRAM par
    # when (!readRq, noAction) pour une écriture comme pour une lecture, alors que PrimBram.v n'exige readVal = None que
    # pour une lecture ; le Verilog est donc plus restrictif que Kami (jamais plus permissif) pour les règles qui écrivent
    # la BRAM : docs/t3-fidelite-cadrage.md, résultats
    if "bram_pgm" in written and MUT != "sansgarde":
        gx += " && !S_proc_m1_readRq"
    if MUT.startswith("vide:"):  # contre-épreuve de la non-vacuité : garde du miter trop forte (file supposée vide)
        _fv, _fsl, _ = KMAP["full_" + MUT.split(":")[1]]
        gx += " && !S_%s[%s]" % (_fv, _fsl)
    L.append("  wire G = %s;" % gx)
    # mémoire programme : le tableau bram.pgm de Kami (16384 mots de 32 bits) est le banc RegFile de mkTop, extérieur à
    # mkTop_ns (ports bram_rf_*) ; modèle de mémoire : lecture combinatoire à l'adresse demandée, écriture à l'adresse
    # donnée, comparée mot par mot par un indice quelconque J (jamais par copie du tableau)
    L.append("  (* anyconst *) reg [%d:0] S_bram_pgm;" % (32 * 2 ** IA - 1))
    L.append("  (* anyconst *) reg [%d:0] J_bram;" % (IA - 1))
    L.append("  always @* assume (F_bram_rf_D_OUT_1 == S_bram_pgm[%s * 32 +: 32]);"
             % ("(H_bram_rf_ADDR_1 + %d'd1)" % IA if MUT == "bramdecal" else "H_bram_rf_ADDR_1"))
    L.append("  always @* begin")
    L.append("    a_guard: assert (G == fire_h);")
    if COVER:
        COV.append(("guard|G").split("|", 1))
        KC["guard"] = "1'b1"
    L.append("    if (G) begin")
    rq = ["full", "empty", "data0", "data1"]
    if enq:
        c = enq[0]
        L.append("      if (R_ce%s) a_enq: assert ((F_rqs_s_empty ? H_rqs_n_data1 : H_rqs_n_data0) == R_ca%s);" % (c, c))
        if COVER:
            COV.append(("enq|R_ce%s" % c).split("|", 1))
            COV.append(("noenq|!R_ce%s" % c).split("|", 1))
        L.append("      else a_noenq: assert (%s);" % " && ".join("H_rqs_n_%s == F_rqs_s_%s" % (x, x) for x in rq))
    else:
        L.append("      a_noenq: assert (%s);" % " && ".join("H_rqs_n_%s == F_rqs_s_%s" % (x, x) for x in rq))
    if deq:
        c = deq[0]
        L.append("      if (!R_ce%s) a_nodeq: assert (%s);" % (c, " && ".join("H_rss_n_%s == F_rss_s_%s" % (x, x) for x in rq)))
        if COVER:
            COV.append(("deq|R_ce%s" % c).split("|", 1))
            COV.append(("nodeq|!R_ce%s" % c).split("|", 1))
    else:
        L.append("      a_nodeq: assert (%s);" % " && ".join("H_rss_n_%s == F_rss_s_%s" % (x, x) for x in rq))
    for k, (v, sl, full) in sorted(KMAP.items()):
        if v not in state or (k in SKIP and not irq):
            continue
        nk = "(R_we_%s ? R_wv_%s : S_%s%s)" % (k, k, v, "[%s]" % sl if sl else "") if k in written else \
             "S_%s%s" % (v, "[%s]" % sl if sl else "")
        lhs = "N_%s%s" % (v, "[%s]" % sl if sl else "")
        if COVER and k in written:
            COV.append(("we_%s|R_we_%s" % (k, k)).split("|", 1))
        if full and k == "elt_e2w" and rule == "execNm" and MUT != "sansism":
            fv, fsl, _ = KMAP[full]
            ism = "(N_proc_m9_pff_rv[103:97] == 7'h33 && N_proc_m9_pff_rv[128:122] == 7'h01)"
            pre.append("  wire [235:0] K_elt_e2w = %s;" % nk)
            L.append("      if (N_%s[%s]) a_%s: assert (N_proc_m9_pff_rv[235:32] == K_elt_e2w[235:32] && (%s || N_proc_m9_pff_rv[31:0] == K_elt_e2w[31:0]));"
                     % (fv, fsl, k, ism))
            if COVER:
                COV.append(("%s|N_%s[%s]" % (k, fv, fsl)).split("|", 1))
                KC[k] = kfull(full)
        elif full and MUT != "eltsansfull":
            fv, fsl, _ = KMAP[full]
            L.append("      if (N_%s[%s]) a_%s: assert (%s == %s);" % (fv, fsl, k, lhs, nk))
            if COVER:
                COV.append(("%s|N_%s[%s]" % (k, fv, fsl)).split("|", 1))
                KC[k] = kfull(full)
        else:
            L.append("      a_%s: assert (%s == %s);" % (k, lhs, nk))
    # tableau bram.pgm : écriture de Kami (mot d'indice J) contre le port d'écriture du banc ; sans écriture de Kami,
    # le banc n'est pas écrit
    if "bram_pgm" in written:
        L.append("      a_bram_we: assert (R_we_bram_pgm == H_bram_rf_WE);")
        if COVER:
            COV.append(("we_bram_pgm|R_we_bram_pgm").split("|", 1))
        L.append("      a_bram_wv: assert ((R_we_bram_pgm ? R_wv_bram_pgm[J_bram * 32 +: 32] : S_bram_pgm[J_bram * 32 +: 32])"
                 " == ((H_bram_rf_WE && H_bram_rf_ADDR_IN == J_bram) ? H_bram_rf_D_IN : S_bram_pgm[J_bram * 32 +: 32]));")
    else:
        L.append("      a_bram_nowe: assert (!H_bram_rf_WE);")
    # registre natif readVal.pgm (option (Bit 32)) : validité = proc_m1_readRq, charge = registre de données du
    # module mkBramInst (bram_s_data/bram_n_data) quand elle est valide
    if "readVal_pgm" in written:
        L.append("      a_readVal_v: assert (N_proc_m1_readRq == (R_we_readVal_pgm ? R_wvv_readVal_pgm : S_proc_m1_readRq));")
        if COVER:
            COV.append(("readVal_d|R_we_readVal_pgm ? R_wvv_readVal_pgm : S_proc_m1_readRq").split("|", 1))
        L.append("      if (R_we_readVal_pgm ? R_wvv_readVal_pgm : S_proc_m1_readRq) a_readVal_d: assert (H_bram_n_data == (R_we_readVal_pgm ? R_wvd_readVal_pgm : F_bram_s_data));")
    else:
        L.append("      a_readVal_v: assert (N_proc_m1_readRq == S_proc_m1_readRq);")
        if COVER:
            COV.append(("readVal_d|S_proc_m1_readRq").split("|", 1))
        L.append("      if (S_proc_m1_readRq) a_readVal_d: assert (H_bram_n_data == F_bram_s_data);")
    L.append("    end")
    # non-vacuité (FID_COVER=1) : un « cover (garde et cas) » par cas, hors des branches des assertions ; le mode cover de
    # SymbiYosys s'arrête au premier cas inatteignable, scripts/fid-cover.sh relance donc sans les cas déjà décidés
    # double « k_<cas> » : le même cas du seul côté de Kami (garde de Kami seule, sans la disponibilité des files de
    # l'environnement ni la garde supplémentaire de la BRAM) ; un cas c_ inatteignable n'est accepté que si son k_
    # l'est aussi (le vide vient alors de Kami, pas des contraintes du miter)
    for nm, cond in COV:
        L.append("    c_%s: cover (G && (%s));" % (nm, cond))
        L.append("    k_%s: cover (R_guard && (%s));" % (nm, KC.get(nm, cond)))
    L.append("  end")
    i = L.index("  always @* begin")
    L[i:i] = pre
    L.append("endmodule")
    os.makedirs(outdir, exist_ok=True)
    open(os.path.join(outdir, "fid_miter_%s.v" % rule), "w").write("\n".join(L) + "\n")
    print("fid_miter_%s.v : règle %s, %d registres d'état, %d entrées libres, %d registres écrits par Kami"
          % (rule, vrule, len(state), len(others), len(written)))


if __name__ == "__main__":
    main()
