#!/usr/bin/env python3
"""Aizelin Lab : contrôle une trace brute du banc verif/lab/tb_lab.v et l'enrichit de l'image mémoire.

Usage : lab-trace.py TRACE_BRUTE DOSSIER_IMAGE SORTIE [NOTE]

NOTE (facultatif) est écrite en tête de la trace (« # note … ») et affichée par l'interface ; elle sert à
signaler une image qui n'est pas l'image vérifiée (scripts/lab-securite.sh).

DOSSIER_IMAGE contient program0..3.hex (une ligne par octet, quatre voies, comme pour scripts/hex-to-coq.py).
SORTIE reçoit l'en-tête, les mots non nuls de l'image (lignes « I <adresse> <mot> ») puis la trace brute.

Contrôles (sortie 1 si l'un échoue) : chaque instruction retirée est le mot de l'image à son adresse (pas de
code automodifiant dans la démo) ; le registre écrit est le champ rd de l'instruction ; les valeurs écrites par
lui et par addi depuis x0 sont celles de l'instruction, sauf quand le retrait suivant n'est pas à pc + 4 (une
interruption ou une faute de fetch a remplacé l'instruction, le registre garde son ancienne valeur).  Ils valident
les positions de champs supposées par le banc (élément e2w, instruction en attente, banc de registres).

Variable LAB_HEAD (scripts/lab-prog.sh) : fichier de lignes « # … » recopiées en tête de la trace ; s'il contient
« # attendu », la sortie sur le port doit être exactement ces octets, et deux écritures sur le port doivent être
séparées d'au moins 270 cycles (sinon l'émetteur série de la carte perdrait un octet).

Variable PIPEFILE (scripts/lab-trace.sh avec PIPEALL=1) : lignes P de tous les cycles (+pipefile du banc), contrôlées
comme celles de la fenêtre (étages, masques des règles de retrait) et identiques à elles sur la fenêtre ; elles sont
écrites compressées à côté de la trace (SORTIE avec .pipe.gz à la place de .trace, gzip sans date : même contenu, même
fichier) et la trace l'annonce par une ligne « # pipe <nom> » ; Aizelin Lab les charge quand on sort de la fenêtre.
"""
import gzip
import os
import sys

RAM_BYTES = 1 << 15


def read_image(d):
    ram = bytearray(RAM_BYTES)
    for k in range(4):
        lines = open("%s/program%d.hex" % (d, k)).read().split()
        assert len(lines) == RAM_BYTES // 4, (k, len(lines))
        for i, l in enumerate(lines):
            ram[4 * i + k] = int(l, 16)
    return [int.from_bytes(ram[4 * i: 4 * i + 4], "little") for i in range(RAM_BYTES // 4)]


def unescape(s):
    """Octets d'une sortie attendue : \\n, \\\\ et \\xNN, le reste en UTF-8 (même lecture que lab/lab.js)."""
    out, i = bytearray(), 0
    while i < len(s):
        if s[i] == "\\" and i + 1 < len(s):
            c = s[i + 1]
            if c == "n":
                out.append(10); i += 2; continue
            if c == "\\":
                out.append(92); i += 2; continue
            if c == "x":
                out.append(int(s[i + 2:i + 4], 16)); i += 4; continue
        out += s[i].encode("utf-8"); i += 1
    return bytes(out)


def sext(v, bits):
    return v - (1 << bits) if v & (1 << (bits - 1)) else v


def main():
    raw, imgdir, out = sys.argv[1:4]
    note = sys.argv[4] if len(sys.argv) > 4 else None
    words = read_image(imgdir)
    lines = open(raw).read().splitlines()
    stats = {"R": 0, "M": 0, "C": 0, "D": 0, "P": 0}
    errors = []
    checked = {"code": 0, "rd": 0, "lui": 0, "li": 0, "stage": 0, "interrompues": 0}
    # pc de chaque retrait, dans l'ordre : un lui ou un li dont le retrait suivant n'est pas à pc + 4 a été remplacé
    # par une interruption ou une faute de fetch (ils ne lèvent rien d'eux-mêmes) ; le registre garde alors son
    # ancienne valeur (wbNm écrit privVal, l'ancienne valeur), qui n'est pas contrôlée ici.
    rpcs = [int(ln.split()[3], 16) for ln in lines if ln.startswith("R ")]
    # masque des règles des lignes P (verif/lab/tb_lab.v) : les règles de retrait et wrongEpoch qui y tirent doivent
    # être exactement les lignes R (genre) et D du même cycle
    RETIRE_BIT = {"N": 20, "Z": 21, "L": 17, "l": 18, "S": 19, "F": 15, "G": 16, "D": 22}
    seen = {}
    for ln in lines:
        f = ln.split()
        if f and f[0] in ("R", "D"):
            seen.setdefault(int(f[1]), set()).add(RETIRE_BIT[f[2] if f[0] == "R" else "D"])
    checked["règles"] = 0

    def check_p(f, cnt):
        # étages du pipeline : chaque instruction en vol est le mot de l'image à son adresse
        for slot in f[5:9]:
            if slot == "-":
                continue
            pc, inst = (int(x, 16) for x in slot.split(":")[:2])
            if pc < RAM_BYTES:
                cnt["stage"] += 1
                if words[pc // 4] != inst:
                    errors.append("cycle %s : étage %08x à %08x, l'image contient %08x" % (f[1], inst, pc, words[pc // 4]))
        if len(f) > 9:
            mask = int(f[9], 16)
            fired = {b for b in RETIRE_BIT.values() if mask >> b & 1}
            cnt["règles"] += 1
            if fired != seen.get(int(f[1]), set()):
                errors.append("cycle %s : règles de retrait du masque %s, retraits de la trace %s" %
                              (f[1], sorted(fired), sorted(seen.get(int(f[1]), set()))))

    k = -1
    for ln in lines:
        f = ln.split()
        if not f or f[0] not in stats:
            continue
        stats[f[0]] += 1
        if f[0] == "P":
            check_p(f, checked)
            continue
        if f[0] != "R":
            continue
        cyc, kind, pc, inst = int(f[1]), f[2], int(f[3], 16), int(f[4], 16)
        k += 1
        replaced = k + 1 < len(rpcs) and rpcs[k + 1] != (pc + 4) & 0xFFFFFFFF
        if pc < RAM_BYTES:
            checked["code"] += 1
            if words[pc // 4] != inst:
                errors.append("cycle %d : instruction %08x à %08x, l'image contient %08x" % (cyc, inst, pc, words[pc // 4]))
        if f[5] == "-":
            continue
        rd, val = int(f[5]), int(f[6], 16)
        checked["rd"] += 1
        if (inst >> 7) & 31 != rd:
            errors.append("cycle %d : rd %d, champ rd de %08x = %d" % (cyc, rd, inst, (inst >> 7) & 31))
        op = inst & 0x7F
        if (op == 0x37 or op == 0x13) and replaced:
            checked["interrompues"] += 1
            continue
        if op == 0x37:
            checked["lui"] += 1
            if val != inst & 0xFFFFF000:
                errors.append("cycle %d : lui %08x écrit %08x" % (cyc, inst, val))
        if op == 0x13 and (inst >> 12) & 7 == 0 and (inst >> 15) & 31 == 0:
            checked["li"] += 1
            if val != sext(inst >> 20, 12) & 0xFFFFFFFF:
                errors.append("cycle %d : li %08x écrit %08x" % (cyc, inst, val))
    # en-tête supplémentaire (scripts/lab-prog.sh) : programme nu, sortie attendue, disposition, étiquettes ; on
    # contrôle alors la sortie entière et l'écart entre deux écritures sur le port (émetteur série de la carte :
    # 10 bits de 27 cycles, scripts/add-uart.py ; un octet écrit plus tôt serait perdu sur la carte)
    head = []
    if os.environ.get("LAB_HEAD"):
        head = open(os.environ["LAB_HEAD"], encoding="utf-8").read().splitlines()
        assert all(h.startswith("# ") for h in head), "LAB_HEAD : chaque ligne commence par « # »"
        ccyc = [int(ln.split()[1]) for ln in lines if ln.startswith("C ")]
        got = bytes(int(ln.split()[2]) for ln in lines if ln.startswith("C "))
        for h in head:
            if h.startswith("# attendu "):
                want = unescape(h[len("# attendu "):])
                checked["sortie"] = len(got)
                if got != want:
                    errors.append("sortie %r, attendu %r" % (got, want))
        gaps = [b - a for a, b in zip(ccyc, ccyc[1:])]
        if gaps:
            checked["écart"] = min(gaps)
            if min(gaps) < 270:
                msg = "deux écritures sur le port à %d cycles d'écart (moins de 270 : octet perdu sur la carte)" % min(gaps)
                # programme écrit dans la page (sans sortie attendue, scripts/lab-serve.py) : avertissement en tête
                if any(h.startswith("# attendu ") for h in head):
                    errors.append(msg)
                else:
                    head.append("# note " + msg + " ; la simulation, elle, les reçoit tous")
    pipe, pipe_out, pcnt = os.environ.get("PIPEFILE"), None, {"stage": 0, "règles": 0}
    if pipe:
        plines = open(pipe).read().splitlines()
        cyc = [int(ln.split()[1]) for ln in plines]
        if not plines or cyc != list(range(cyc[0], cyc[0] + len(cyc))):
            errors.append("PIPEFILE : cycles absents ou non consécutifs")
        else:
            win = [ln for ln in lines if ln.startswith("P ")]
            at = int(win[0].split()[1]) - cyc[0] if win else 0
            if plines[at:at + len(win)] != win:
                errors.append("PIPEFILE : lignes P différentes de celles de la fenêtre de la trace")
            for ln in plines:
                check_p(ln.split(), pcnt)
        pipe_out = (out[:-len(".trace")] if out.endswith(".trace") else out) + ".pipe.gz"
        head.append("# pipe " + os.path.basename(pipe_out))
    with open(out, "w", encoding="utf-8", newline="\n") as o:
        o.write("# aizelin-lab trace 1\n")
        if note:
            o.write("# note " + note.replace("\n", " ") + "\n")
        for h in head:
            o.write(h + "\n")
        o.write("# image : mots non nuls de program0..3.hex (adresse, mot)\n")
        for i, w in enumerate(words):
            if w:
                o.write("I %x %08x\n" % (4 * i, w))
        for ln in lines:
            if not ln.startswith("#"):
                o.write(ln + "\n")
    print("événements : %d retraits, %d accès au bus, %d caractères, %d écartées, %d cycles de pipeline" %
          (stats["R"], stats["M"], stats["C"], stats["D"], stats["P"]))
    print("contrôles : %d instructions comparées à l'image, %d registres écrits, %d lui, %d li, %d étages, "
          "%d masques de règles" %
          (checked["code"], checked["rd"], checked["lui"], checked["li"], checked["stage"], checked["règles"]) +
          (" ; %d lui/addi remplacés par une interruption ou une faute, non contrôlés" % checked["interrompues"]
           if checked["interrompues"] else "") +
          (" ; sortie de %d octets comparée à l'attendu" % checked["sortie"] if "sortie" in checked else "") +
          (" ; écart minimal entre deux écritures sur le port : %d cycles" % checked["écart"] if "écart" in checked else ""))
    if pipe:
        print("pipeline complet : %d cycles, %d étages comparés à l'image, %d masques de règles" %
              (len(plines), pcnt["stage"], pcnt["règles"]))
    if errors:
        print("%d erreurs, premières :" % len(errors))
        for e in errors[:10]:
            print("  " + e)
        sys.exit(1)
    if pipe_out:
        with open(pipe, "rb") as f:
            data = gzip.compress(f.read(), compresslevel=9, mtime=0)
        with open(pipe_out, "wb") as f:
            f.write(data)
        print("pipeline complet écrit dans %s (%d octets)" % (pipe_out, len(data)))
    print("trace cohérente avec l'image ; écrite dans %s" % out)


if __name__ == "__main__":
    main()
