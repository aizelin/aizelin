import re, sys, collections
path = sys.argv[1]
ids, names = {}, {}
with open(path, encoding="utf-8", errors="replace") as f:
    header = True
    changes = collections.Counter()
    first, last = {}, {}
    t = 0
    for line in f:
        line = line.strip()
        if header:
            m = re.match(r"\$var\s+\w+\s+(\d+)\s+(\S+)\s+(\S+)", line)
            if m:
                names.setdefault(m.group(2), m.group(3))
            if line.startswith("$enddefinitions"):
                header = False
            continue
        if line.startswith("#"):
            t = int(line[1:]); continue
        m = re.match(r"^([01xz])(\S+)$", line) or re.match(r"^b(\S+)\s+(\S+)$", line)
        if not m: continue
        ident = m.group(2)
        changes[ident] += 1
        first.setdefault(ident, t); last[ident] = t
want = ["spi_clk", "spi_csn", "spi_mosi", "spi_miso", "led", "en_obtain_rq_get", "mem_rq_addr", "mem_rq_iswrite",
        "WILL_FIRE_RL_proc_m10_instFetchRq", "WILL_FIRE_RL_proc_m13_reqSt", "WILL_FIRE_RL_proc_m13_reqLd", "WILL_FIRE_RL_proc_m12_execNm"]
byname = collections.defaultdict(list)
for ident, nm in names.items(): byname[nm].append(ident)
print("fin de simulation: t =", t)
for w in want:
    for ident in byname.get(w, []):
        print("%-40s %7d changements, de t=%s à t=%s" % (w, changes[ident], first.get(ident), last.get(ident)))
