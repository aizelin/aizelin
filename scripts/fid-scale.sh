#!/bin/bash
# T3 fidélité, mesure d'échelle : miter d'une règle avec une mémoire programme de 2^N mots (N < 14), en réécrivant
# les largeurs de la référence Kami (ref/) et de mkTop_ns.v/bram_ns.v (ns/) de $FID (IADDR=14) vers $FID_N.
#   Usage : N=10 [ENGINE=...] [T=1200] scripts/fid-scale.sh <règle>
# Largeurs réécrites : 14 -> N (adresses), 16/[15:2] -> N+2 / [N+1:2] (pc), 46/47/[45:32] -> 32+N/33+N/[31+N:32]
# (paquet {valide, adresse, donnée}), 524287/524256/524288 -> 32*2^N-1/-32/32*2^N (tableau bram_pgm).
r=$1; N=${N:?N}
ROOT=$(cd "$(dirname "$0")/.." && pwd)
FID=${FID:-$HOME/fid-dev}; FN=$HOME/fid-n$N
rm -rf "$FN"; mkdir -p "$FN/ref" "$FN/ns"
python3 - "$FID" "$FN" "$N" "$r" <<'PY'
import re, sys, shutil
fid, fn, N, r = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
W = 32 * 2 ** N
def tr(s, ns):
    s = s.replace("524287", str(W - 1)).replace("524256", str(W - 32)).replace("524288", str(W))
    s = re.sub(r"\[13 *: *0\]", "[%d:0]" % (N - 1), s)
    s = s.replace("{ 16'h0, proc_m10_pinitRqOfs, 39'h0 }", "{ %d'h0, proc_m10_pinitRqOfs, 39'h0 }" % (30 - N))
    s = s.replace("14'h", "%d'h" % N)
    s = re.sub(r"\[15:2\]", "[%d:2]" % (N + 1), s)
    if not ns:
        s = re.sub(r"\[15:0\]", "[%d:0]" % (N + 1), s)
        s = re.sub(r"\[46:0\]", "[%d:0]" % (32 + N), s)
        s = re.sub(r"\[46:46\]", "[%d:%d]" % (32 + N, 32 + N), s)
        s = re.sub(r"\[45:32\]", "[%d:32]" % (31 + N), s)
        s = re.sub(r"wire \[15:0\]", "wire [%d:0]" % (N + 1), s)
    return s
for f, d, ns in ((f"ref/fid_{r}.v", "ref", False), ("ns/mkTop_ns.v", "ns", True), ("ns/bram_ns.v", "ns", True)):
    t = tr(open(f"{fid}/{f}").read(), ns)
    open(f"{fn}/{f}", "w").write(t)
shutil.copy(f"{fid}/ns/fifo2_ns.v", f"{fn}/ns/")
PY
cp "$FID/ns/fifo2_ns.v" "$FN/ns/"
FID=$FN OUTD=$FN bash "$ROOT/scripts/fid-miter.sh" "$r"
