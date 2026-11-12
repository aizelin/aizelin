#!/usr/bin/env python3
"""T6 : lien mécanique system.v <-> sysMem (Kami), fabrication des fichiers vérifiés par scripts/formal-t6.sh.

Usage :
  formal-t6.py --fifo2 [--mute-fifo] FIFO2.v FIFO2_t6.v
  formal-t6.py --system [--ancienne-ram | --mute-dec | --mute-lane] system.v mkG_ns.v system_t6.v

`system.v` est le système composé (RAM de T13, CLINT, émetteur série), `mkG_ns.v` la fonction d'état suivant du
modèle Kami `sysMem` imprimé en Bluespec, compilé par bsc (scripts/t6-bsv-glue.py, t6-ns.py).

Le fichier produit contient le vrai `system.v`, avec : la RAM qui expose ses octets (f_mem), le cœur remplacé par
verif/formal/t6_top.v (deux FIFO2 et un processeur libre), et le miter `verif/formal/t6_link_props.v` instancié avec
trois copies chaînées de `mkG_ns` : à chaque cycle du matériel, les pas de Kami qui lui correspondent (retrait d'une
réponse par le cœur, relais d'une requête, dépôt d'une requête par le cœur, dans cet ordre) sont appliqués à l'état
du modèle, que le miter compare à l'état du matériel.
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
FDIR = os.path.join(HERE, "..", "verif", "formal")


def rd(p):
    return open(p, encoding="utf-8").read()


def wr(p, s):
    open(p, "w", encoding="utf-8", newline="\n").write(s)


def fifo2(args):
    mute = "--mute-fifo" in args
    src, dst = [a for a in args if not a.startswith("--")]
    s = rd(src)
    old = "             CLR);"
    assert s.count(old) == 1, "en-tête de FIFO2 introuvable"
    s = s.replace(old, "             CLR,\n             F_D1);")
    old = "   assign                 D_OUT = data0_reg ;"
    assert s.count(old) == 1
    s = s.replace(old, old + "\n   output [width - 1 : 0] F_D1;\n   assign F_D1 = data1_reg ;")
    if mute:
        old = "wire                   d0d1 = DEQ && ! full_reg ;"
        assert s.count(old) == 1, "motif d0d1 de FIFO2 introuvable"
        s = s.replace(old, "wire                   d0d1 = 1'b0 ;")
    wr(dst, s)
    print(f"{dst} : FIFO2 avec F_D1" + (" ; deuxième place figée (mutant)" if mute else ""))


def state_regs(ns):
    """(nom, largeur) des registres d'état de mkG_ns.v, dans l'ordre des ports s_*."""
    regs = []
    for m in re.finditer(r"^  input (\[(\d+):0\] )?s_(\w+);$", ns, re.M):
        regs.append((m.group(3), int(m.group(2)) + 1 if m.group(2) else 1))
    assert len(regs) == 11, regs
    return regs


def system(args):
    mutants = [a for a in args if a in ("--ancienne-ram", "--mute-dec", "--mute-lane")]
    src, nsf, dst = [a for a in args if not a.startswith("--")]
    s = rd(src)
    ns = rd(nsf)
    regs = state_regs(ns)
    # contenu initial de la RAM quelconque
    s2 = re.sub(r"  initial begin\n(?:    \$readmemh\([^\n]*\n)+  end\n", "", s)
    assert s2 != s, "bloc $readmemh introuvable"
    s = s2
    if "--ancienne-ram" in mutants:
        for i in range(4):
            new = f"if (write_byte_enable[2'd{i} - rq_align]) begin"
            assert s.count(new) == 1, f"motif de la voie {i} introuvable"
            s = s.replace(new, f"if (write_byte_enable[{i}]) begin")
    if "--mute-dec" in mutants:
        # le registre de chip select du SPI n'est plus reconnu comme périphérique : requête sans réponse
        old = " || mem_rq_addr == 32'h10024018 || mem_rq_addr == 32'h10024048"
        assert s.count(old) == 1, "motif de la liste des registres introuvable"
        s = s.replace(old, " || mem_rq_addr == 32'h10024048")
    if "--mute-lane" in mutants:
        # la lecture de la RAM aligne mal une voie (rotation d'un octet de trop pour l'alignement 2)
        old = "2'h2: read = {read_[1], read_[0], read_[3], read_[2]};"
        assert s.count(old) == 1, "motif de la rotation de lecture introuvable"
        s = s.replace(old, "2'h2: read = {read_[0], read_[1], read_[3], read_[2]};")

    # RAM : expose ses octets (octet d'adresse a = voie a mod 4, rangée a / 4)
    old = "  output reg [31:0] read\n);"
    assert s.count(old) == 1, "en-tête de ram introuvable"
    s = s.replace(old, "  output reg [31:0] read,\n  output wire [8*4*(1<<LGSZW)-1:0] f_mem\n);")
    old = "  wire [1:0] rq_align = addr[1:0];"
    assert s.count(old) == 1
    gen = """  generate genvar fm; for (fm=0; fm<SZW; fm=fm+1) begin : f_mem_g
    assign f_mem[8*(4*fm+0) +: 8] = byte0[fm];
    assign f_mem[8*(4*fm+1) +: 8] = byte1[fm];
    assign f_mem[8*(4*fm+2) +: 8] = byte2[fm];
    assign f_mem[8*(4*fm+3) +: 8] = byte3[fm];
  end endgenerate
"""
    s = s.replace(old, gen + old)
    # système : cœur t6_top, RAM avec f_mem
    old = "              .RDY_send_rs_put(rdy_send_rs_put)\n            );"
    assert s.count(old) == 1, "instance de mkTop introuvable"
    s = s.replace(old, "              .RDY_send_rs_put(rdy_send_rs_put),\n"
                       "              .f_enq(t6_f_enq), .f_enq_d(t6_f_enq_d), .f_deq(t6_f_deq),\n"
                       "              .f_rq_ne(t6_f_rq_ne), .f_rq_nf(t6_f_rq_nf), .f_rq0(t6_f_rq0), .f_rq1(t6_f_rq1),\n"
                       "              .f_rs_ne(t6_f_rs_ne), .f_rs_nf(t6_f_rs_nf), .f_rs0(t6_f_rs0), .f_rs1(t6_f_rs1)\n            );")
    old = "    .rs_en(ram_rs_en),\n    .read(ram_read)\n  );"
    assert s.count(old) == 1, "instance de ram introuvable"
    s = s.replace(old, "    .rs_en(ram_rs_en),\n    .read(ram_read),\n    .f_mem(t6_f_mem)\n  );")
    old = "  wire [31:0] ram_read;"
    assert s.count(old) == 1
    s = s.replace(old, old + """
  wire t6_f_enq, t6_f_deq, t6_f_rq_ne, t6_f_rq_nf, t6_f_rs_ne, t6_f_rs_nf;
  wire [68:0] t6_f_enq_d, t6_f_rq0, t6_f_rq1;
  wire [31:0] t6_f_rs0, t6_f_rs1;
  wire [8*4*(1<<LGSZW)-1:0] t6_f_mem;""")

    # miter : trois copies chaînées de mkG_ns
    sregs = [(n, w) for n, w in regs if n != "m3_mem"]
    memw = dict(regs)["m3_mem"]

    def decl(prefix):
        return "".join(f"  wire [{w-1}:0] {prefix}{n};\n" for n, w in sregs) + f"  wire [{memw-1}:0] {prefix}m3_mem;\n"

    def inst(name, ens, enq_d, mmio, s_prefix, n_prefix, init=False):
        c = [".CLK(1'b0)", ".RST_N(1'b1)", f".enq_rq_x_0({enq_d})", f".EN_enq_rq({ens['enq']})",
             f".EN_deq_rs({ens['deq']})", f".EN_relayLd({ens['ld']})", f".EN_relaySt({ens['st']})",
             f".mmio_ret_r({mmio})"]
        for n, w in sregs:
            c.append(f".s_{n}({s_prefix}{n})")
            c.append(f".n_{n}({n_prefix}{n})")
            if init:
                c.append(f".i_{n}(t6_i_{n})")
        c.append(f".s_m3_mem(t6_g_mem)")
        c.append(f".n_m3_mem({n_prefix}m3_mem)")
        outs = {"A": [".RDY_deq_rs(t6_a_rdy_deq)", ".deq_rs(t6_a_deq)"],
                "B": [".RDY_relayLd(t6_b_rdy_ld)", ".RDY_relaySt(t6_b_rdy_st)", ".mmio_arg(t6_b_mmio_arg)",
                      ".mmio_en(t6_b_mmio_en)"],
                "C": [".RDY_enq_rq(t6_c_rdy_enq)"]}[name]
        c += outs
        return f"  mkG_ns t6_copy{name}(\n    " + ",\n    ".join(c) + ");\n"

    pre = ["  // ---- T6 : lien system.v <-> sysMem (scripts/formal-t6.py) ----",
           "  // état du modèle Kami (registres de mkG, hors mémoire : celle-ci est celle de la RAM)"]
    pre += [f"  reg [{w-1}:0] t6_g_{n};\n  wire [{w-1}:0] t6_i_{n};" for n, w in sregs]
    pre.append("  wire [%d:0] t6_g_mem = t6_f_mem;" % (memw - 1))
    pre.append(decl("t6_a_") + decl("t6_b_") + decl("t6_c_"))
    pre.append("  wire t6_a_rdy_deq, t6_b_rdy_ld, t6_b_rdy_st, t6_b_mmio_en, t6_c_rdy_enq;")
    pre.append("  wire [31:0] t6_a_deq;\n  wire [68:0] t6_b_mmio_arg;")
    gs = lambda p: {n: f"{p}{n}" for n, w in sregs}
    pre.append("  wire t6_e_deq = t6_f_deq;\n  wire t6_e_rel = en_obtain_rq_get;\n  wire t6_e_enq = t6_f_enq;")
    pre.append("  wire t6_op = obtain_rq_get[36];")
    pre.append(inst("A", {"enq": "1'b0", "deq": "t6_e_deq", "ld": "1'b0", "st": "1'b0"}, "69'b0", "32'b0", "t6_g_", "t6_a_", init=True))
    pre.append(inst("B", {"enq": "1'b0", "deq": "1'b0", "ld": "t6_e_rel && !t6_op", "st": "t6_e_rel && t6_op"}, "69'b0",
                    "instant_rs", "t6_a_", "t6_b_"))
    pre.append(inst("C", {"enq": "t6_e_enq", "deq": "1'b0", "ld": "1'b0", "st": "1'b0"}, "t6_f_enq_d", "32'b0", "t6_b_", "t6_c_"))
    # état du modèle : remise à zéro de Kami, puis pas chaînés
    upd = "  always @(posedge clk) begin\n    if (!resetn) begin\n"
    upd += "".join(f"      t6_g_{n} <= t6_i_{n};\n" for n, w in sregs)
    upd += "    end else begin\n"
    upd += "".join(f"      t6_g_{n} <= t6_c_{n};\n" for n, w in sregs)
    upd += "    end\n  end\n"
    pre.append(upd)
    props = rd(os.path.join(FDIR, "t6_link_props.v"))
    props = props.replace("@MEMW@", str(memw)).replace("@LGSZW_MINUS_BYTES@", "")
    pre.append(props)
    block = "\n".join(pre) + "\n"
    m = re.search(r"^module system\b", s, re.M)
    e = s.index("\nendmodule", m.start())
    # le bloc de simulation `ifndef SYNTHESIS ... endif` reste en place : on insère avant lui
    s = s[:e] + "\n`ifdef FORMAL\n" + block + "`endif\n" + s[e:]
    if "`default_nettype none" not in s:
        s = "`default_nettype none\n" + s
    wr(dst, s)
    print(f"{dst} : miter T6 inséré dans system" + (f" ; mutants {mutants}" if mutants else ""))


def main():
    args = sys.argv[1:]
    if "--fifo2" in args:
        return fifo2([a for a in args if a != "--fifo2"])
    if "--system" in args:
        return system([a for a in args if a != "--system"])
    sys.exit(__doc__)


if __name__ == "__main__":
    main()
