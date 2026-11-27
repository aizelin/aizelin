#!/usr/bin/env python3
"""Projet 11 (H), côté system.v : le minutage des réponses ne dépend que de l'adresse.

Usage : formal-tc-sys.py [--no-addr | --no-clint] <system.v composé (fix-system-ram.py)> <tc_sys.v>

Deux copies de `system` (le vrai texte de system.v, avec RAM, CLINT, émetteur série et SPI), dont on retire seulement
l'instance de `mkTop` : la requête du cœur (69 bits), `RDY_obtain_rq_get` et `RDY_send_rs_put` deviennent des entrées du
module. Dans le miter, les deux copies reçoivent les mêmes entrées de contrôle (adresse, sens, masque d'octets, validité,
`spi_miso`) et des DONNÉES écrites différentes ; les contenus de RAM initiaux sont libres et propres à chaque copie.
Contrat de fuite côté système : une écriture dans un registre du CLINT porte la même donnée dans les deux copies
(`mtimecmp` et `mtime` décident de l'interruption, donc du minutage du cœur). Assertions : à chaque cycle, mêmes réponses
(`ram_rs_en || instant_rs_en`), même `mtip`, et même état de contrôle (resetn, réponse RAM en route, `mtime`, `mtimecmp`,
compteurs de l'UART et du SPI, `cnt`) : relation inductive, preuve par induction de profondeur 2.
Contre-épreuves : --no-addr (l'adresse de la requête est propre à chaque copie : RAM contre MMIO change la latence),
--no-clint (la donnée écrite dans `mtimecmp` n'est plus contrainte : le minutage de l'interruption change).
"""
import re
import sys

args = [a for a in sys.argv[1:] if not a.startswith("--")]
no_addr = "--no-addr" in sys.argv
no_clint = "--no-clint" in sys.argv
src, dst = args
s = open(src, encoding="utf-8").read()


def sub1(old, new, text):
    assert text.count(old) == 1, "motif introuvable ou multiple : " + old
    return text.replace(old, new)


# contenu initial de la RAM quelconque
s2 = re.sub(r"  initial begin\n(?:    \$readmemh\([^\n]*\n)+  end\n", "", s)
assert s2 != s, "bloc $readmemh introuvable"
s = s2
# états de contrôle exposés par le CLINT et l'émetteur série (relation inductive)
s = sub1("  output wire        mtip\n);", "  output wire        mtip,\n  output wire [127:0] dbg\n);", s)
s = sub1("  assign mtip = (mtime >= mtimecmp);", "  assign mtip = (mtime >= mtimecmp);\n  assign dbg = {mtime, mtimecmp};", s)
s = sub1("  output reg        tx = 1'b1\n);", "  output reg        tx = 1'b1,\n  output wire [19:0] dbg\n);", s)
s = sub1("  reg [15:0] c  = 16'd0;", "  reg [15:0] c  = 16'd0;\n  assign dbg = {n, c};", s)
# system -> system_tc : le cœur devient une entrée
i = s.index("module system(")
j = s.index("endmodule", i)
body = s[i:j]
body = sub1("module system(", "module system_tc(\n  input wire [68:0] tc_rq,\n  input wire tc_rdy_rq,\n  input wire tc_rdy_rs,\n"
            "  output wire tc_rs_en,\n  output wire tc_mtip,\n  output wire [163:0] tc_dbg,", body)
body = sub1("  wire [68:0] obtain_rq_get;", "  wire [68:0] obtain_rq_get = tc_rq;", body)
body = sub1("  wire rdy_obtain_rq_get;", "  wire rdy_obtain_rq_get = tc_rdy_rq;", body)
body = sub1("  wire rdy_send_rs_put;", "  wire rdy_send_rs_put = tc_rdy_rs;", body)
m = re.search(r"  mkTop mkTop\(.*?\n            \);\n", body, re.S)
assert m, "instance de mkTop introuvable"
body = body[:m.start()] + body[m.end():]
body = sub1("  wire clint_hit, clint_mtip;", "  wire clint_hit, clint_mtip;\n  wire [127:0] clint_dbg;\n  wire [19:0] uart_dbg;", body)
body = sub1(".mtip(clint_mtip));", ".mtip(clint_mtip), .dbg(clint_dbg));", body)
body = sub1(".tx(uart_tx));", ".tx(uart_tx), .dbg(uart_dbg));", body)
body += ("  assign tc_rs_en = ram_rs_en || instant_rs_en;\n  assign tc_mtip = clint_mtip;\n"
         "  assign tc_dbg = {resetn, ram_rs_en, clint_dbg, uart_dbg, spi_tx_remaining, spi_clk, cnt, 3'b0};\n")
# 1 + 1 + 128 + 20 + 4 + 1 + 6 + 3 = 164
s = s[:i] + body + s[j:]
s += """
module tc_sys_miter(
  input wire clk,
  input wire spi_miso,
  input wire [36:0] rq_hi_a,
  input wire [36:0] rq_hi_b,
  input wire [31:0] rq_data_a,
  input wire [31:0] rq_data_b,
  input wire rdy_rq,
  input wire rdy_rs
);
  wire rs_a, rs_b, mtip_a, mtip_b;
  wire [163:0] dbg_a, dbg_b;
  wire [7:0] led_a, led_b;
  wire spi_clk_a, spi_clk_b, spi_mosi_a, spi_mosi_b, spi_csn_a, spi_csn_b, lb_a, lb_b, utx_a, utx_b;
  wire [36:0] hi_b = %s;
  system_tc a(.tc_rq({rq_hi_a, rq_data_a}), .tc_rdy_rq(rdy_rq), .tc_rdy_rs(rdy_rs), .tc_rs_en(rs_a), .tc_mtip(mtip_a), .tc_dbg(dbg_a),
              .clk(clk), .spi_miso(spi_miso), .led(led_a), .spi_clk(spi_clk_a), .spi_mosi(spi_mosi_a), .spi_csn(spi_csn_a),
              .lightbulb(lb_a), .uart_tx(utx_a));
  system_tc b(.tc_rq({hi_b, rq_data_b}), .tc_rdy_rq(rdy_rq), .tc_rdy_rs(rdy_rs), .tc_rs_en(rs_b), .tc_mtip(mtip_b), .tc_dbg(dbg_b),
              .clk(clk), .spi_miso(spi_miso), .led(led_b), .spi_clk(spi_clk_b), .spi_mosi(spi_mosi_b), .spi_csn(spi_csn_b),
              .lightbulb(lb_b), .uart_tx(utx_b));
  // requête vers un registre du CLINT (adresse = rq_hi[36:5], écriture = rq_hi[4])
  wire [31:0] ad = rq_hi_a[36:5];
  wire cl = (ad == 32'h02004000 || ad == 32'h02004004 || ad == 32'h0200BFF8 || ad == 32'h0200BFFC);
  always @(*) begin
%s  end
  always @(*) begin
    assert (rs_a == rs_b);
    assert (mtip_a == mtip_b);
    assert (dbg_a == dbg_b);
  end
  // non-vacuité : réponse de RAM, réponse instantanée, avec données écrites différentes, et interruption posée
  wire wr = rq_hi_a[4];
  always @(*) begin
    cover (rdy_rq && wr && rq_data_a != rq_data_b && ad < 32'h8000 && rs_a);
    cover (rdy_rq && wr && rq_data_a != rq_data_b && ad == 32'h1001200c && rs_a);
    cover (rdy_rq && wr && ad == 32'h02004000 && rq_data_a == 32'd0 && rq_data_a == rq_data_b);
    cover (mtip_a && rs_a);
  end
endmodule
""" % ("rq_hi_b" if no_addr else "rq_hi_a",
       ("" if no_clint else "    assume (!(rdy_rq && cl && rq_hi_a[4]) || rq_data_a == rq_data_b);\n")
       + ("" if no_addr else "")
       )
open(dst, "w", encoding="utf-8", newline="\n").write(s)
print("%s : deux copies de system.v sans mkTop%s" % (dst, " (adresse libre)" if no_addr else " (CLINT libre)" if no_clint else ""))
