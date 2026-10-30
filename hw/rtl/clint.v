// CLINT minimal (J3b/A3.2) : le compteur `mtime` (64 bits) et le comparateur `mtimecmp` (64 bits)
// de la carte RISC-V SiFive, en MMIO, et le fil `mtip` = (mtime >= mtimecmp) qui alimente le coeur.
//
// Ce module est du Verilog écrit à la main, HORS des modules Kami : aucun théorème de Coq ne le concerne
// (écart T6 de docs/tcb.md) ; il est vérifié formellement contre la spécification ci-dessous par SymbiYosys
// (scripts/formal-system.sh, verif/formal/clint_props.v, docs/t6-system-formel.md). La plateforme privilégiée traite le fil comme un ORACLE : elle ne
// suppose rien sur le rapport entre `mtime`, `mtimecmp` et `mtip`.
//
// Cartographie (adresses du CLINT de SiFive, accès par mots de 32 bits) :
//   0x02004000 mtimecmp (bits 31:0)    0x02004004 mtimecmp (bits 63:32)
//   0x0200BFF8 mtime    (bits 31:0)    0x0200BFFC mtime    (bits 63:32)
// `mtimecmp` vaut tout à un au démarrage (pas d'interruption). `mtime` compte un tick par cycle
// d'horloge. Les écritures de moitié basse et haute sont indépendantes, comme sur le matériel réel :
// pour changer `mtimecmp` sans interruption parasite, le logiciel écrit d'abord la moitié haute à
// tout un, puis la basse, puis la haute.
module clint (
  input  wire        clk,
  input  wire        resetn,
  input  wire        en,        // une requête mémoire est présentée
  input  wire        iswrite,
  input  wire [31:0] addr,
  input  wire [31:0] wdata,
  output wire        hit,       // l'adresse est celle d'un registre du CLINT
  output wire [31:0] rdata,
  output wire        mtip
);
  reg [63:0] mtime    = 64'h0;
  reg [63:0] mtimecmp = 64'hFFFFFFFFFFFFFFFF;

  wire sel_cmp_lo = (addr == 32'h02004000);
  wire sel_cmp_hi = (addr == 32'h02004004);
  wire sel_time_lo = (addr == 32'h0200BFF8);
  wire sel_time_hi = (addr == 32'h0200BFFC);

  assign hit = en && (sel_cmp_lo || sel_cmp_hi || sel_time_lo || sel_time_hi);
  assign rdata = sel_cmp_lo  ? mtimecmp[31:0]
               : sel_cmp_hi  ? mtimecmp[63:32]
               : sel_time_lo ? mtime[31:0]
               : sel_time_hi ? mtime[63:32]
               : 32'h0;
  assign mtip = (mtime >= mtimecmp);

  wire wr = hit && iswrite;
  always @(posedge clk) begin
    if (!resetn) begin
      mtime    <= 64'h0;
      mtimecmp <= 64'hFFFFFFFFFFFFFFFF;
    end else begin
      // une écriture de `mtime` l'emporte sur l'incrément de ce cycle
      if (wr && sel_time_lo)      mtime <= {mtime[63:32], wdata};
      else if (wr && sel_time_hi) mtime <= {wdata, mtime[31:0]};
      else                        mtime <= mtime + 64'h1;
      if (wr && sel_cmp_lo) mtimecmp[31:0]  <= wdata;
      if (wr && sel_cmp_hi) mtimecmp[63:32] <= wdata;
    end
  end
endmodule
