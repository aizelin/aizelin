// Le banc RegFile de la bibliothèque de bsc (mémoire d'instructions de mkBramInst, T3) est une mémoire de mots : une
// lecture à l'adresse J rend le dernier mot écrit en J, quelle que soit la suite des écritures ailleurs, sur les cinq
// ports de lecture (lecture combinatoire, écriture au front d'horloge). J est une constante quelconque, le modèle un
// seul mot (jamais une copie de la mémoire) ; le contenu initial n'est pas supposé (BSV_NO_INITIAL_BLOCKS) : rien
// n'est affirmé avant la première écriture en J. Ce fichier est inséré dans le module RegFile (avant son `endmodule`)
// par scripts/formal-regfile.sh, pour que l'invariant « modèle = arr[J] » nomme le tableau.
(* anyconst *) wire [addr_width-1:0] J;
reg [data_width-1:0] m = 0;
reg known = 1'b0;
always @(posedge CLK) if (WE && ADDR_IN == J) begin m <= D_IN; known <= 1'b1; end
always @* if (known) begin
  assert (arr[J] == m);
  if (ADDR_1 == J) assert (D_OUT_1 == m);
  if (ADDR_2 == J) assert (D_OUT_2 == m);
  if (ADDR_3 == J) assert (D_OUT_3 == m);
  if (ADDR_4 == J) assert (D_OUT_4 == m);
  if (ADDR_5 == J) assert (D_OUT_5 == m);
end
