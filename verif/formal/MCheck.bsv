// Enveloppe Bluespec pour la vérification formelle de l'extension M (écart T3, patch kami/0005 ; scripts/formal-m.sh).
// Le corps de `m` est la branche `funct7 == 7'h1` de l'expression d'exécution imprimée par l'imprimeur Kami → Bluespec
// dans Proc.bsv (règle execNm ; x_4 et x_5 sont les deux opérandes, f3 le champ funct3 de l'instruction), reparenthésée
// mais aux mêmes sous-expressions : cas particuliers de l'ISA (division par zéro, dépassement) écrits par Kami, division
// et multiplication par les fonctions de MulDiv.bsv (bibliothèque de Kami, patchée en largeur n). Compilée par bsc comme
// mkTop.v, puis comparée par SymbiYosys à une référence Verilog écrite d'après l'ISA (verif/formal/m_props.v).
import MulDiv::*;

interface MCheck;
    method Bit#(32) m(Bit#(3) f3, Bit#(32) x_4, Bit#(32) x_5);
endinterface

(* synthesize *)
module mkMCheck (MCheck);
    method Bit#(32) m(Bit#(3) f3, Bit#(32) x_4, Bit#(32) x_5);
        Bit#(32) r =
            (f3 == 3'h0) ? multiply_unsigned(x_4, x_5) :
            (f3 == 3'h1) ? (multiply_unsigned((Bit#(64))'(signExtend(x_4)), (Bit#(64))'(signExtend(x_5))))[63:32] :
            (f3 == 3'h2) ? (multiply_unsigned((Bit#(64))'(signExtend(x_4)), (Bit#(64))'(zeroExtend(x_5))))[63:32] :
            (f3 == 3'h3) ? (multiply_unsigned((Bit#(64))'(zeroExtend(x_4)), (Bit#(64))'(zeroExtend(x_5))))[63:32] :
            (f3 == 3'h4) ? ((x_5 == 32'h0) ? ~32'h0 :
                            ((x_4 == {1'b1, 31'h0}) && (x_5 == ~32'h0)) ? x_4 : divide_signed(x_4, x_5)) :
            (f3 == 3'h5) ? ((x_5 == 32'h0) ? ~32'h0 : divide_unsigned(x_4, x_5)) :
            (f3 == 3'h6) ? ((x_5 == 32'h0) ? x_4 :
                            ((x_4 == {1'b1, 31'h0}) && (x_5 == ~32'h0)) ? 32'h0 : remainder_signed(x_4, x_5)) :
            (f3 == 3'h7) ? ((x_5 == 32'h0) ? x_4 : remainder_unsigned(x_4, x_5)) :
            32'h0;
        return r;
    endmethod
endmodule
