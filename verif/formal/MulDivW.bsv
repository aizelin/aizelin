// Enveloppe Bluespec, de largeur `N (option -D N=… de bsc), des fonctions de division et de reste de MulDiv.bsv (celles
// que le patch kami/0005 ramène de la largeur 2n à la largeur n). Compilée deux fois par scripts/formal-m.sh, avec le
// MulDiv.bsv patché et avec celui d'origine, puis les deux Verilog sont comparés pour toute entrée par
// verif/formal/muldiv_miter.v (tâches m_patch8, m_patch12 de verif/formal/m.sby) : le patch n'a pas changé la fonction.
import MulDiv::*;

interface MulDivW;
    method Bit#(`N) f(Bit#(2) sel, Bit#(`N) a, Bit#(`N) b);
endinterface

(* synthesize *)
module mkMulDivW (MulDivW);
    method Bit#(`N) f(Bit#(2) sel, Bit#(`N) a, Bit#(`N) b);
        return (sel == 2'd0) ? divide_unsigned(a, b) :
               (sel == 2'd1) ? divide_signed(a, b) :
               (sel == 2'd2) ? remainder_unsigned(a, b) :
                               remainder_signed(a, b);
    endmethod
endmodule
