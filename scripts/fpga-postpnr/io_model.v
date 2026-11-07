// Modèles des plots d'entrée-sortie de la netlist placée-routée.  Le TRELLIS_IO de Yosys 0.33 déclare B en inout et le
// pilote toujours (assign B = T ? 1'bz : I), ce qui revient à écrire une entrée du sommet ; ici un plot d'entrée
// (DIR = INPUT) lit B, un plot de sortie (DIR = OUTPUT) écrit B.  Hypothèse : aucun plot bidirectionnel (vérifié par le script).
module TRELLIS_IO_IN #(parameter DIR = "INPUT") (input B, output O);
  assign O = B;
endmodule
module TRELLIS_IO_OUT #(parameter DIR = "OUTPUT") (output B, input I);
  assign B = I;
endmodule
// Tampon d'horloge globale : l'instance ne connecte pas CE (activé par défaut dans le silicium, hypothèse à confirmer).
module DCCA (input CLKI, output CLKO);
  assign CLKO = CLKI;
endmodule
