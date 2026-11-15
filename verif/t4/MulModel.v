(* T4 : le modèle de MULT18X18D (eqy/mult18x18d-model.v) égale la référence écrite dans verif/t4/ref_blocs.v
   (MULT18X18D_REF), pour toutes les entrées et les quatre combinaisons de signes.

   Les deux modules sont traduits à la main en entiers :
     a, b dans [0, 2^18) ; x, y = bit 17 de a, b ; sa, sb = SIGNEDA, SIGNEDB (0 ou 1) ;
     modèle   : ea = a + sa*x*(2^36 - 2^18)   (extension de signe sur 36 bits)
                P = (ea * eb) mod 2^36
     référence: P = (a*b - sa*x*2^18*b - sb*y*2^18*a) mod 2^36
   Ce que ce fichier ne couvre pas : la traduction du Verilog en ces équations (relue à la main, recoupée par les
   vecteurs de scripts/t4-blocs.sh), et la correspondance avec la puce. *)
From Stdlib Require Import ZArith.
Open Scope Z_scope.

Definition M := 2 ^ 36.
Definition N := 2 ^ 18.

Definition model (a b x y sa sb : Z) : Z :=
  ((a + sa * x * (M - N)) * (b + sb * y * (M - N))) mod M.

Definition refer (a b x y sa sb : Z) : Z :=
  (a * b - sa * x * N * b - sb * y * N * a) mod M.

Theorem model_eq_ref : forall a b x y sa sb : Z, model a b x y sa sb = refer a b x y sa sb.
Proof.
  intros. unfold model, refer, M, N.
  assert (E : (a + sa * x * (2 ^ 36 - 2 ^ 18)) * (b + sb * y * (2 ^ 36 - 2 ^ 18)) =
              (a * b - sa * x * 2 ^ 18 * b - sb * y * 2 ^ 18 * a)
              + (a * sb * y + b * sa * x + sa * x * sb * y * (2 ^ 36 - 2 * 2 ^ 18 + 1)) * 2 ^ 36).
  { ring. }
  rewrite E. apply Z.mod_add; discriminate.
Qed.

(* sur des entrées de bits (x et y valent 0 ou 1) : c'est le cas du circuit, mais le théorème ci-dessus n'en a pas besoin *)
Print Assumptions model_eq_ref.
