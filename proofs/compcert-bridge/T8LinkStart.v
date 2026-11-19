(** * T8 (lot a1, EcallLink) : les octets des deux programmes dans l'image du noyau

    DÉMONTRÉ.  Les octets du binaire de [T8Producer] (resp. [T8Consumer]), chargés à [T8Producer.base] (resp.
    [T8Consumer.base]), sont ceux de la RAM de l'image [KImageHex.img_mem] aux mêmes adresses : la mémoire plate de départ de
    [T8Prod.s0] / [T8Cons.s0] et le premier état utilisateur de l'image portent le même code et le même rodata.

    NON FAIT : le reste de [Rm DomU s0 m0] (registres, [sp], [pc], octets de la pile) ; (b), (c), (d) de T8End.v. *)
From Coq Require Import ZArith List Lia Bool.
Require Import coqutil.Byte.
Require Import KImageHex.
Require Import t8.T8Producer t8.T8Consumer.
Import ListNotations.
Local Open Scope Z_scope.

Definition slice_at (a n : Z) : list Z :=
  List.map (fun b => byte.unsigned b) (List.firstn (Z.to_nat n) (List.skipn (Z.to_nat a) KImageHex.img_bytes)).

Theorem producer_in_image : slice_at T8Producer.base (Z.of_nat (length T8Producer.img)) = T8Producer.img.
Proof. vm_compute. reflexivity. Qed.

Theorem consumer_in_image : slice_at T8Consumer.base (Z.of_nat (length T8Consumer.img)) = T8Consumer.img.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions producer_in_image.
Print Assumptions consumer_in_image.