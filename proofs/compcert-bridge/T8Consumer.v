(* Engendré par scripts/t8-asm-to-coq.py à partir de consumer-relais.json et consumer-relais.elf : ne pas éditer. *)
From Coq Require Import ZArith List Bool.
Require Import compcert.lib.Integers compcert.common.AST compcert.riscV.Asm.
Require Import t8.T8Validate t8.T8Sim t8.T8Link.
Import ListNotations.
Local Open Scope Z_scope.

Section Consumer.
Variable Hp : Archi.ptr64 = false.

Definition img : list Z := [23; 81; 0; 0; 19; 1; 1; 0; 239; 0; 0; 1; 147; 8; 0; 0; 115; 0; 0; 0; 111; 240; 159; 255; 19; 15; 1; 0; 19; 1; 1; 255; 35; 32; 225; 1; 35; 34; 17; 0; 19; 5; 16; 0; 239; 0; 0; 3; 147; 15; 240; 255; 99; 10; 245; 1; 183; 37; 1; 16; 147; 133; 197; 0; 19; 22; 5; 1; 35; 160; 197; 0; 239; 0; 128; 2; 111; 240; 223; 253; 147; 8; 16; 0; 115; 0; 0; 0; 103; 128; 0; 0; 147; 5; 240; 255; 147; 8; 32; 0; 115; 0; 0; 0; 19; 133; 5; 0; 103; 128; 0; 0; 147; 8; 0; 0; 115; 0; 0; 0; 103; 128; 0; 0; 16; 0; 0; 0; 0; 0; 0; 0; 3; 122; 82; 0; 1; 124; 1; 1; 27; 13; 2; 0; 20; 0; 0; 0; 24; 0; 0; 0; 128; 255; 255; 255; 56; 0; 0; 0; 0; 72; 14; 16; 72; 129; 3; 0].
Definition base : Z := 12288.
Definition symtab : list (positive * Z) := [(1%positive, 12380); (2%positive, 12400)].
(* symboles : 1=sys_recv, 2=sys_yield *)

Definition code_main : list instruction :=
  [ Pallocframe 16 (pofs Hp 0 eq_refl);
    Psw X1 X2 (Ofsimm (pofs Hp 4 eq_refl));
    Pcfi_rel_offset (Int.repr (4));
    Plabel 9%positive;
    Paddiw X10 X0 (Int.repr (1));
    Pjal_s 1%positive signature_main;
    Paddiw X31 X0 (Int.repr (-1));
    Pbeqw (X X10) (X X31) 2%positive;
    Pluiw X11 (Int.repr (65554));
    Paddiw X11 (X X11) (Int.repr (12));
    Pslliw X12 (X X10) (Int.repr (16));
    Psw X12 X11 (Ofsimm (pofs Hp 0 eq_refl));
    Plabel 2%positive;
    Pjal_s 2%positive signature_main;
    Pj_l 9%positive ].
Definition addr_main : Z := 12312.
Theorem Consumer_main_validated : validated img base symtab addr_main code_main.
Proof. apply validated_sound. vm_compute. reflexivity. Qed.
Theorem Consumer_main_link_hyps : exists ls L, layout addr_main code_main = Some ls /\
  expand_code (mkenv (assoc symtab) (assoc ls)) addr_main code_main = Some L /\
  addr_main mod 4 = 0 /\ Z.of_nat (length code_main) < M32 /\ (forall i, 0 <= iaddr addr_main code_main i < M32).
Proof. apply link_ok_sound. vm_compute. reflexivity. Qed.
Theorem Consumer_main_flips_rejected : forall kb, In kb (all_flips (addr_main - base) 56) ->
  ~ validated (flip img (fst kb) (snd kb)) base symtab addr_main code_main.
Proof. apply flips_rejected_sound. vm_compute. reflexivity. Qed.
End Consumer.

