(* Engendré par scripts/t8-asm-to-coq.py à partir de producer.json et producer.elf : ne pas éditer. *)
From Coq Require Import ZArith List Bool.
Require Import compcert.lib.Integers compcert.common.AST compcert.riscV.Asm.
Require Import t8.T8Validate t8.T8Sim t8.T8Link.
Import ListNotations.
Local Open Scope Z_scope.

Section Producer.
Variable Hp : Archi.ptr64 = false.

Definition img : list Z := [23; 65; 0; 0; 19; 1; 1; 0; 239; 0; 0; 1; 147; 8; 0; 0; 115; 0; 0; 0; 111; 240; 159; 255; 19; 15; 1; 0; 19; 1; 1; 255; 35; 32; 225; 1; 35; 34; 17; 0; 35; 36; 129; 0; 19; 4; 0; 0; 19; 5; 0; 0; 151; 5; 0; 0; 147; 133; 197; 6; 179; 134; 133; 0; 131; 197; 6; 0; 239; 0; 192; 2; 23; 6; 0; 0; 19; 6; 134; 5; 179; 7; 134; 0; 3; 199; 23; 0; 99; 6; 7; 0; 19; 4; 20; 0; 111; 0; 128; 0; 19; 4; 0; 0; 239; 0; 128; 2; 111; 240; 95; 252; 147; 8; 16; 0; 115; 0; 0; 0; 103; 128; 0; 0; 147; 5; 240; 255; 147; 8; 32; 0; 115; 0; 0; 0; 19; 133; 5; 0; 103; 128; 0; 0; 147; 8; 0; 0; 115; 0; 0; 0; 103; 128; 0; 0; 0; 0; 0; 0; 72; 101; 108; 108; 111; 32; 102; 114; 111; 109; 32; 67; 111; 109; 112; 67; 101; 114; 116; 10; 0; 0; 0; 0; 16; 0; 0; 0; 0; 0; 0; 0; 3; 122; 82; 0; 1; 124; 1; 1; 27; 13; 2; 0; 20; 0; 0; 0; 24; 0; 0; 0; 68; 255; 255; 255; 88; 0; 0; 0; 0; 72; 14; 16; 72; 129; 3; 0].
Definition base : Z := 8192.
Definition symtab : list (positive * Z) := [(1%positive, 8352); (2%positive, 8304); (3%positive, 8336)].
(* symboles : 1=msg, 2=sys_send, 3=sys_yield *)

Definition code_main : list instruction :=
  [ Pallocframe 16 (pofs Hp 0 eq_refl);
    Psw X1 X2 (Ofsimm (pofs Hp 4 eq_refl));
    Pcfi_rel_offset (Int.repr (4));
    Psw_a X8 X2 (Ofsimm (pofs Hp 8 eq_refl));
    Paddiw X8 X0 (Int.repr (0));
    Plabel 14%positive;
    Paddiw X10 X0 (Int.repr (0));
    Ploadsymbol X11 1%positive (pofs Hp 0 eq_refl);
    Paddw X13 (X X11) (X X8);
    Plbu X11 X13 (Ofsimm (pofs Hp 0 eq_refl));
    Pjal_s 2%positive signature_main;
    Ploadsymbol X12 1%positive (pofs Hp 0 eq_refl);
    Paddw X15 (X X12) (X X8);
    Plbu X14 X15 (Ofsimm (pofs Hp 1 eq_refl));
    Pbeqw (X X14) X0 4%positive;
    Paddiw X8 (X X8) (Int.repr (1));
    Pj_l 2%positive;
    Plabel 4%positive;
    Paddiw X8 X0 (Int.repr (0));
    Plabel 2%positive;
    Pjal_s 3%positive signature_main;
    Pj_l 14%positive ].
Definition addr_main : Z := 8216.
Theorem Producer_main_validated : validated img base symtab addr_main code_main.
Proof. apply validated_sound. vm_compute. reflexivity. Qed.
Theorem Producer_main_link_hyps : exists ls L, layout addr_main code_main = Some ls /\
  expand_code (mkenv (assoc symtab) (assoc ls)) addr_main code_main = Some L /\
  addr_main mod 4 = 0 /\ Z.of_nat (length code_main) < M32 /\ (forall i, 0 <= iaddr addr_main code_main i < M32).
Proof. apply link_ok_sound. vm_compute. reflexivity. Qed.
Theorem Producer_main_flips_rejected : forall kb, In kb (all_flips (addr_main - base) 88) ->
  ~ validated (flip img (fst kb) (snd kb)) base symtab addr_main code_main.
Proof. apply flips_rejected_sound. vm_compute. reflexivity. Qed.
Definition bytes_msg : list Z := [72; 101; 108; 108; 111; 32; 102; 114; 111; 109; 32; 67; 111; 109; 112; 67; 101; 114; 116; 10; 0].
Theorem Producer_msg_data : data_validated img base 8352 bytes_msg.
Proof. apply data_sound. vm_compute. reflexivity. Qed.
Theorem Producer_msg_data_flips : forallb (fun kb => negb (data_b (flip img (fst kb) (snd kb)) base 8352 bytes_msg)) (all_flips (8352 - base) 21) = true.
Proof. vm_compute. reflexivity. Qed.
End Producer.

