(** * J7 : le code machine des deux programmes utilisateur.

    [prod_prog] (à partir de 0x2000) et [cons_prog] (à partir de 0x3000) sont les instructions du
    producteur et du consommateur compilés par CompCert (sw/user/, scripts/build-user.sh) puis liés.
    [prod_words] / [cons_words] sont les mots du binaire ; [prod_encodes] / [cons_encodes] montrent que
    [encode] redonne exactement ces mots ; [scripts/check-progs.sh] compare les mots Coq au binaire produit
    par la chaîne (Verilog de la démo).  Le producteur lit ensuite l'octet [msg] en 0x20a0
    (« Hello from CompCert\n », terminé par 0). *)

From Coq Require Import ZArith List Lia.
Require Import riscv.Spec.Decode.
Require Import riscv.Utility.Encode.
Import ListNotations.

Local Open Scope Z_scope.

(** Étiquettes : sys_send, sys_recv, sys_yield sont des fonctions de 3 ou 6 instructions qui font un [ecall]. *)
Definition prod_prog : list Instruction :=
  [ IInstruction (Auipc 2 16384); IInstruction (Addi 2 2 0); IInstruction (Jal 1 16);              (* 2000 _start *)
    IInstruction (Addi 17 0 0); CSRInstruction Ecall; IInstruction (Jal 0 (-8));                  (* 200c _halt *)
    IInstruction (Addi 30 2 0); IInstruction (Addi 2 2 (-16));                                    (* 2018 main *)
    IInstruction (Sw 2 30 0); IInstruction (Sw 2 1 4); IInstruction (Sw 2 8 8);
    IInstruction (Addi 8 0 0);                                                                    (* 202c *)
    IInstruction (Addi 10 0 0); IInstruction (Auipc 11 0); IInstruction (Addi 11 11 108);        (* 2030 .L100 *)
    IInstruction (Add 13 11 8); IInstruction (Lbu 11 13 0); IInstruction (Jal 1 44);             (* 203c *)
    IInstruction (Auipc 12 0); IInstruction (Addi 12 12 88); IInstruction (Add 15 12 8);         (* 2048 *)
    IInstruction (Lbu 14 15 1); IInstruction (Beq 14 0 12);                                       (* 2054 *)
    IInstruction (Addi 8 8 1); IInstruction (Jal 0 8);                                            (* 205c *)
    IInstruction (Addi 8 0 0);                                                                    (* 2064 .L101 *)
    IInstruction (Jal 1 40); IInstruction (Jal 0 (-60));                                          (* 2068 .L102 *)
    IInstruction (Addi 17 0 1); CSRInstruction Ecall; IInstruction (Jalr 0 1 0);                  (* 2070 sys_send *)
    IInstruction (Addi 11 0 (-1)); IInstruction (Addi 17 0 2); CSRInstruction Ecall;             (* 207c sys_recv *)
    IInstruction (Addi 10 11 0); IInstruction (Jalr 0 1 0);
    IInstruction (Addi 17 0 0); CSRInstruction Ecall; IInstruction (Jalr 0 1 0) ].                (* 2090 sys_yield *)

Definition prod_words : list Z :=
  [0x00004117; 0x00010113; 0x010000ef; 0x00000893; 0x00000073; 0xff9ff06f; 0x00010f13; 0xff010113;
   0x01e12023; 0x00112223; 0x00812423; 0x00000413; 0x00000513; 0x00000597; 0x06c58593; 0x008586b3;
   0x0006c583; 0x02c000ef; 0x00000617; 0x05860613; 0x008607b3; 0x0017c703; 0x00070663; 0x00140413;
   0x0080006f; 0x00000413; 0x028000ef; 0xfc5ff06f; 0x00100893; 0x00000073; 0x00008067; 0xfff00593;
   0x00200893; 0x00000073; 0x00058513; 0x00008067; 0x00000893; 0x00000073; 0x00008067].

Lemma prod_encodes : map encode prod_prog = prod_words.
Proof. vm_compute. reflexivity. Qed.

Definition cons_prog : list Instruction :=
  [ IInstruction (Auipc 2 20480); IInstruction (Addi 2 2 0); IInstruction (Jal 1 16);              (* 3000 _start *)
    IInstruction (Addi 17 0 0); CSRInstruction Ecall; IInstruction (Jal 0 (-8));                  (* 300c _halt *)
    IInstruction (Addi 30 2 0); IInstruction (Addi 2 2 (-16));                                    (* 3018 main *)
    IInstruction (Sw 2 30 0); IInstruction (Sw 2 1 4);
    IInstruction (Addi 10 0 1); IInstruction (Jal 1 48);                                          (* 3028 .L100 *)
    IInstruction (Addi 31 0 (-1)); IInstruction (Beq 10 31 20);                                   (* 3030 *)
    IInstruction (Lui 11 0x10012000); IInstruction (Addi 11 11 12);                               (* 3038 *)
    IInstruction (Slli 12 10 16); IInstruction (Sw 11 12 0);                                      (* 3040 *)
    IInstruction (Jal 1 40); IInstruction (Jal 0 (-36));                                          (* 3048 *)
    IInstruction (Addi 17 0 1); CSRInstruction Ecall; IInstruction (Jalr 0 1 0);                  (* 3050 sys_send *)
    IInstruction (Addi 11 0 (-1)); IInstruction (Addi 17 0 2); CSRInstruction Ecall;             (* 305c sys_recv *)
    IInstruction (Addi 10 11 0); IInstruction (Jalr 0 1 0);
    IInstruction (Addi 17 0 0); CSRInstruction Ecall; IInstruction (Jalr 0 1 0) ].                (* 3070 sys_yield *)

Definition cons_words : list Z :=
  [0x00005117; 0x00010113; 0x010000ef; 0x00000893; 0x00000073; 0xff9ff06f; 0x00010f13; 0xff010113;
   0x01e12023; 0x00112223; 0x00100513; 0x030000ef; 0xfff00f93; 0x01f50a63; 0x100125b7; 0x00c58593;
   0x01051613; 0x00c5a023; 0x028000ef; 0xfddff06f; 0x00100893; 0x00000073; 0x00008067; 0xfff00593;
   0x00200893; 0x00000073; 0x00058513; 0x00008067; 0x00000893; 0x00000073; 0x00008067].

Lemma cons_encodes : map encode cons_prog = cons_words.
Proof. vm_compute. reflexivity. Qed.

(** Relais N = 3 : le processus 2 (sw/user/relay.s, à partir de 0x1C00, sans pile ni mémoire) reçoit sur l'endpoint 0 (sentinelle −1 dans a1) et,
    si un message est arrivé, l'envoie sur l'endpoint 1 : [li a1,-1 ; li a0,0 ; li a7,2 ; ecall ; li t0,-1 ; beq a1,t0,_start ; li a0,1 ; li a7,1 ;
    ecall ; j _start] (deux sites [ecall], 0x1C0C et 0x1C20, donc deux points de reprise, 0x1C10 et 0x1C24).  Le nom [idle_prog] est conservé. *)
Definition idle_prog : list Instruction :=
  [ IInstruction (Addi 11 0 (-1)); IInstruction (Addi 10 0 0); IInstruction (Addi 17 0 2); CSRInstruction Ecall;   (* 1c00 _start, 1c0c recv *)
    IInstruction (Addi 5 0 (-1)); IInstruction (Beq 11 5 (-20));                                                   (* 1c10, 1c14 *)
    IInstruction (Addi 10 0 1); IInstruction (Addi 17 0 1); CSRInstruction Ecall; IInstruction (Jal 0 (-36)) ].   (* 1c18, 1c1c, 1c20 send, 1c24 *)

Definition idle_words : list Z :=
  [0xfff00593; 0x00000513; 0x00200893; 0x00000073; 0xfff00293; 0xfe5586e3; 0x00100513; 0x00100893; 0x00000073; 0xfddff06f].

Lemma idle_encodes : map encode idle_prog = idle_words.
Proof. vm_compute. reflexivity. Qed.

(** C6 : les octets de [msg] en 0x20a0 (« Hello from CompCert\n », terminé par 0) ; [msgz k] est l'octet [k]. *)
Definition msg_z : list Z :=
  [72; 101; 108; 108; 111; 32; 102; 114; 111; 109; 32; 67; 111; 109; 112; 67; 101; 114; 116; 10; 0].

Definition msgz (k: Z) : Z := nth (Z.to_nat k) msg_z 0.

Lemma msgz_range k : 0 <= msgz k < 256.
Proof.
  unfold msgz.
  assert (H: Forall (fun z => 0 <= z < 256) msg_z) by (repeat constructor; lia).
  destruct (nth_in_or_default (Z.to_nat k) msg_z 0) as [Hi | ->]; [|lia].
  rewrite Forall_forall in H. exact (H _ Hi).
Qed.
