(** * Jonction décodage → classe : énoncé

    [class_ast i] : [i] est une instruction dont l'exécution est couverte par un théorème [InvM_*] (calcul, mémoire de 1, 2 ou 4 octets,
    branchements, sauts, CSR (tout numéro : seuls ceux de [csr_handled] ont un théorème [InvM_CSR_*], les autres sont des lacunes nommées du §5 ter), ECALL, EBREAK, MRET, WFI, FENCE) ou [ILLEGAL].
    [decode_junction] : tout mot décode (sans changer l'état) en une instruction de cette forme.  C'est l'énoncé qui manquait pour assembler le
    pas complet ; il n'est pas démontré dans son entier : les cellules [SailDecIll_<opcode>.v] (engendrées par [scripts/sail-gen-dec-ill.py])
    couvrent les opcodes qu'aucune instruction traitée n'utilise, les [SailDec_*.v] les instructions traitées ; restent les mots d'opcode
    traité qui ne sont pas l'une des instructions traitées (extensions absentes).  [decode_junction_of] précise ce qui reste.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits.
Import Defs.
Local Open Scope Z_scope.

(** Numéros des CSR couverts par un théorème [InvM_CSR_*] (voir [SailInvTbl], [SailInvMs*], [SailInvMisa], [SailInvMie], [SailInvMtval],
    [SailInvNop], [SailInvMip], [SailInvCnt]). *)
Definition csr_handled_list : list Z :=
  [ 0x300; 0x301; 0x304; 0x305; 0x340; 0x341; 0x342; 0x343; 0x344; 0x3A0; 0x3A1; 0x3A2; 0x3A3;
    0x3B0; 0x3B1; 0x3B2; 0x3B3; 0x3B4; 0x3B5; 0x3B6; 0x3B7; 0x3B8; 0x3B9; 0x3BA; 0x3BB; 0x3BC; 0x3BD; 0x3BE; 0x3BF;
    0xB00; 0xB02; 0xB80; 0xB82 ].

Definition csr_handled (c: mword 12) : Prop := In (uint c) csr_handled_list.

Definition ww_handled (w: word_width) : Prop := w = 1 \/ w = 2 \/ w = 4.

Definition class_ast (i: instruction) : Prop :=
  match i with
  | RTYPE _ | ITYPE _ | SHIFTIOP _ | UTYPE _ | MUL _ | DIV _ | REM _ | BTYPE _ | JAL _ | JALR _ => True
  | LOAD (_, _, _, _, w) => ww_handled w
  | STORE (_, _, _, w) => ww_handled w
  | CSRReg _ | CSRImm _ => True
  | ECALL _ | EBREAK _ | MRET _ | SRET _ | WFI _ | FENCE _ | FENCE_TSO _ | FENCEI _ => True
  | ILLEGAL _ => True
  | _ => False
  end.

Definition decode_junction : Prop :=
  forall (w: mword 32) (st: sstate), exists i, run (encdec_backwards w) st = Some (i, st) /\ class_ast i.

Lemma class_ast_illegal (w: mword 32) : class_ast (ILLEGAL w).
Proof. exact I. Qed.

(** Un opcode illégal donne une instruction de la classe. *)
Lemma junction_of_illegal (w: mword 32) (st: sstate) :
  run (encdec_backwards w) st = Some (ILLEGAL w, st) ->
  exists i, run (encdec_backwards w) st = Some (i, st) /\ class_ast i.
Proof. intros H. exists (ILLEGAL w). split; [exact H | exact I]. Qed.
