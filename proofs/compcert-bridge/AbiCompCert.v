(** * T9 : les appels système respectent la convention d'appel externe de CompCert (RISC-V 32 bits).

    CompCert (riscV/Asm.v, [exec_step_external]) modélise un appel de fonction externe ainsi : les arguments sont lus aux
    emplacements [loc_arguments sg], le résultat est rangé en [loc_external_result sg], tous les registres sont rendus
    INDÉFINIS ([undef_caller_save_regs]) sauf [SP] et les registres entiers/flottants que [is_callee_save] déclare sauvegardés
    par l'appelé, et le [pc] prend la valeur de [RA].  Un code machine qui réalise un tel appel est donc compatible avec ce
    modèle si, en plus de rendre le résultat au bon endroit, il n'écrit ni [SP] ni aucun registre sauvegardé par l'appelé.

    Ce fichier calcule ces ensembles À PARTIR DES DÉFINITIONS DE COMPCERT (il les charge : [Machregs], [Conventions1],
    [Locations]) et les compare à l'empreinte de [KernelAbi.stubs], les trois appels système de [sw/user/sys.s].

    CE QUE C'EST : le côté « registres » du cas « appel externe » de la simulation de CompCert.
    CE QUE CE N'EST PAS : la sémantique de [external_call] (paramètre [Events.external_functions_sem], non instancié :
    c'est T8), ni la mémoire (modèle à blocs de CompCert contre RAM plate de riscv-coq), ni les registres flottants (le
    processeur n'en a pas : les programmes n'en utilisent aucun, voir [scripts/build-user.sh]).

    Dépendance : [Archi.ptr64] est un [Parameter] de CompCert (riscV/Archi.v), instancié à [false] pour la cible rv32-linux
    seulement à l'extraction.  Tout théorème qui nomme [loc_arguments] ou [loc_result] l'affiche dans [Print Assumptions] ;
    ceux qui n'utilisent que [is_callee_save] et [destroyed_at_call] n'en dépendent pas.

    Construction : [scripts/abi-compcert.sh] (CompCert construit par [scripts/setup-compcert.sh] dans le même switch opam). *)

From Coq Require Import ZArith List Bool.
Require Import riscv.Spec.Decode.
Require processor.KernelAbi.
Require Import compcert.lib.Coqlib compcert.common.AST compcert.riscV.Machregs compcert.backend.Locations
  compcert.riscV.Conventions1.
Import ListNotations.

Local Open Scope Z_scope.

(** Numéro de registre RISC-V d'un registre machine de CompCert (les registres entiers allouables sont [x5]..[x30] ;
    [x0]–[x4] et [x31] ne sont pas des [mreg]).  Les registres flottants n'ont pas de numéro entier. *)
Definition xnum (m: mreg) : option Z :=
  match m with
  | R5 => Some 5 | R6 => Some 6 | R7 => Some 7 | R8 => Some 8 | R9 => Some 9 | R10 => Some 10 | R11 => Some 11
  | R12 => Some 12 | R13 => Some 13 | R14 => Some 14 | R15 => Some 15 | R16 => Some 16 | R17 => Some 17 | R18 => Some 18
  | R19 => Some 19 | R20 => Some 20 | R21 => Some 21 | R22 => Some 22 | R23 => Some 23 | R24 => Some 24 | R25 => Some 25
  | R26 => Some 26 | R27 => Some 27 | R28 => Some 28 | R29 => Some 29 | R30 => Some 30
  | _ => None
  end.

Definition ints_of (l: list mreg) : list Z :=
  flat_map (fun m => match xnum m with Some n => [n] | None => [] end) l.

(** Registres entiers que CompCert garde à travers un appel externe, et ceux qu'il peut y rendre indéfinis. *)
Definition callee_save_xs : list Z := ints_of (List.filter is_callee_save all_mregs).
Definition destroyed_xs : list Z := ints_of destroyed_at_call.

(** La liste de [KernelAbi.callee_saved], écrite à la main, est exactement celle de CompCert. *)
Theorem callee_saved_is_compcert : callee_save_xs = KernelAbi.callee_saved.
Proof. vm_compute. reflexivity. Qed.

Theorem destroyed_ints :
  destroyed_xs = [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30].
Proof. vm_compute. reflexivity. Qed.

(** Les trois appels système n'écrivent ni [sp], ni aucun registre que CompCert garde : ils sont compatibles avec
    [undef_caller_save_regs]. *)
Theorem stubs_avoid_preserved :
  KernelAbi.avoids (KernelAbi.sp :: callee_save_xs) (KernelAbi.Wr KernelAbi.stubs) = true.
Proof. vm_compute. reflexivity. Qed.

(** Tout ce qu'ils écrivent est un registre que CompCert déclare détruit par un appel ([a0], [a1], [a7]). *)
Theorem stubs_write_destroyed :
  KernelAbi.within destroyed_xs (KernelAbi.Wr KernelAbi.stubs) = true.
Proof. vm_compute. reflexivity. Qed.

(** Arguments et résultat des trois signatures (entiers seulement, convention par défaut). *)
Definition sg_send : signature := mksignature (Xint :: Xint :: nil) Xvoid cc_default.
Definition sg_recv : signature := mksignature (Xint :: nil) Xint cc_default.
Definition sg_yield : signature := mksignature nil Xvoid cc_default.

(** [sys_send(e, v)] : [e] dans [a0] (x10), [v] dans [a1] (x11) ; [sys_recv(e)] : [e] dans [a0], résultat dans [a0] ;
    [sys_yield()] : rien.  C'est ce que lit le noyau ([a0] = endpoint, [a1] = valeur) et ce que rend [sys_recv] ([mv a0, a1]). *)
Theorem compcert_arguments :
  loc_arguments sg_send = [One (R R10); One (R R11)] /\
  loc_arguments sg_recv = [One (R R10)] /\
  loc_arguments sg_yield = [] /\
  loc_result sg_recv = One R10.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Le résultat de [sys_recv] est écrit par le stub dans [a0] (une écriture, la dernière) ; [sys_send] et [sys_yield] ne
    touchent pas [a0]. *)
Theorem result_register_a0 :
  KernelAbi.writers 10 KernelAbi.stub_recv = [3]%nat /\
  KernelAbi.writers 10 (KernelAbi.stub_send ++ KernelAbi.stub_yield) = []%nat.
Proof. split; vm_compute; reflexivity. Qed.

(** Contre-épreuves : le contrôle contre CompCert peut échouer. *)
Example mutant_stub_writes_s1 :
  KernelAbi.avoids (KernelAbi.sp :: callee_save_xs)
    (KernelAbi.Wr [IInstruction (Addi 9 0 1)]) = false.
Proof. vm_compute. reflexivity. Qed.
Example mutant_stub_writes_sp :
  KernelAbi.avoids (KernelAbi.sp :: callee_save_xs)
    (KernelAbi.Wr [IInstruction (Addi 2 2 (-4))]) = false.
Proof. vm_compute. reflexivity. Qed.
(** Écrire [a2] (x12) est permis par CompCert (caller-save) mais n'est pas dans l'empreinte {a0, a1, a7} de KernelAbi : les
    deux contrôles ne sont pas redondants. *)
Example a2_destroyed_by_compcert :
  KernelAbi.within destroyed_xs (KernelAbi.Wr [IInstruction (Addi 12 0 1)]) = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions callee_saved_is_compcert.
Print Assumptions stubs_avoid_preserved.
Print Assumptions stubs_write_destroyed.
Print Assumptions compcert_arguments.
Print Assumptions result_register_a0.
