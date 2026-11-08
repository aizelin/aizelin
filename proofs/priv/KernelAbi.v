(** * T9 : empreinte en registres des deux programmes utilisateur et des trois appels système.

    Les programmes utilisateur sont compilés par CompCert, qui suppose une convention d'appel (ABI) : arguments dans
    [a0]–[a7], résultat dans [a0], [sp] et les registres [s0]–[s11] conservés par tout appel, y compris un appel externe.
    Ici l'appel externe est un [ecall] : le noyau sauve [x1, x3..x31] et [sp] (trap_entry_correct), les restaure
    (trap_exit_correct) et ne modifie que [a1] et le [pc] rangé (Kernel.ctxs_trap).  Ce fichier établit l'autre moitié :
    ce que le code utilisateur lui-même écrit.

    CE QUE C'EST : une empreinte SYNTAXIQUE.  [rw] donne, pour chaque forme d'instruction qui apparaît dans les deux binaires
    (onze formes ; toute autre instruction fait échouer le contrôle), les registres lus et écrits d'après les champs de
    l'instruction (le registre de destination de [Addi rd rs imm] est [rd]).  Cette lecture des champs est une transcription
    de la sémantique d'exécution, recoupée par les lemmes [KernelUT.UT_addi], [UT_add], [UT_lui], [UT_jal]… qui produisent
    pour chaque forme l'état suivant [setReg rd v regs] ; elle n'est pas démontrée contre [Execute.execute] en général.
    Les instructions viennent de [KernelProgs.prod_prog] / [cons_prog], dont [prod_encodes] / [cons_encodes] montrent que
    [encode] redonne les mots du binaire, que [scripts/check-progs.sh] compare au binaire produit par [scripts/build-user.sh].

    CE QUE CE N'EST PAS : une preuve que CompCert respecte son ABI (c'est la sémantique de CompCert, T8), ni qu'un programme
    CompCert quelconque est compatible : chaque nouveau programme demande son propre contrôle.  [main] ne revient jamais pour
    ces deux binaires : la restauration des registres sauvegardés par l'appelé n'est donc pas établie, elle est vide. *)

From Coq Require Import ZArith List Bool.
Require Import riscv.Spec.Decode.
Require Import processor.KernelProgs.
Import ListNotations.

Local Open Scope Z_scope.

(** * Registres lus et écrits (fragment des deux binaires) *)

(** [Some (lus, écrits)] ; [None] pour toute instruction hors du fragment (donc, en particulier, toute instruction
    flottante, atomique ou de CSR autre que [ecall] : le contrôle échoue).
    [Ecall] n'écrit aucun registre par lui-même : on y met le CONTRAT DU NOYAU, qui lit [a7] (numéro), [a0] (endpoint) et
    [a1] (valeur) et ne modifie que [a1] (et le [pc] rangé) à la reprise ([Kernel.ctxs_trap], [Kernel.decode]).  C'est une
    hypothèse prise au noyau, pas une propriété de ce fichier ; elle empêche de sous-estimer l'écriture d'un appel. *)
Definition rw (i: Instruction) : option (list Z * list Z) :=
  match i with
  | IInstruction ii =>
    match ii with
    | Lui rd _ | Auipc rd _ | Jal rd _ => Some ([], [rd])
    | Jalr rd rs1 _ | Lbu rd rs1 _ | Addi rd rs1 _ | Slli rd rs1 _ => Some ([rs1], [rd])
    | Add rd rs1 rs2 => Some ([rs1; rs2], [rd])
    | Sw rs1 rs2 _ | Beq rs1 rs2 _ => Some ([rs1; rs2], [])
    | _ => None
    end
  | CSRInstruction Ecall => Some ([17; 10; 11], [11])
  | _ => None
  end.

Definition regs_of (sel: list Z * list Z -> list Z) (p: list Instruction) : option (list Z) :=
  fold_right (fun i acc => match acc, rw i with Some l, Some x => Some (sel x ++ l) | _, _ => None end) (Some []) p.
Definition Rd := regs_of fst.
Definition Wr := regs_of snd.

(** Tous les registres de la liste sont dans [allowed] ([x0] : écriture sans effet, toujours admise). *)
Definition within (allowed: list Z) (o: option (list Z)) : bool :=
  match o with Some l => forallb (fun r => Z.eqb r 0 || existsb (Z.eqb r) allowed) l | None => false end.
(** Aucun registre de la liste n'est dans [bad]. *)
Definition avoids (bad: list Z) (o: option (list Z)) : bool :=
  match o with Some l => negb (existsb (fun r => existsb (Z.eqb r) bad) l) | None => false end.
(** Tranche [a, b) d'un programme. *)
Definition sl (a b: nat) (p: list Instruction) : list Instruction := firstn (b - a) (skipn a p).
(** Positions des instructions qui écrivent le registre [r]. *)
Definition writers (r: Z) (p: list Instruction) : list nat :=
  map fst (filter (fun '(_, i) => match rw i with Some (_, w) => existsb (Z.eqb r) w | None => false end)
                  (combine (seq 0 (length p)) p)).
Definition is_jalr (i: Instruction) : bool := match i with IInstruction (Jalr _ _ _) => true | _ => false end.
Definition is_ret (i: Instruction) : bool := match i with IInstruction (Jalr 0 1 0) => true | _ => false end.
Definition is_ecall (i: Instruction) : bool := match i with CSRInstruction Ecall => true | _ => false end.
Definition is_mem (i: Instruction) : bool := match i with IInstruction (Lbu _ _ _) | IInstruction (Sw _ _ _) => true | _ => false end.
Definition positions (f: Instruction -> bool) (p: list Instruction) : list nat :=
  map fst (filter (fun '(_, i) => f i) (combine (seq 0 (length p)) p)).

(** Noms des registres (numéros riscv) : ra = 1, sp = 2, gp = 3, tp = 4, s0 = 8, s1 = 9, a0 = 10, a1 = 11, a7 = 17,
    s2..s11 = 18..27, t6 = 31. *)
Definition ra : Z := 1.
Definition sp : Z := 2.
Definition a0 : Z := 10.
Definition a1 : Z := 11.
Definition a7 : Z := 17.
(** Registres entiers que CompCert (RISC-V) demande de conserver à travers un appel : [s0 = x8], [s1 = x9], [s2..s11 =
    x18..x27] ; [sp] en plus. *)
Definition callee_saved : list Z := [8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27].
Definition saved_and_sp : list Z := sp :: callee_saved.

(** * Les trois appels système, épinglés par leur contenu exact *)

(** [sys.s] : numéro dans [a7], endpoint dans [a0], valeur dans [a1] ; [ecall] ; [ret]. *)
Definition stub_send : list Instruction :=
  [ IInstruction (Addi 17 0 1); CSRInstruction Ecall; IInstruction (Jalr 0 1 0) ].
Definition stub_recv : list Instruction :=
  [ IInstruction (Addi 11 0 (-1)); IInstruction (Addi 17 0 2); CSRInstruction Ecall;
    IInstruction (Addi 10 11 0); IInstruction (Jalr 0 1 0) ].
Definition stub_yield : list Instruction :=
  [ IInstruction (Addi 17 0 0); CSRInstruction Ecall; IInstruction (Jalr 0 1 0) ].
Definition stubs : list Instruction := stub_send ++ stub_recv ++ stub_yield.

(** Producteur : crt0 [0,3), _halt [3,6), main [6,28), sys_send [28,31), sys_recv [31,36), sys_yield [36,39).
    Consommateur : mêmes six premières, main [6,20), puis les mêmes trois appels à partir de 20. *)
Lemma prod_len : length prod_prog = 39%nat. Proof. reflexivity. Qed.
Lemma cons_len : length cons_prog = 31%nat. Proof. reflexivity. Qed.

Lemma prod_stubs : skipn 28 prod_prog = stubs. Proof. vm_compute. reflexivity. Qed.
Lemma cons_stubs : skipn 20 cons_prog = stubs. Proof. vm_compute. reflexivity. Qed.

(** * Empreinte des appels système *)

(** Les trois appels n'écrivent que [a0], [a1] et [a7] : ni [ra], ni [sp], ni [gp], ni [tp], ni aucun registre sauvegardé
    par l'appelé, ni [a2]–[a6] ni les temporaires. *)
Theorem stubs_write_only : within [a0; a1; a7] (Wr stubs) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem stubs_keep_saved : avoids (ra :: 3 :: 4 :: saved_and_sp) (Wr stubs) = true.
Proof. vm_compute. reflexivity. Qed.

(** Individuellement : [sys_send] et [sys_yield] n'écrivent que [a7] par leurs instructions ([li a7, n]) ; à l'[ecall], le
    noyau y ajoute au plus [a1] (contrat, voir [rw]) ; [sys_recv] écrit [a1], [a7] puis [a0]. *)
Lemma send_yield_write_a1_a7 : within [a1; a7] (Wr (stub_send ++ stub_yield)) = true.
Proof. vm_compute. reflexivity. Qed.

(** Les trois appels n'accèdent pas à la mémoire (ni [lbu] ni [sw]) : rien à dire de leur pile.  Celle du programme est dans
    sa partition, que la PMP isole (C4, [KHwIso]) ; les cadres de pile de [main] relèvent de CompCert (T7, T8). *)
Lemma stubs_no_mem : forallb (fun i => negb (is_mem i)) stubs = true.
Proof. vm_compute. reflexivity. Qed.

(** Chaque appel se termine par [ret] : le retour se fait par [ra], que les appels ne modifient pas. *)
Lemma stubs_end_in_ret : positions is_ret stubs = [2; 7; 10]%nat.
Proof. vm_compute. reflexivity. Qed.

(** Un seul [ecall] par appel. *)
Lemma stubs_ecalls : positions is_ecall stubs = [1; 5; 9]%nat.
Proof. vm_compute. reflexivity. Qed.

(** * Empreinte des programmes entiers *)

(** Aucune instruction hors du fragment : en particulier aucune instruction flottante (le processeur n'a pas F/D). *)
Theorem prog_in_fragment :
  (match Wr prod_prog with Some _ => true | None => false end) = true /\
  (match Wr cons_prog with Some _ => true | None => false end) = true.
Proof. split; vm_compute; reflexivity. Qed.

(** [gp] et [tp] ne sont ni lus ni écrits. *)
Theorem prod_gp_tp : avoids [3; 4] (Wr prod_prog) = true /\ avoids [3; 4] (Rd prod_prog) = true.
Proof. split; vm_compute; reflexivity. Qed.
Theorem cons_gp_tp : avoids [3; 4] (Wr cons_prog) = true /\ avoids [3; 4] (Rd cons_prog) = true.
Proof. split; vm_compute; reflexivity. Qed.

(** [sp] n'est écrit que par crt0 (positions 0 et 1) et, pour [main], par le prologue [addi sp, sp, -16] (position 7). *)
Theorem prod_sp_writers : writers sp prod_prog = [0; 1; 7]%nat. Proof. vm_compute. reflexivity. Qed.
Theorem cons_sp_writers : writers sp cons_prog = [0; 1; 7]%nat. Proof. vm_compute. reflexivity. Qed.

(** Registres sauvegardés par l'appelé : le producteur n'écrit que [s0], le consommateur aucun. *)
Definition saved_but_s0 : list Z := [9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27].
Theorem prod_only_s0 : avoids saved_but_s0 (Wr prod_prog) = true. Proof. vm_compute. reflexivity. Qed.
Theorem cons_no_saved : avoids callee_saved (Wr cons_prog) = true. Proof. vm_compute. reflexivity. Qed.
Theorem prod_writers_s0 : writers 8 prod_prog = [11; 23; 25]%nat. Proof. vm_compute. reflexivity. Qed.

(** [main] ne revient jamais : ni [ret], ni aucun [jalr] dans son corps (ses sorties sont des [jal] vers les appels
    système et la boucle).  Donc la restauration de [s0] et de [sp] par un épilogue n'existe pas : le contrat est « les appels
    système ne modifient ni [sp] ni [s0]–[s11] » ; [main] du producteur modifie [s0] mais ne revient jamais, rien n'est « restauré
    au retour de [main] ». *)
Theorem prod_main_no_jalr : forallb (fun i => negb (is_jalr i)) (sl 6 28 prod_prog) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem cons_main_no_jalr : forallb (fun i => negb (is_jalr i)) (sl 6 20 cons_prog) = true.
Proof. vm_compute. reflexivity. Qed.

(** Les appels système sont les seuls [jalr] des deux programmes. *)
Theorem prod_jalr_only_stubs : positions is_jalr prod_prog = [30; 35; 38]%nat. Proof. vm_compute. reflexivity. Qed.
Theorem cons_jalr_only_stubs : positions is_jalr cons_prog = [22; 27; 30]%nat. Proof. vm_compute. reflexivity. Qed.

(** Écritures de [main], par programme (de quoi lire l'empreinte sans le fichier d'assemblage). *)
Theorem prod_main_writes : within [1; 2; 8; 10; 11; 12; 13; 14; 15; 30] (Wr (sl 6 28 prod_prog)) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem cons_main_writes : within [1; 2; 10; 11; 12; 30; 31] (Wr (sl 6 20 cons_prog)) = true.
Proof. vm_compute. reflexivity. Qed.

(** * Le contrat, en un énoncé *)

(** Empreinte d'un programme : [prog] a un fragment connu, n'utilise ni [gp] ni [tp], n'écrit que les registres de
    [writes_main] hors des appels, dont [sp] aux seules positions de [sp_pos], et se termine par les trois appels
    système exacts (qui n'écrivent que a0, a1, a7). *)
Definition AbiFootprint (p: list Instruction) (first_stub: nat) (sp_pos: list nat) (saved_ok: list Z) : Prop :=
  skipn first_stub p = stubs /\
  within [a0; a1; a7] (Wr (skipn first_stub p)) = true /\
  avoids [3; 4] (Wr p) = true /\ avoids [3; 4] (Rd p) = true /\
  writers sp p = sp_pos /\
  avoids saved_ok (Wr p) = true /\
  avoids (ra :: 3 :: 4 :: saved_and_sp) (Wr (skipn first_stub p)) = true.

Theorem prod_abi : AbiFootprint prod_prog 28 [0; 1; 7]%nat saved_but_s0.
Proof.
  unfold AbiFootprint. refine (conj prod_stubs (conj _ (conj _ (conj _ (conj prod_sp_writers (conj prod_only_s0 _)))))).
  - rewrite prod_stubs. exact stubs_write_only.
  - exact (proj1 prod_gp_tp).
  - exact (proj2 prod_gp_tp).
  - rewrite prod_stubs. exact stubs_keep_saved.
Qed.

Theorem cons_abi : AbiFootprint cons_prog 20 [0; 1; 7]%nat callee_saved.
Proof.
  unfold AbiFootprint. refine (conj cons_stubs (conj _ (conj _ (conj _ (conj cons_sp_writers (conj cons_no_saved _)))))).
  - rewrite cons_stubs. exact stubs_write_only.
  - exact (proj1 cons_gp_tp).
  - exact (proj2 cons_gp_tp).
  - rewrite cons_stubs. exact stubs_keep_saved.
Qed.

(** Le contrat T9 côté code utilisateur, pour les deux binaires.  Il se lit avec, côté noyau (hors de ce fichier, qui ne
    peut pas importer le noyau) : [KernelEntry.trap_entry_correct] et [KernelExit.trap_exit_correct] (le stub sauve puis
    restaure [x1, x3..x31] et [sp]), [Kernel.ctxs_trap] (seuls [a1] et le [pc] rangé changent), et [KernelUSys.user_UT]
    (le résultat vaut pour tout contenu des registres autres que [ra] et [s0]). *)
Theorem abi_contract :
  AbiFootprint prod_prog 28 [0; 1; 7]%nat saved_but_s0 /\ AbiFootprint cons_prog 20 [0; 1; 7]%nat callee_saved.
Proof. exact (conj prod_abi cons_abi). Qed.

(** * Contre-épreuves : le contrôle peut échouer *)

Example mutant_stub_gp :
  within [a0; a1; a7] (Wr [IInstruction (Addi 3 0 1); CSRInstruction Ecall; IInstruction (Jalr 0 1 0)]) = false.
Proof. vm_compute. reflexivity. Qed.
Example mutant_stub_sp :
  avoids saved_and_sp (Wr [IInstruction (Addi 2 2 (-4)); CSRInstruction Ecall]) = false.
Proof. vm_compute. reflexivity. Qed.
Example mutant_stub_s1 :
  within [a0; a1; a7] (Wr [IInstruction (Addi 9 0 1)]) = false.
Proof. vm_compute. reflexivity. Qed.
(** Une instruction hors du fragment (ici [sub]) est refusée, jamais admise par défaut. *)
Example mutant_hors_fragment :
  within [a0; a1; a7] (Wr [IInstruction (Sub 10 0 1)]) = false.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions stubs_write_only.
Print Assumptions prod_abi.
Print Assumptions cons_abi.
Print Assumptions abi_contract.
