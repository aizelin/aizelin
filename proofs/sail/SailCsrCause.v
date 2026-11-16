(** * CSR : [mcause] (0x342), écart entre le modèle Sail et la spécification

    Le modèle Sail légalise l'écriture de [mcause] ([legalize_cause]) : une valeur d'interruption de code non
    plateforme, ou une exception dont le code a un des bits 7 et 6 non nuls, laisse l'ancienne valeur.  La
    spécification de riscv-coq range sans condition le code (31 bits bas) et le bit d'interruption.

    [legalize_cause_keeps] : écrire 0xFFFFFFFF (interruption, code 0x7FFFFFFF) laisse [mcause] inchangé côté Sail,
    alors que la spécification le range : [mcause] n'a donc pas d'équivalence sans restriction sur la valeur
    écrite.  [legalize_cause_keeps_exc] : une exception de code 0xC0 (bits 7 et 6) est aussi ignorée.

    Axiomes : ceux des fonctions du modèle que les définitions mentionnent (voir [axiomes-modele.txt]). *)

Set Default Timeout 600.
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrMepc.
Import Defs.
Local Open Scope Z_scope.

Lemma legalize_cause_keeps (o: mword 32) (st: sstate) :
  run (legalize_cause o (Ox"FFFFFFFF") false) st = Some (o, st).
Proof. vm_compute. reflexivity. Qed.

Lemma legalize_cause_keeps_exc (o: mword 32) (st: sstate) :
  run (legalize_cause o (Ox"000000C0") false) st = Some (o, st).
Proof. vm_compute. reflexivity. Qed.

(** Une exception de code 2 (instruction illégale) est acceptée telle quelle. *)
Lemma legalize_cause_accepts_exc (o: mword 32) (st: sstate) :
  run (legalize_cause o (Ox"00000002") false) st = Some ((Ox"00000002" : mword 32), st).
Proof. vm_compute. reflexivity. Qed.

(** ** Écriture acceptée : le prédicat [okw_cause]

    Les codes que [legalize_cause] accepte (calculés un par un ci-dessus pour 0 à 63) : 0 à 9, 11, 12, 13, 15, 19,
    bit d'interruption à 0.  [okw_cause v] : [uint v] est l'un d'eux. *)

Definition cause_codes : list Z := 0 :: 1 :: 2 :: 3 :: 4 :: 5 :: 6 :: 7 :: 8 :: 9 :: 11 :: 12 :: 13 :: 15 :: 19 :: nil.

Definition okw_cause (v: mword 32) : Prop := In (uint v) cause_codes.

Lemma mw_of_uint (v: mword 32) (c: Z) : uint v = c -> 0 <= c < 2 ^ 32 -> v = (mword_of_int c : mword 32).
Proof.
  intros H Hc. apply mw_ext. rewrite H. rewrite uint_of_int by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma run_legalize_cause_ok (o v: mword 32) (st: sstate) : okw_cause v -> run (legalize_cause o v false) st = Some (v, st).
Proof.
  intros H. unfold okw_cause, cause_codes in H.
  repeat (destruct H as [H|H]; [rewrite (mw_of_uint v _ (eq_sym H) ltac:(lia)); vm_compute; reflexivity|]).
  contradiction.
Qed.

Lemma m342_read : read_CSR (Ox"342") = read_reg mcause.
Proof. unfold read_CSR. sel. reflexivity. Qed.

Lemma m342_write (v: mword 32) : write_CSR (Ox"342") v =
  (read_reg mcause >>= fun w => legalize_cause w v false >>= fun w' => write_reg mcause w' >> (read_reg mcause >>= fun w'' => returnM (Ok w''))).
Proof. unfold write_CSR. sel. reflexivity. Qed.

Lemma run_read_mcause_bind {A} (f: mword 32 -> monad exception A) (st: sstate) :
  run (read_reg mcause >>= f) st = run (f (st mcause)) st.
Proof. rewrite run_bind. reflexivity. Qed.

Lemma run_write_cause (v: mword 32) (st: sstate) : okw_cause v ->
  run (write_CSR (Ox"342") v) st = Some ((Ok v : result (mword 32) unit), supd st mcause v).
Proof.
  intros H. rewrite m342_write, run_read_mcause_bind, run_bind, (run_legalize_cause_ok _ _ _ H). cbv iota beta.
  rewrite run_write_reg_bind0. change (read_reg mcause) with (read_reg mcause : monad exception (mword 32)).
  rewrite run_read_mcause_bind, supd_same, run_ret. reflexivity.
Qed.
