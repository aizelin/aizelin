(** * T6 : la fenêtre RAM et les registres de périphériques que [system.v] sert, comme prédicats Kami.

    [inRamD] : tout ce qui n'est pas MMIO pour le processeur du projet, c'est-à-dire les adresses sous 2^16.
    [isDevD] : les dix registres de verif/formal/system_props.v (GPIO, SPI, CLINT). [HramD], [HdevD] : les deux
    hypothèses de [KSysMem.sysMem_refines_memAsync]. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List.
Require Import Kami.Lib.Word.
Require Import Kami.Syntax Kami.Semantics Kami.Notations.
Require Import Kami.Ex.MemTypes Kami.Ex.SC.
Require Import processor.KamiProc.

Definition ammioD : AbsMMIO 32 := kami_AbsMMIO (Z.to_N 16).

(** La RAM : tout ce qui n'est pas MMIO, c'est-à-dire les adresses sous 2^16 (la fenêtre de [system.v]). *)
Definition inRamD : IsMMIOT 32 := fun ty a => (!(@isMMIO _ ammioD ty a))%kami_expr.

(** Les dix registres que [system.v] sert (verif/formal/system_props.v) : GPIO, SPI, CLINT. *)
Definition isDevD : IsMMIOT 32 := fun ty a =>
  (#a == $$(NToWord 32 0x10012008%N) || #a == $$(NToWord 32 0x1001200c%N) || #a == $$(NToWord 32 0x10012038%N) ||
   #a == $$(NToWord 32 0x10024018%N) || #a == $$(NToWord 32 0x10024048%N) || #a == $$(NToWord 32 0x1002404c%N) ||
   #a == $$(NToWord 32 0x02004000%N) || #a == $$(NToWord 32 0x02004004%N) ||
   #a == $$(NToWord 32 0x0200BFF8%N) || #a == $$(NToWord 32 0x0200BFFC%N))%kami_expr.

Lemma HramD : forall a, evalExpr (inRamD type a) = true -> evalExpr (@isMMIO _ ammioD type a) = false.
Proof. intros a H. unfold inRamD in H. simpl in H. apply Bool.negb_true_iff in H. exact H. Qed.

Lemma HdevD : forall a, evalExpr (isDevD type a) = true -> evalExpr (@isMMIO _ ammioD type a) = true.
Proof.
  intros a H. unfold isDevD in H. simpl in H.
  repeat (apply Bool.orb_true_iff in H; destruct H as [H|H]).
  all: match type of H with (if weq ?x ?c then _ else _) = true => destruct (weq x c) as [E|] end;
    [subst; vm_compute; reflexivity | discriminate].
Qed.
