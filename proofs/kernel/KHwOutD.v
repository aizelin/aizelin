(** * Lot D (portage KHw) : tuples d'état avant le premier envoi.
    Premier jalon de la démontration de [KHwOutQ.H_prol_irqoff] : la revue de conception (docs/port-khw-cadrage.md §6) montre que
    [SysInvQO s := runsTo XSI s QOfin] ne peut pas tenir à l'entrée d'une interruption du prologue (un minuteur adverse
    reprend le producteur dans le prologue indéfiniment sans jamais atteindre [QOfin]) ; l'invariant juste est une extension
    [QOfinD] de [QOfin] par des états « avant le premier envoi ».  Ce module en fixe les multiplets [(t, py, cp, hv, rp, rv,
    q0n, q1n)] : l'ensemble [RLX0] des trois multiplets d'avant le premier envoi qui ne sont pas dans [RL], sa clôture pour un
    tour sans interruption ([nxt]) et pour un tour perdu (le producteur interrompu), et sa non-vacuité sur l'état initial.
    Aucun fichier existant modifié. *)
Require Import Coq.Lists.List.
Import ListNotations.
Require Import ZArith.
Require Import KOutQI KOutQJ KUConProlQI.
Open Scope Z_scope.

(** Les trois multiplets d'avant le premier envoi hors de [RL] : état initial (producteur courant), puis consommateur
    courant (producteur interrompu dans le prologue), puis relais courant. *)
Definition RLX0 : list TT := [
  (0%nat, false, 0x3000, false, 0x1C00, false, 0%nat, 0%nat);
  (1%nat, false, 0x3000, false, 0x1C00, false, 0%nat, 0%nat);
  (2%nat, false, 0x3068, false, 0x1C00, false, 0%nat, 0%nat) ].

Definition RchX (t : nat) (py : bool) (cp : Z) (hv : bool) (rp : Z) (rv : bool) (q0n q1n : nat) : Prop :=
  Rch t py cp hv rp rv q0n q1n \/ In (t, py, cp, hv, rp, rv, q0n, q1n) RLX0.

(** Aucun des trois n'est dans [RL] (c'est tout le sens de l'extension). *)
Lemma RLX0_not_in_RL a : In a RLX0 -> ~ In a RL.
Proof.
  unfold RLX0, RL. cbn [In]. intros H H'.
  repeat (destruct H as [<- | H]; [ repeat (destruct H' as [E | H']; [ inversion E | ]); contradiction | ]).
  contradiction.
Qed.

(** Clôture pour un tour sans interruption : le résultat est dans [RL] ou dans [RLX0] (le consommateur initial mène au relais initial). *)
Lemma RchX_nxt a : (In a RL \/ In a RLX0) -> In (nxt a) (RL ++ RLX0).
Proof.
  intros [H | H]; [ apply in_or_app; left; exact (RL_closed _ H) | ].
  unfold RLX0 in H. cbn [In] in H.
  repeat (destruct H as [<- | H]; [ apply in_or_app;
    first [ solve [ left; vm_compute; repeat first [ (left; reflexivity) | reflexivity | right ] ]
          | solve [ right; vm_compute; repeat first [ (left; reflexivity) | reflexivity | right ] ] ] | ]).
  contradiction.
Qed.

(** Clôture pour un tour perdu du producteur (interruption) : tuple de processus 0 -> même tuple, consommateur courant. *)
Lemma RchX_irq py cp hv rp rv q0n q1n : RchX 0%nat py cp hv rp rv q0n q1n -> RchX 1%nat py cp hv rp rv q0n q1n.
Proof.
  intros [H | H].
  - left. exact (Rch_irq _ _ _ _ _ _ _ H).
  - right. unfold RLX0 in *. cbn [In] in H.
    destruct H as [E | [E | [E | []]]]; inversion E; subst; cbn [In]; auto.
Qed.

(** Non-vacuité : l'état initial [(0, 0x3000, f, 0, f, 0x1C00)] est dans [RchX], ainsi que chaque [RchA]. *)
Example init_in_RchX : RchX 0%nat false 0x3000 false 0x1C00 false 0%nat 0%nat.
Proof. right. cbn [In RLX0]. left. reflexivity. Qed.

Lemma RchA_RchX cp rp : RchA cp rp -> RchX 0%nat false cp false rp false 0%nat 0%nat.
Proof. intros [H | (E1 & E2)]; [ left; exact H | subst; exact init_in_RchX ]. Qed.

(** Le tour du consommateur depuis le multiplet initial puis celui du relais retombent dans [RL] : la suite est [RL]. *)
Example a1_next : Rch 2%nat false 0x3068 false 0x1C00 false 0%nat 0%nat -> False.
Proof. intros H. exact (RLX0_not_in_RL _ ltac:(cbn [In RLX0]; auto) H). Qed.

Example a2_next : Rch 0%nat false 0x3068 false 0x1C10 false 0%nat 0%nat.
Proof. rch. Qed.

Print Assumptions RchX_nxt.
Print Assumptions RchX_irq.
