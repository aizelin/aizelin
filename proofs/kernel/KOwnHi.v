(** * Interruptions, 6b : la RAM haute [0x8000, 0x10000) et la propriété de pile [OwnStH].

    Avec la RAM de 64 Kio (jalon 6b), la fenêtre PMP de [cfgP1] ([0x6000, 0x10013000), [KernelPmpProc]) recouvre la
    moitié haute [0x8000, 0x10000), désormais présente dans la mémoire : un processus utilisateur quelconque peut donc y
    écrire.  Les énoncés génériques (« hors de la pile, la mémoire est inchangée ») s'écrivent avec [OwnStH c], la pile
    du processus plus cette moitié haute ; au-dessus de [0x10000] il n'y a aucune RAM ([HiNoneM], [KMemHi]). *)

Require Import Coq.Lists.List.
Require Import processor.KernelUSysR. Require Import Lia. Require Import coqutil.Map.Interface.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.Memory riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.

Open Scope Z_scope.

Local Notation word := (bits 32).

(** La RAM haute de 6b (étage 0, [verify], blob), que l'image gèle au reset mais que la PMP de [cfgP1] n'interdit pas. *)
Definition HiRam (x : word) : Prop := 0x8000 <= Zmod.unsigned x < 0x10000.

(** Octets que la phase d'un processus de configuration [c] peut modifier : sa pile et la RAM haute. *)
Definition OwnStH (c : Z) (x : word) : Prop := OwnSt c x \/ HiRam x.

Lemma OwnStH_of_OwnSt c x : OwnSt c x -> OwnStH c x.
Proof. intros H. left. exact H. Qed.

Lemma notOwnStH c x : ~ OwnStH c x -> ~ OwnSt c x.
Proof. intros H Ho. apply H. left. exact Ho. Qed.

Lemma low_notOwnStH c x : Zmod.unsigned x < 0x4000 -> ~ OwnStH c x.
Proof. intros Hx [[(_ & A & B) | (_ & A & B)] | [A B]]; lia. Qed.
