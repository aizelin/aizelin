(** * Extraction de la spécification exécutable ([processor.SpecExec]) pour rejouer les traces du Lab

    Instances concrètes : RV32, mémoire en arbre binaire ([PositiveMap], clé = adresse + 1 ; les lois de
    [map.ok] ne sont pas démontrées pour cette instance, elle ne sert qu'au contrôle), registres en liste triée
    ([SortedListZ], l'instance du noyau), plateforme FE310 ([FE310_mmio]).  Le pas extrait est [exec_step]
    lui-même (fil du timer à 0) : [SpecExec.exec_step_outcome] dit que son résultat est une issue du pas de la
    spécification ([sat_step_irq]).

    L'extraction est celle de Rocq, avec [ExtrOcamlBasic] (booléens, options, listes, paires) et
    [ExtrOcamlString] (chaînes, pour les motifs de refus) ; les entiers restent les entiers binaires extraits de
    Coq, sans correspondance vers une bibliothèque OCaml.  Le pilote est [verif/spec/spec_check.ml]. *)

From Coq Require Import ZArith List String.
From Stdlib Require Import FMapPositive.
Require Import coqutil.Map.Interface coqutil.Map.SortedListZ.
Require coqutil.Byte.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Spec.Decode riscv.Spec.Machine.
Require Import riscv.Spec.Primitives riscv.Utility.FreeMonad.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricLogging.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MetricMinimalMMIO riscv.Platform.FE310ExtSpec riscv.Platform.Run.
Require Import riscv.Platform.Memory.
Require Import processor.PrivPlatform processor.SpecExec.
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlString.

Local Open Scope Z_scope.

Local Notation word := (bits 32).

Definition mk_word (z: Z) : word := Zmod.of_Z _ z.
Definition key_of (a: word) : positive := Z.to_pos (Zmod.unsigned a + 1).
Definition word_of (p: positive) : word := mk_word (Zpos p - 1).

#[local] Instance memP : map.map word byte :=
  @map.mk word byte (PositiveMap.t byte)
    (fun m a => PositiveMap.find (key_of a) m)
    (PositiveMap.empty byte)
    (fun m a v => PositiveMap.add (key_of a) v m)
    (fun m a => PositiveMap.remove (key_of a) m)
    (fun R f r m => PositiveMap.fold (fun p v acc => f acc (word_of p) v) m r).

#[local] Instance regsZ : map.map Z word := SortedListZ.map word.

Definition MS : Type := MPrivMachine (width := 32).

(** Registres de contrôle au reset du matériel : tous à 0. *)
Definition csr0 : PrivRegs := mkPrivRegs 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0.

Definition empty_mem : memP := map.empty.
Definition mem_put (m: memP) (a b: Z) : memP := map.put m (mk_word a) (coqutil.Byte.byte.of_Z b).

(** État de reset : pc 0, mode M, registres à 0, journal vide, mémoire et adresses exécutables données. *)
Definition init_state (m: memP) (xs: list word) : MS :=
  mkMPrivMachine
    (mkMetricRiscvMachine (mkRiscvMachine (map.empty : regsZ) (mk_word 0) (mk_word 4) m xs nil None) EmptyMetricLog)
    csr0 Machine.

Definition step (s: MS) : option MS := exec_step false s.

(** Pour le diagnostic seulement : le motif d'un refus de [exec_step]. *)
Definition step_reason (s: MS) : string :=
  if irq_takenB false s then "interruption prise avec mtvec vectorisé"
  else match exec_free (run1 RV32IM) s with
       | OStuck w => w
       | ONormal _ _ => "pas normal"
       | OEarly _ => "trap"
       end.

Definition st_pc (s: MS) : Z := Zmod.unsigned (getPc (getMachine (mpbase s))).
Definition st_reg (s: MS) (r: Z) : Z := Zmod.unsigned (MinimalMMIO.getReg (getRegs (getMachine (mpbase s))) r).
Definition st_word (s: MS) (a: Z) : option Z :=
  match Memory.load_bytes 4 (getMem (getMachine (mpbase s))) (mk_word a) with
  | Some v => Some (Zmod.unsigned v)
  | None => None
  end.
Definition st_machine_mode (s: MS) : bool := match mpmode s with Machine => true | _ => false end.
Definition st_mcause (s: MS) : Z := r_mcc (mpcsrs s).
(** Journal MMIO, du plus récent au plus ancien : (action, arguments). *)
Definition st_log (s: MS) : list (string * list Z) :=
  List.map (fun it => let '((_, act, args), _) := it in (act, List.map Zmod.unsigned args))
           (getLog (getMachine (mpbase s))).

(** Les trois théorèmes qui relient le calcul à la spécification (axiomes attendus :
    [functional_extensionality_dep] seulement). *)
Print Assumptions exec_step_outcome.
Print Assumptions exec_step_sound.
Print Assumptions exec_steps_inv.

Extraction Language OCaml.
Extraction "spec_exec.ml" step step_reason init_state empty_mem mem_put mk_word
  st_pc st_reg st_word st_machine_mode st_mcause st_log.
