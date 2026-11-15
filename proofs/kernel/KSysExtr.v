(** * T6 : le modèle Kami [sysMem] sous une forme que l'imprimeur Bluespec de Kami sait extraire.

    [sysMemL lg m memI] est [KSysMem.sysMem] avec la fenêtre RAM [[0, 2^lg)] (au lieu de [[0, 2^15)] de [inRamD]) et
    une mémoire de [2^m] octets : le déployé est [lg = m = 15], la copie de travail de [scripts/formal-t6.sh] est
    [lg = m = 8] (le Bluespec d'une mémoire de 32 Kio dépasse ce que [bsc] compile en dix minutes). La fenêtre et la
    mémoire sont des paramètres de la construction de [sysMem] et de sa preuve ([sysMem_refines_memAsync] ne dépend
    d'aucune taille) ; les registres de périphériques sont ceux de [KSysDev.isDevD] à toute taille.
    [scripts/t6-gen.sh] extrait [sysMemX], l'imprime en Bluespec et contrôle l'empreinte du résultat. *)
Require Import Coq.ZArith.ZArith.
Require Import Kami.Lib.Word Kami.Syntax Kami.Semantics Kami.Notations.
Require Import Kami.Ex.MemTypes Kami.Ex.SC.
Require Import processor.KamiProc.
Require Import KSysMem KSysDev.

Definition inRamL (lg: Z) : IsMMIOT 32 :=
  fun ty a => (!(@isMMIO _ (kami_AbsMMIO (Z.to_N lg)) ty a))%kami_expr.

Definition hdb4 : {pdb & 4 = S pdb} := existT _ 3 eq_refl.

(** Le modèle de [KHwSys.p4sysD], à la taille [lg]/[m] près (files de deux places : [qsz = 0]). *)
Definition sysMemL (lg: Z) (m: nat) (memI: MemInit m) : Modules :=
  sysMem (addrSize:=32) hdb4 memI (inRamL lg) isDevD 0.

(** À [lg = 15], la fenêtre est celle de [inRamD], la RAM déployée. *)
Lemma inRamL_15 : inRamL 15 = inRamD.
Proof. reflexivity. Qed.

(** La copie de travail : 256 octets, fenêtre de 256 octets, mémoire initiale nulle (toute image est traitée par le
    miter : sa mémoire est celle de la RAM du matériel). *)
Definition sysMemX : Modules := sysMemL 8 8 Default.

(** Deux autres tailles : 512 octets (second point de contrôle du miter) et la taille déployée (32 Kio), imprimée
    mais non compilée par [bsc] : [scripts/t6-gen.sh] contrôle que son Bluespec ne diffère de celui de 256 octets
    que par les trois constantes de taille. *)
Definition sysMemY : Modules := sysMemL 9 9 Default.
Definition sysMemZ : Modules := sysMemL 15 15 Default.

(** 1 Kio : troisième point de contrôle du miter (la forme « décalage » du glue le compile en quelques minutes). *)
Definition sysMemW : Modules := sysMemL 10 10 Default.
