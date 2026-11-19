(** * Chargements et rangements : [within_mmio_readable] pour la configuration du cœur

    Le cœur n'a ni CLINT ni SIG dans la sortie Rocq ([plat_have_clint] et [plat_have_sig] sont faux) ; si le registre
    [htif_tohost_base] est [None], aucune adresse n'est lisible en MMIO par ce chemin : [within_mmio_readable] rend
    faux, état inchangé.  Restriction : [st htif_tohost_base = None].

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailJump Aizelin.Sail.SailRegTac Aizelin.Sail.SailMemPma.
Import Defs.
Local Open Scope Z_scope.

Lemma run_within_mmio_readable_none (addr: physaddr) (width: Z) (st: sstate) :
  st htif_tohost_base = None ->
  run (within_mmio_readable addr width) st = Some (false, st).
Proof.
  intros Hn. destruct addr as [a]. unfold within_mmio_readable, within_clint, within_sig, within_htif_readable, within_htif_writable.
  assert (E1: plat_have_clint = false) by reflexivity. assert (E2: plat_have_sig = false) by reflexivity.
  unfold or_boolM, and_boolM. rewrite E1, E2. cbv [negb not]. cbv iota. rsteps.
  assert (E3: get_config_rvfi tt = false) by reflexivity. rewrite E3. cbv iota. rsteps.
  rewrite Hn. cbv iota. rsteps. reflexivity.
Qed.
