(** * [update_mip] sans effet : l'hypothèse [Hmip] du pont d'interruption

    Dans la sortie Rocq du modèle, [plat_have_clint] et [plat_have_sig] valent [false] : [update_mip] ne lit ni [mtime], ni [mtimecmp], ni [msip] ; [machine_software_interrupt_pending] rend 0.
    Il écrit donc [mip := supported_interrupts_mask (mip avec le bit 3 à 0)].  Si [mip] est nul, c'est une écriture de la même valeur : [update_mip] ne change rien.

    - [update_mip_zero] : [st mip = zeros 32] entraîne [run (update_mip tt) st = Some (tt, st)] (c'est la condition [Hmip] de [SailStepIrq.try_pre_reduit]) ;
    - [Hmip_reset] : cette condition vaut à l'état du reset [st_m] (donc à tous les états de départ des témoins du mode Machine) ;
    - [Hmip_pu] : et à l'état User [st_pu] des témoins du mode Utilisateur.

    Axiomes : [functional_extensionality_dep] et ceux de [SailStepIrq], [SailResetWit], [SailStepWitU]. *)

From Stdlib Require Import ZArith List Lia FunctionalExtensionality.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailStepA Aizelin.Sail.SailStepIrq Aizelin.Sail.SailReset Aizelin.Sail.SailResetWit Aizelin.Sail.SailDecExecWitM
  Aizelin.Sail.SailStepWitU.
Import Defs.
Local Open Scope Z_scope.

Lemma supd_id (st: sstate) (r: register) : supd st r (st r) = st.
Proof.
  apply functional_extensionality_dep. intro r'. unfold supd. destruct (Arch.reg_eq r r') as [e|n].
  - subst. reflexivity.
  - reflexivity.
Qed.

Lemma update_mip_zero (st: sstate) : st mip = zeros 32 -> run (update_mip tt) st = Some (tt, st).
Proof.
  intros H. unfold update_mip. cbn.
  rewrite H.
  match goal with |- run _ ?s = _ =>
    assert (Es: s = st) by (apply functional_extensionality_dep; intro r'; unfold supd; destruct (Arch.reg_eq mip r') as [e|n]; [subst; cbn; rewrite H; apply mw_ext; vm_compute; reflexivity | reflexivity]);
    rewrite Es end.
  assert (Hn: neq_vec (zeros 32) (zeros 32) = false) by (vm_compute; reflexivity).
  rewrite H, Hn. reflexivity.
Qed.

Lemma st_m_mip : st_m mip = zeros 32.
Proof.
  rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. apply mw_ext. vm_compute. reflexivity.
Qed.

Lemma Hmip_reset : run (update_mip tt) st_m = Some (tt, st_m).
Proof. apply update_mip_zero, st_m_mip. Qed.

Lemma st_pu_mip : st_pu mip = zeros 32.
Proof.
  rewrite (st_pu_other mip ltac:(discriminate) ltac:(discriminate)), (st_u_other mip ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)).
  apply mw_ext. vm_compute. reflexivity.
Qed.

Lemma Hmip_pu : run (update_mip tt) st_pu = Some (tt, st_pu).
Proof. apply update_mip_zero, st_pu_mip. Qed.
