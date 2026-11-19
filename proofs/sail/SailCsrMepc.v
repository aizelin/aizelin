(** * CSR : [mepc] (0x341) dans le modèle Sail

    Sans l'extension [Zca] (le cœur n'a pas de jeu compressé), [legalize_xepc] et [align_pc] effacent les deux bits de
    poids faible : [apc].  [uint_apc] : [uint (apc x) = Z.land (uint x) (-4)], le [WARL] de [set_mepc] de la
    spécification.  Lecture : [read_CSR 0x341 = get_xepc Machine] rend [apc (mepc)] ; écriture : [set_xepc Machine v]
    écrit [apc v] dans [mepc] et rend [apc v].

    La sélection de la branche de [read_CSR] / [write_CSR] se fait en évaluant seulement les comparaisons de
    constantes ([sel]) : [vm_compute] sur la définition entière normaliserait aussi les opérations sur les mots
    inconnus.

    Axiomes : ceux des fonctions du modèle que les définitions mentionnent (voir [axiomes-modele.txt]). *)

Set Default Timeout 300.
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailBytes Aizelin.Sail.SailCsr.
Import Defs.
Local Open Scope Z_scope.

Ltac sel :=
  repeat multimatch goal with
  | |- context [eq_vec ?a ?b] =>
      let r := eval vm_compute in (eq_vec a b) in
      lazymatch r with
      | true => change (eq_vec a b) with true
      | false => change (eq_vec a b) with false
      end
  end; cbv iota beta.

Definition apc (x: mword 32) : mword 32 := update_subrange_vec_dec x 1 0 (zeros' (Z.sub 1 (Z.sub 0 1))).

Lemma uint_zeros_apc : uint (zeros' (Z.sub 1 (Z.sub 0 1)) : mword (Z.sub 1 (Z.sub 0 1))) = 0.
Proof. vm_compute. reflexivity. Qed.

Lemma uint_apc (x: mword 32) : uint (apc x) = Z.land (uint x) (-4).
Proof.
  unfold apc. rewrite (uint_update_sub x 1 0 (zeros' (Z.sub 1 (Z.sub 0 1)))) by lia.
  rewrite uint_zeros_apc. rewrite Z.shiftl_0_r, Z.lor_0_r.
  change (Z.lnot (Z.shiftl (Z.ones (1 - 0 + 1)) 0)) with (-4). reflexivity.
Qed.

Lemma apc_idem (x: mword 32) : apc (apc x) = apc x.
Proof.
  apply mw_ext. rewrite !uint_apc. rewrite <- Z.land_assoc, Z.land_diag. reflexivity.
Qed.

Lemma ce_Zca (st: sstate) : run (currentlyEnabled Ext_Zca) st = Some (false, st).
Proof. vm_compute. reflexivity. Qed.

Lemma hs_Zca (st: sstate) : run (hartSupports Ext_Zca) st = Some (false, st).
Proof. vm_compute. reflexivity. Qed.

Lemma run_align_pc (x: mword 32) (st: sstate) : run (align_pc x) st = Some (apc x, st).
Proof. unfold align_pc. rewrite run_bind, ce_Zca. cbv iota beta. reflexivity. Qed.

Lemma run_legalize_xepc (x: mword 32) (st: sstate) : run (legalize_xepc x) st = Some (apc x, st).
Proof. unfold legalize_xepc. rewrite run_bind, hs_Zca. cbv iota beta. reflexivity. Qed.

Lemma m341_read : read_CSR (Ox"341") = get_xepc Machine.
Proof. unfold read_CSR. sel. reflexivity. Qed.

Lemma m341_write (v: mword 32) : write_CSR (Ox"341") v = (set_xepc Machine v >>= fun w => returnM (Ok w)).
Proof. unfold write_CSR. sel. reflexivity. Qed.

Lemma run_read_mepc_bind {A} (f: mword 32 -> monad exception A) (st: sstate) :
  run (read_reg mepc >>= f) st = run (f (st mepc)) st.
Proof. rewrite run_bind. reflexivity. Qed.

Lemma run_get_xepc (st: sstate) : run (get_xepc Machine) st = Some (apc (st mepc), st).
Proof. unfold get_xepc. cbv iota. rewrite run_read_mepc_bind, run_align_pc. reflexivity. Qed.

Lemma run_set_xepc (v: mword 32) (st: sstate) :
  run (set_xepc Machine v >>= fun w => returnM (Ok w)) st = Some ((Ok (apc v) : result (mword 32) unit), supd st mepc (apc v)).
Proof.
  rewrite run_bind. unfold set_xepc. rewrite run_bind, run_legalize_xepc. cbv iota beta.
  rewrite run_write_reg_bind0, run_ret. cbv iota beta. rewrite run_ret. reflexivity.
Qed.
