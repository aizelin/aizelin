(** * Projections des écrivains de [PrivRegs] (lemmes engendrés)

    Pour chaque écrivain [set_<X>] ([mie], [mpie], [mprv], [tw], [mpp]) et chaque champ [r_<f>] : la valeur du champ après l'écriture.
    La base de réécriture [msk] les rassemble : [autorewrite with msk] évalue une projection de [wr_ms] sans déplier les écrivains.
    Fichier engendré par [scripts/sail-gen-ms-fields.py].

    Axiomes : aucun. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
Require Import processor.PrivPlatform.
Local Open Scope Z_scope.

Create HintDb msk.

Lemma set_mie_mscratch (r: PrivRegs) (v: Z) : r_mscratch (set_mie r v) = r_mscratch r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mie_mscratch : msk.

Lemma set_mie_mepc (r: PrivRegs) (v: Z) : r_mepc (set_mie r v) = r_mepc r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mie_mepc : msk.

Lemma set_mie_mtval (r: PrivRegs) (v: Z) : r_mtval (set_mie r v) = r_mtval r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mie_mtval : msk.

Lemma set_mie_mtvb (r: PrivRegs) (v: Z) : r_mtvb (set_mie r v) = r_mtvb r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mie_mtvb : msk.

Lemma set_mie_mtvm (r: PrivRegs) (v: Z) : r_mtvm (set_mie r v) = r_mtvm r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mie_mtvm : msk.

Lemma set_mie_mcc (r: PrivRegs) (v: Z) : r_mcc (set_mie r v) = r_mcc r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mie_mcc : msk.

Lemma set_mie_mci (r: PrivRegs) (v: Z) : r_mci (set_mie r v) = r_mci r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mie_mci : msk.

Lemma set_mie_mie (r: PrivRegs) (v: Z) : r_mie (set_mie r v) = v. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mie_mie : msk.

Lemma set_mie_mpie (r: PrivRegs) (v: Z) : r_mpie (set_mie r v) = r_mpie r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mie_mpie : msk.

Lemma set_mie_mpp (r: PrivRegs) (v: Z) : r_mpp (set_mie r v) = r_mpp r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mie_mpp : msk.

Lemma set_mie_mtie (r: PrivRegs) (v: Z) : r_mtie (set_mie r v) = r_mtie r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mie_mtie : msk.

Lemma set_mie_msie (r: PrivRegs) (v: Z) : r_msie (set_mie r v) = r_msie r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mie_msie : msk.

Lemma set_mie_meie (r: PrivRegs) (v: Z) : r_meie (set_mie r v) = r_meie r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mie_meie : msk.

Lemma set_mie_msip (r: PrivRegs) (v: Z) : r_msip (set_mie r v) = r_msip r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mie_msip : msk.

Lemma set_mie_pmpcfg0 (r: PrivRegs) (v: Z) : r_pmpcfg0 (set_mie r v) = r_pmpcfg0 r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mie_pmpcfg0 : msk.

Lemma set_mie_pmpaddr0 (r: PrivRegs) (v: Z) : r_pmpaddr0 (set_mie r v) = r_pmpaddr0 r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mie_pmpaddr0 : msk.

Lemma set_mie_pmpaddr1 (r: PrivRegs) (v: Z) : r_pmpaddr1 (set_mie r v) = r_pmpaddr1 r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mie_pmpaddr1 : msk.

Lemma set_mie_pmpaddr2 (r: PrivRegs) (v: Z) : r_pmpaddr2 (set_mie r v) = r_pmpaddr2 r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mie_pmpaddr2 : msk.

Lemma set_mie_pmpaddr3 (r: PrivRegs) (v: Z) : r_pmpaddr3 (set_mie r v) = r_pmpaddr3 r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mie_pmpaddr3 : msk.

Lemma set_mie_tw (r: PrivRegs) (v: Z) : r_tw (set_mie r v) = r_tw r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mie_tw : msk.

Lemma set_mie_mprv (r: PrivRegs) (v: Z) : r_mprv (set_mie r v) = r_mprv r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mie_mprv : msk.

Lemma set_mpie_mscratch (r: PrivRegs) (v: Z) : r_mscratch (set_mpie r v) = r_mscratch r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mpie_mscratch : msk.

Lemma set_mpie_mepc (r: PrivRegs) (v: Z) : r_mepc (set_mpie r v) = r_mepc r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mpie_mepc : msk.

Lemma set_mpie_mtval (r: PrivRegs) (v: Z) : r_mtval (set_mpie r v) = r_mtval r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mpie_mtval : msk.

Lemma set_mpie_mtvb (r: PrivRegs) (v: Z) : r_mtvb (set_mpie r v) = r_mtvb r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mpie_mtvb : msk.

Lemma set_mpie_mtvm (r: PrivRegs) (v: Z) : r_mtvm (set_mpie r v) = r_mtvm r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mpie_mtvm : msk.

Lemma set_mpie_mcc (r: PrivRegs) (v: Z) : r_mcc (set_mpie r v) = r_mcc r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mpie_mcc : msk.

Lemma set_mpie_mci (r: PrivRegs) (v: Z) : r_mci (set_mpie r v) = r_mci r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mpie_mci : msk.

Lemma set_mpie_mie (r: PrivRegs) (v: Z) : r_mie (set_mpie r v) = r_mie r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mpie_mie : msk.

Lemma set_mpie_mpie (r: PrivRegs) (v: Z) : r_mpie (set_mpie r v) = v. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mpie_mpie : msk.

Lemma set_mpie_mpp (r: PrivRegs) (v: Z) : r_mpp (set_mpie r v) = r_mpp r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mpie_mpp : msk.

Lemma set_mpie_mtie (r: PrivRegs) (v: Z) : r_mtie (set_mpie r v) = r_mtie r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mpie_mtie : msk.

Lemma set_mpie_msie (r: PrivRegs) (v: Z) : r_msie (set_mpie r v) = r_msie r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mpie_msie : msk.

Lemma set_mpie_meie (r: PrivRegs) (v: Z) : r_meie (set_mpie r v) = r_meie r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mpie_meie : msk.

Lemma set_mpie_msip (r: PrivRegs) (v: Z) : r_msip (set_mpie r v) = r_msip r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mpie_msip : msk.

Lemma set_mpie_pmpcfg0 (r: PrivRegs) (v: Z) : r_pmpcfg0 (set_mpie r v) = r_pmpcfg0 r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mpie_pmpcfg0 : msk.

Lemma set_mpie_pmpaddr0 (r: PrivRegs) (v: Z) : r_pmpaddr0 (set_mpie r v) = r_pmpaddr0 r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mpie_pmpaddr0 : msk.

Lemma set_mpie_pmpaddr1 (r: PrivRegs) (v: Z) : r_pmpaddr1 (set_mpie r v) = r_pmpaddr1 r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mpie_pmpaddr1 : msk.

Lemma set_mpie_pmpaddr2 (r: PrivRegs) (v: Z) : r_pmpaddr2 (set_mpie r v) = r_pmpaddr2 r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mpie_pmpaddr2 : msk.

Lemma set_mpie_pmpaddr3 (r: PrivRegs) (v: Z) : r_pmpaddr3 (set_mpie r v) = r_pmpaddr3 r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mpie_pmpaddr3 : msk.

Lemma set_mpie_tw (r: PrivRegs) (v: Z) : r_tw (set_mpie r v) = r_tw r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mpie_tw : msk.

Lemma set_mpie_mprv (r: PrivRegs) (v: Z) : r_mprv (set_mpie r v) = r_mprv r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mpie_mprv : msk.

Lemma set_mprv_mscratch (r: PrivRegs) (v: Z) : r_mscratch (set_mprv r v) = r_mscratch r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mprv_mscratch : msk.

Lemma set_mprv_mepc (r: PrivRegs) (v: Z) : r_mepc (set_mprv r v) = r_mepc r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mprv_mepc : msk.

Lemma set_mprv_mtval (r: PrivRegs) (v: Z) : r_mtval (set_mprv r v) = r_mtval r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mprv_mtval : msk.

Lemma set_mprv_mtvb (r: PrivRegs) (v: Z) : r_mtvb (set_mprv r v) = r_mtvb r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mprv_mtvb : msk.

Lemma set_mprv_mtvm (r: PrivRegs) (v: Z) : r_mtvm (set_mprv r v) = r_mtvm r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mprv_mtvm : msk.

Lemma set_mprv_mcc (r: PrivRegs) (v: Z) : r_mcc (set_mprv r v) = r_mcc r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mprv_mcc : msk.

Lemma set_mprv_mci (r: PrivRegs) (v: Z) : r_mci (set_mprv r v) = r_mci r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mprv_mci : msk.

Lemma set_mprv_mie (r: PrivRegs) (v: Z) : r_mie (set_mprv r v) = r_mie r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mprv_mie : msk.

Lemma set_mprv_mpie (r: PrivRegs) (v: Z) : r_mpie (set_mprv r v) = r_mpie r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mprv_mpie : msk.

Lemma set_mprv_mpp (r: PrivRegs) (v: Z) : r_mpp (set_mprv r v) = r_mpp r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mprv_mpp : msk.

Lemma set_mprv_mtie (r: PrivRegs) (v: Z) : r_mtie (set_mprv r v) = r_mtie r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mprv_mtie : msk.

Lemma set_mprv_msie (r: PrivRegs) (v: Z) : r_msie (set_mprv r v) = r_msie r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mprv_msie : msk.

Lemma set_mprv_meie (r: PrivRegs) (v: Z) : r_meie (set_mprv r v) = r_meie r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mprv_meie : msk.

Lemma set_mprv_msip (r: PrivRegs) (v: Z) : r_msip (set_mprv r v) = r_msip r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mprv_msip : msk.

Lemma set_mprv_pmpcfg0 (r: PrivRegs) (v: Z) : r_pmpcfg0 (set_mprv r v) = r_pmpcfg0 r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mprv_pmpcfg0 : msk.

Lemma set_mprv_pmpaddr0 (r: PrivRegs) (v: Z) : r_pmpaddr0 (set_mprv r v) = r_pmpaddr0 r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mprv_pmpaddr0 : msk.

Lemma set_mprv_pmpaddr1 (r: PrivRegs) (v: Z) : r_pmpaddr1 (set_mprv r v) = r_pmpaddr1 r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mprv_pmpaddr1 : msk.

Lemma set_mprv_pmpaddr2 (r: PrivRegs) (v: Z) : r_pmpaddr2 (set_mprv r v) = r_pmpaddr2 r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mprv_pmpaddr2 : msk.

Lemma set_mprv_pmpaddr3 (r: PrivRegs) (v: Z) : r_pmpaddr3 (set_mprv r v) = r_pmpaddr3 r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mprv_pmpaddr3 : msk.

Lemma set_mprv_tw (r: PrivRegs) (v: Z) : r_tw (set_mprv r v) = r_tw r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mprv_tw : msk.

Lemma set_mprv_mprv (r: PrivRegs) (v: Z) : r_mprv (set_mprv r v) = v. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_mprv_mprv : msk.

Lemma set_tw_mscratch (r: PrivRegs) (v: Z) : r_mscratch (set_tw r v) = r_mscratch r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_tw_mscratch : msk.

Lemma set_tw_mepc (r: PrivRegs) (v: Z) : r_mepc (set_tw r v) = r_mepc r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_tw_mepc : msk.

Lemma set_tw_mtval (r: PrivRegs) (v: Z) : r_mtval (set_tw r v) = r_mtval r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_tw_mtval : msk.

Lemma set_tw_mtvb (r: PrivRegs) (v: Z) : r_mtvb (set_tw r v) = r_mtvb r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_tw_mtvb : msk.

Lemma set_tw_mtvm (r: PrivRegs) (v: Z) : r_mtvm (set_tw r v) = r_mtvm r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_tw_mtvm : msk.

Lemma set_tw_mcc (r: PrivRegs) (v: Z) : r_mcc (set_tw r v) = r_mcc r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_tw_mcc : msk.

Lemma set_tw_mci (r: PrivRegs) (v: Z) : r_mci (set_tw r v) = r_mci r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_tw_mci : msk.

Lemma set_tw_mie (r: PrivRegs) (v: Z) : r_mie (set_tw r v) = r_mie r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_tw_mie : msk.

Lemma set_tw_mpie (r: PrivRegs) (v: Z) : r_mpie (set_tw r v) = r_mpie r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_tw_mpie : msk.

Lemma set_tw_mpp (r: PrivRegs) (v: Z) : r_mpp (set_tw r v) = r_mpp r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_tw_mpp : msk.

Lemma set_tw_mtie (r: PrivRegs) (v: Z) : r_mtie (set_tw r v) = r_mtie r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_tw_mtie : msk.

Lemma set_tw_msie (r: PrivRegs) (v: Z) : r_msie (set_tw r v) = r_msie r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_tw_msie : msk.

Lemma set_tw_meie (r: PrivRegs) (v: Z) : r_meie (set_tw r v) = r_meie r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_tw_meie : msk.

Lemma set_tw_msip (r: PrivRegs) (v: Z) : r_msip (set_tw r v) = r_msip r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_tw_msip : msk.

Lemma set_tw_pmpcfg0 (r: PrivRegs) (v: Z) : r_pmpcfg0 (set_tw r v) = r_pmpcfg0 r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_tw_pmpcfg0 : msk.

Lemma set_tw_pmpaddr0 (r: PrivRegs) (v: Z) : r_pmpaddr0 (set_tw r v) = r_pmpaddr0 r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_tw_pmpaddr0 : msk.

Lemma set_tw_pmpaddr1 (r: PrivRegs) (v: Z) : r_pmpaddr1 (set_tw r v) = r_pmpaddr1 r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_tw_pmpaddr1 : msk.

Lemma set_tw_pmpaddr2 (r: PrivRegs) (v: Z) : r_pmpaddr2 (set_tw r v) = r_pmpaddr2 r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_tw_pmpaddr2 : msk.

Lemma set_tw_pmpaddr3 (r: PrivRegs) (v: Z) : r_pmpaddr3 (set_tw r v) = r_pmpaddr3 r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_tw_pmpaddr3 : msk.

Lemma set_tw_tw (r: PrivRegs) (v: Z) : r_tw (set_tw r v) = v. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_tw_tw : msk.

Lemma set_tw_mprv (r: PrivRegs) (v: Z) : r_mprv (set_tw r v) = r_mprv r. Proof. reflexivity. Qed.
#[global] Hint Rewrite set_tw_mprv : msk.

Lemma set_mpp_mscratch (r: PrivRegs) (v: Z) : r_mscratch (set_mpp r v) = r_mscratch r.
Proof. unfold set_mpp. destruct (orb (Z.eqb v 0) (Z.eqb v 3)); reflexivity. Qed.
#[global] Hint Rewrite set_mpp_mscratch : msk.

Lemma set_mpp_mepc (r: PrivRegs) (v: Z) : r_mepc (set_mpp r v) = r_mepc r.
Proof. unfold set_mpp. destruct (orb (Z.eqb v 0) (Z.eqb v 3)); reflexivity. Qed.
#[global] Hint Rewrite set_mpp_mepc : msk.

Lemma set_mpp_mtval (r: PrivRegs) (v: Z) : r_mtval (set_mpp r v) = r_mtval r.
Proof. unfold set_mpp. destruct (orb (Z.eqb v 0) (Z.eqb v 3)); reflexivity. Qed.
#[global] Hint Rewrite set_mpp_mtval : msk.

Lemma set_mpp_mtvb (r: PrivRegs) (v: Z) : r_mtvb (set_mpp r v) = r_mtvb r.
Proof. unfold set_mpp. destruct (orb (Z.eqb v 0) (Z.eqb v 3)); reflexivity. Qed.
#[global] Hint Rewrite set_mpp_mtvb : msk.

Lemma set_mpp_mtvm (r: PrivRegs) (v: Z) : r_mtvm (set_mpp r v) = r_mtvm r.
Proof. unfold set_mpp. destruct (orb (Z.eqb v 0) (Z.eqb v 3)); reflexivity. Qed.
#[global] Hint Rewrite set_mpp_mtvm : msk.

Lemma set_mpp_mcc (r: PrivRegs) (v: Z) : r_mcc (set_mpp r v) = r_mcc r.
Proof. unfold set_mpp. destruct (orb (Z.eqb v 0) (Z.eqb v 3)); reflexivity. Qed.
#[global] Hint Rewrite set_mpp_mcc : msk.

Lemma set_mpp_mci (r: PrivRegs) (v: Z) : r_mci (set_mpp r v) = r_mci r.
Proof. unfold set_mpp. destruct (orb (Z.eqb v 0) (Z.eqb v 3)); reflexivity. Qed.
#[global] Hint Rewrite set_mpp_mci : msk.

Lemma set_mpp_mie (r: PrivRegs) (v: Z) : r_mie (set_mpp r v) = r_mie r.
Proof. unfold set_mpp. destruct (orb (Z.eqb v 0) (Z.eqb v 3)); reflexivity. Qed.
#[global] Hint Rewrite set_mpp_mie : msk.

Lemma set_mpp_mpie (r: PrivRegs) (v: Z) : r_mpie (set_mpp r v) = r_mpie r.
Proof. unfold set_mpp. destruct (orb (Z.eqb v 0) (Z.eqb v 3)); reflexivity. Qed.
#[global] Hint Rewrite set_mpp_mpie : msk.

Lemma set_mpp_mpp (r: PrivRegs) (v: Z) : r_mpp (set_mpp r v) = if orb (Z.eqb v 0) (Z.eqb v 3) then v else r_mpp r.
Proof. unfold set_mpp. destruct (orb (Z.eqb v 0) (Z.eqb v 3)); reflexivity. Qed.
#[global] Hint Rewrite set_mpp_mpp : msk.

Lemma set_mpp_mtie (r: PrivRegs) (v: Z) : r_mtie (set_mpp r v) = r_mtie r.
Proof. unfold set_mpp. destruct (orb (Z.eqb v 0) (Z.eqb v 3)); reflexivity. Qed.
#[global] Hint Rewrite set_mpp_mtie : msk.

Lemma set_mpp_msie (r: PrivRegs) (v: Z) : r_msie (set_mpp r v) = r_msie r.
Proof. unfold set_mpp. destruct (orb (Z.eqb v 0) (Z.eqb v 3)); reflexivity. Qed.
#[global] Hint Rewrite set_mpp_msie : msk.

Lemma set_mpp_meie (r: PrivRegs) (v: Z) : r_meie (set_mpp r v) = r_meie r.
Proof. unfold set_mpp. destruct (orb (Z.eqb v 0) (Z.eqb v 3)); reflexivity. Qed.
#[global] Hint Rewrite set_mpp_meie : msk.

Lemma set_mpp_msip (r: PrivRegs) (v: Z) : r_msip (set_mpp r v) = r_msip r.
Proof. unfold set_mpp. destruct (orb (Z.eqb v 0) (Z.eqb v 3)); reflexivity. Qed.
#[global] Hint Rewrite set_mpp_msip : msk.

Lemma set_mpp_pmpcfg0 (r: PrivRegs) (v: Z) : r_pmpcfg0 (set_mpp r v) = r_pmpcfg0 r.
Proof. unfold set_mpp. destruct (orb (Z.eqb v 0) (Z.eqb v 3)); reflexivity. Qed.
#[global] Hint Rewrite set_mpp_pmpcfg0 : msk.

Lemma set_mpp_pmpaddr0 (r: PrivRegs) (v: Z) : r_pmpaddr0 (set_mpp r v) = r_pmpaddr0 r.
Proof. unfold set_mpp. destruct (orb (Z.eqb v 0) (Z.eqb v 3)); reflexivity. Qed.
#[global] Hint Rewrite set_mpp_pmpaddr0 : msk.

Lemma set_mpp_pmpaddr1 (r: PrivRegs) (v: Z) : r_pmpaddr1 (set_mpp r v) = r_pmpaddr1 r.
Proof. unfold set_mpp. destruct (orb (Z.eqb v 0) (Z.eqb v 3)); reflexivity. Qed.
#[global] Hint Rewrite set_mpp_pmpaddr1 : msk.

Lemma set_mpp_pmpaddr2 (r: PrivRegs) (v: Z) : r_pmpaddr2 (set_mpp r v) = r_pmpaddr2 r.
Proof. unfold set_mpp. destruct (orb (Z.eqb v 0) (Z.eqb v 3)); reflexivity. Qed.
#[global] Hint Rewrite set_mpp_pmpaddr2 : msk.

Lemma set_mpp_pmpaddr3 (r: PrivRegs) (v: Z) : r_pmpaddr3 (set_mpp r v) = r_pmpaddr3 r.
Proof. unfold set_mpp. destruct (orb (Z.eqb v 0) (Z.eqb v 3)); reflexivity. Qed.
#[global] Hint Rewrite set_mpp_pmpaddr3 : msk.

Lemma set_mpp_tw (r: PrivRegs) (v: Z) : r_tw (set_mpp r v) = r_tw r.
Proof. unfold set_mpp. destruct (orb (Z.eqb v 0) (Z.eqb v 3)); reflexivity. Qed.
#[global] Hint Rewrite set_mpp_tw : msk.

Lemma set_mpp_mprv (r: PrivRegs) (v: Z) : r_mprv (set_mpp r v) = r_mprv r.
Proof. unfold set_mpp. destruct (orb (Z.eqb v 0) (Z.eqb v 3)); reflexivity. Qed.
#[global] Hint Rewrite set_mpp_mprv : msk.
