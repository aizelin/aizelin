(** * CSR : les registres PMP dans [csr_rel] et [pmp_csr_rel] comme conséquence

    Entrées de [csr_rel] pour la PMP : l'octet [n] de [pmpcfg_n] de Sail égale l'octet [n] de [pmpcfg0] de la
    spécification, et [pmpaddr_n[n]] égale [pmpaddrN] ([n < 4]) ; une entrée de plus dit que [pmpcfg0] de la
    spécification est légal (octets à 0 dans les bits 7 à 4 : pas de verrou, A à OFF ou TOR), ce que garantit
    [pmp_legal] à chaque écriture.

    [pmp_csr_rel_of_csr_rel] : [csr_rel] sur [csr_tblP] donne [SailPmpRel2.pmp_csr_rel].

    Ce qui n'est pas démontré : la conservation de ces entrées par les écritures de [pmpcfg0] / [pmpaddr0..3] (le
    modèle Sail verrouille et légalise : [pmpWriteCfg] garde le bit L et le bit haut de A que [pmp_legal] efface ;
    [pmpWriteAddr] ignore l'écriture d'une entrée verrouillée ou dont la suivante est TOR verrouillée).

    Axiomes : aucun (hors ceux des fonctions du modèle que les définitions mentionnent). *)

Set Default Timeout 300.
From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import coqutil.Map.Interface.
Require Import processor.PrivPlatform.
Require processor.PmpSpec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailPmpRel2 Aizelin.Sail.SailEquivCsr.
Import Defs.
Local Open Scope Z_scope.

Definition e_pcfg (n: nat) : csr_entry :=
  (fun st : sstate => uint (vec_access_dec (st pmpcfg_n) (Z.of_nat n)), fun cs => PmpSpec.pmp_cfg (r_pmpcfg0 cs) n).

Definition e_paddr (n: nat) : csr_entry :=
  (fun st : sstate => uint (vec_access_dec (st pmpaddr_n) (Z.of_nat n)),
   fun cs => PmpSpec.pmp_addr (r_pmpaddr0 cs) (r_pmpaddr1 cs) (r_pmpaddr2 cs) (r_pmpaddr3 cs) n).

Definition e_plegal : csr_entry := (fun _ : sstate => 0, fun cs => Z.land (r_pmpcfg0 cs) 4042322160).

(** Le bit L de l'octet 4 de [pmpcfg_n] est nul : l'entrée 3 n'est pas suivie d'une TOR verrouillée ([pmpWriteAddr]). *)
(** [r_pmpcfg0] tient sur 32 bits : [Z.shiftr z 32 = 0] (toujours vrai : [pmp_legal_range]). *)
Definition e_prange : csr_entry := (fun _ : sstate => 0, fun cs => Z.shiftr (r_pmpcfg0 cs) 32).

Definition e_pl4 : csr_entry :=
  (fun st : sstate => Z.shiftr (uint (vec_access_dec (st pmpcfg_n) 4)) 7, fun _ => 0).

(** 4042322160 = 0xF0F0F0F0. *)
Definition csr_tblP : list csr_entry :=
  e_pcfg 0 :: e_pcfg 1 :: e_pcfg 2 :: e_pcfg 3 :: e_paddr 0 :: e_paddr 1 :: e_paddr 2 :: e_paddr 3 :: e_plegal :: e_pl4 :: e_prange :: nil.

Lemma legal_bit4 (c: Z) (n: nat) : Z.land c 4042322160 = 0 -> (n < 4)%nat ->
  Z.testbit (PmpSpec.pmp_cfg c n) 4 = false.
Proof.
  intros H Hn. unfold PmpSpec.pmp_cfg.
  assert (Hb: Z.testbit (Z.land c 4042322160) (8 * Z.of_nat n + 4) = false) by (rewrite H; apply Z.bits_0).
  rewrite Z.land_spec in Hb.
  rewrite Z.land_spec, Z.shiftr_spec by lia.
  assert (Hm: Z.testbit 4042322160 (8 * Z.of_nat n + 4) = true).
  { destruct n as [|[|[|[|n]]]]; try (vm_compute; reflexivity). exfalso. lia. }
  rewrite Hm in Hb. rewrite Bool.andb_true_r in Hb.
  rewrite Z.add_comm. replace (4 + 8 * Z.of_nat n) with (8 * Z.of_nat n + 4) by lia. rewrite Hb.
  reflexivity.
Qed.

Theorem pmp_csr_rel_of_csr_rel (st: sstate) (cs: PrivRegs) : csr_rel csr_tblP st cs ->
  pmp_csr_rel st (r_pmpcfg0 cs) (r_pmpaddr0 cs) (r_pmpaddr1 cs) (r_pmpaddr2 cs) (r_pmpaddr3 cs).
Proof.
  intros H n Hn. split; [|split].
  - destruct n as [|[|[|[|n]]]]; try (exfalso; lia).
    + exact (H (e_pcfg 0) (or_introl eq_refl)).
    + exact (H (e_pcfg 1) (or_intror (or_introl eq_refl))).
    + exact (H (e_pcfg 2) (or_intror (or_intror (or_introl eq_refl)))).
    + exact (H (e_pcfg 3) (or_intror (or_intror (or_intror (or_introl eq_refl))))).
  - apply legal_bit4; [exact (eq_sym (H e_plegal ltac:(repeat (first [left; reflexivity | right])))) | exact Hn].
  - destruct n as [|[|[|[|n]]]]; try (exfalso; lia).
    + exact (H (e_paddr 0) ltac:(repeat (first [left; reflexivity | right]))).
    + exact (H (e_paddr 1) ltac:(repeat (first [left; reflexivity | right]))).
    + exact (H (e_paddr 2) ltac:(repeat (first [left; reflexivity | right]))).
    + exact (H (e_paddr 3) ltac:(repeat (first [left; reflexivity | right]))).
Qed.
