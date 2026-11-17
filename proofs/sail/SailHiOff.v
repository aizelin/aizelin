(** * Conservation de [pmp_hi_off] (entrées PMP 4 à 15 éteintes)

    [pmp_hi_off st] ne dépend que de [st pmpcfg_n] (octets 4 à 15, champ A à 00).  Il est conservé par tout pas qui laisse
    [pmpcfg_n] intact : les instructions sans CSR ([prot_same], [SailFrame]), les entrées en trap ([frame_trap]), [MRET] ([frame3]),
    les Zicsr dont l'écriture ne touche pas [pmpcfg_n] ([mscratch], [mepc], [mcause], [mtvec], [mstatus], [pmpaddr0..3]) et [pmpcfg0],
    dont l'écriture ne change que les octets 0 à 3 ([cfg4_acc_other]).

    Axiomes : ceux de [SailCsrInstCfg]. *)

Set Default Timeout 600.
From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailCsrGen Aizelin.Sail.SailCsrPmpCfgReg Aizelin.Sail.SailCsrInstCfg Aizelin.Sail.SailFrame Aizelin.Sail.SailTrapEq
  Aizelin.Sail.SailMretEq Aizelin.Sail.SailPmpDeny.
Import Defs.
Local Open Scope Z_scope.

Lemma hi_off_same (st st': sstate) : st' pmpcfg_n = st pmpcfg_n -> pmp_hi_off st -> pmp_hi_off st'.
Proof. intros E H n Hn. rewrite E. exact (H n Hn). Qed.

Lemma hi_off_prot_same (st st': sstate) : prot_same st st' -> pmp_hi_off st -> pmp_hi_off st'.
Proof. intros Hs. apply hi_off_same. exact (Hs _ prot_pmpcfg). Qed.

Lemma hi_off_trap (st st': sstate) : frame_trap st st' -> pmp_hi_off st -> pmp_hi_off st'.
Proof. intros Hf. apply hi_off_same. apply Hf; discriminate. Qed.

Lemma hi_off_frame3 (st st': sstate) : frame3 st st' -> pmp_hi_off st -> pmp_hi_off st'.
Proof. intros Hf. apply hi_off_same. apply Hf; discriminate. Qed.

Lemma hi_off_cfg4 (v: mword 32) (st: sstate) : pmp_hi_off st -> pmp_hi_off (cfg4 v st).
Proof.
  intros H n Hn. rewrite (cfg4_acc_other v st n ltac:(lia)). exact (H n Hn).
Qed.

(** [csr_res] : l'écriture [wst] conserve [pmp_hi_off], donc le résultat aussi. *)
Lemma hi_off_csr_res (rdv: sstate -> mword 32) (wst: sstate -> mword 32 -> sstate) (op: csrop) (v: mword 32) (rd: regidx) (isz: bool) (st: sstate) :
  (forall st v, pmp_hi_off st -> pmp_hi_off (wst st v)) -> pmp_hi_off st -> pmp_hi_off (csr_res rdv wst op v rd isz st).
Proof.
  intros Hw H. unfold csr_res. destruct op.
  - exact (hi_off_prot_same _ _ (prot_same_sset _ _ _) (Hw _ _ H)).
  - destruct isz.
    + exact (hi_off_prot_same _ _ (prot_same_sset _ _ _) H).
    + exact (hi_off_prot_same _ _ (prot_same_sset _ _ _) (Hw _ _ H)).
  - destruct isz.
    + exact (hi_off_prot_same _ _ (prot_same_sset _ _ _) H).
    + exact (hi_off_prot_same _ _ (prot_same_sset _ _ _) (Hw _ _ H)).
Qed.

(** Les CSR de la table autres que [pmpcfg0] n'écrivent pas [pmpcfg_n]. *)
Lemma hi_off_csr_res_other (rdv: sstate -> mword 32) (wst: sstate -> mword 32 -> sstate) (op: csrop) (v: mword 32) (rd: regidx) (isz: bool) (st: sstate) :
  (forall st v, wst st v pmpcfg_n = st pmpcfg_n) -> pmp_hi_off st -> pmp_hi_off (csr_res rdv wst op v rd isz st).
Proof.
  intros E. apply hi_off_csr_res. intros st0 v0. apply hi_off_same. exact (E st0 v0).
Qed.

(** [pmpcfg0] : l'écriture ne change que les octets 0 à 3. *)
Lemma hi_off_csr_res_cfg0 (rdv: sstate -> mword 32) (op: csrop) (v: mword 32) (rd: regidx) (isz: bool) (st: sstate) :
  pmp_hi_off st -> pmp_hi_off (csr_res rdv (fun (st: sstate) (v: mword 32) => cfg4 v st) op v rd isz st).
Proof. apply hi_off_csr_res. intros st0 v0. apply hi_off_cfg4. Qed.
