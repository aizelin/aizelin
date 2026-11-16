(** * Lemme de cadre sur la monade libre de Sail

    [nw prot m] : aucune écriture de registre de [m] ne vise un registre protégé, quelles que soient les valeurs lues
    (les autres effets, mémoire, messages, échecs, sont acceptés avec toute réponse).  [nw] se propage par [bind]
    ([nw_bind]) ; [nw_run] : si [nw prot m] et [runG m st = Some (a, st')], les registres protégés de [st'] sont ceux
    de [st].  [prot] : les registres que lit [csr_rel] ([csr_tblA]), [mst_rel], [mtv_rel], et [cur_privilege], [misa],
    [mstatus], [mtvec].

    Axiomes : aucun. *)

Set Default Timeout 300.
From Stdlib Require Import ZArith Lia List Bool.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailJump Aizelin.Sail.SailRunMem
  Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailCsrPmp Aizelin.Sail.SailCsrInst Aizelin.Sail.SailPmpRel2 Aizelin.Sail.SailMretEq Aizelin.Sail.SailTrapEq.
Require Import processor.PrivPlatform.
Import Defs.
Local Open Scope Z_scope.

(** Registres protégés. *)
Definition prot (r: register) : Prop :=
  r = pmpcfg_n \/ r = pmpaddr_n \/ r = mscratch \/ r = mtval \/ r = mepc \/ r = mcause \/ r = mtvec \/ r = mstatus
  \/ r = misa \/ r = cur_privilege.

Fixpoint nw {E A: Type} (m: monad E A) : Prop :=
  match m with
  | Interface.Ret a => True
  | Interface.Next o k =>
      match o in (Interface.outcome _ T) return (T -> monad E A) -> Prop with
      | Interface.RegRead r _ => fun k => forall v, nw (k v)
      | Interface.RegWrite r _ v => fun k => ~ prot r /\ nw (k tt)
      | _ => fun k => forall x, nw (k x)
      end k
  end.

Lemma nw_ret {E A} (a: A) : nw (returnm a : monad E A).
Proof. exact I. Qed.

Lemma nw_bind {E A B} (m: monad E A) (f: A -> monad E B) : nw m -> (forall a, nw (f a)) -> nw (m >>= f).
Proof.
  unfold bind. induction m as [a | T o k IH]; intros Hm Hf.
  - exact (Hf a).
  - cbn [Interface.iMon_bind nw] in *. destruct o; try (intros x; apply IH; [apply Hm | exact Hf]);
      (split; [apply Hm | apply IH; [apply Hm | exact Hf]]).
Qed.

Lemma nw_bind0 {E A} (m: monad E unit) (n: monad E A) : nw m -> nw n -> nw (m >> n).
Proof. intros Hm Hn. unfold bind0. apply nw_bind; [exact Hm | intros _; exact Hn]. Qed.

(** [nw] garantit la conservation des registres protégés par [runG]. *)
Lemma nw_runG {E A} (m: monad E A) (st st': sstate) (a: A) :
  nw m -> runG m st = Some (a, st') -> forall r, prot r -> st' r = st r.
Proof.
  revert st. induction m as [a0 | T o k IH]; intros st Hn H r Hr.
  - cbn in H. inversion H; subst. reflexivity.
  - cbn [runG nw] in *. destruct o; try discriminate.
    + exact (IH _ _ (Hn _) H r Hr).
    + destruct Hn as [Hn1 Hn2]. rewrite (IH _ _ Hn2 H r Hr). apply supd_other. intros E'. apply Hn1. subst. exact Hr.
    + exact (IH _ _ (Hn _) H r Hr).
Qed.

Lemma nw_run {A} (m: monad exception A) (st st': sstate) (a: A) :
  nw m -> run m st = Some (a, st') -> forall r, prot r -> st' r = st r.
Proof. intros Hn H. rewrite run_runG in H. exact (nw_runG m st st' a Hn H). Qed.

(** Lecture et écriture des registres entiers. *)
Ltac not_prot := unfold prot; let Hp := fresh "Hp" in intro Hp; repeat (destruct Hp as [Hp|Hp]); try discriminate Hp.
Ltac nwleaf := cbn [nw]; repeat first [ exact I | intro | (split; [not_prot | ]) ].

Lemma nw_rX n : nw (rX (Regno n)).
Proof.
  unfold rX. repeat (match goal with |- context [if ?c then _ else _] => destruct c end); nwleaf.
Qed.

Lemma nw_wX n v : nw (wX (Regno n) v).
Proof.
  unfold wX. repeat (match goal with |- context [if ?c then _ else _] => destruct c end); nwleaf.
Qed.

Lemma nw_rX_bits r : nw (rX_bits r).
Proof. destruct r as [i]. apply nw_rX. Qed.

Lemma nw_wX_bits r v : nw (wX_bits r v).
Proof. destruct r as [i]. apply nw_wX. Qed.

Lemma nw_read {E} (r: register) : nw (read_reg r : monad E (Arch.reg_type r)).
Proof. cbn [nw]. intros v. exact I. Qed.

Lemma nw_write {E} (r: register) (v: Arch.reg_type r) : ~ prot r -> nw (write_reg r v : monad E unit).
Proof. intros H. cbn [nw]. split; [exact H | exact I]. Qed.

Ltac nwi := repeat (first [ apply nw_bind0 | apply nw_bind | apply nw_rX_bits | apply nw_wX_bits | apply nw_ret | intro
                          | match goal with |- nw (match ?x with _ => _ end) => destruct x end
                          | match goal with |- nw (if ?c then _ else _) => destruct c end ]).

Lemma nw_RTYPE rs2 rs1 rd op : nw (execute_RTYPE rs2 rs1 rd op).
Proof. unfold execute_RTYPE. nwi. Qed.

Lemma nw_ITYPE imm rs1 rd op : nw (execute_ITYPE imm rs1 rd op).
Proof. unfold execute_ITYPE. nwi. Qed.

Lemma nw_SHIFTIOP sh rs1 rd op : nw (execute_SHIFTIOP sh rs1 rd op).
Proof. unfold execute_SHIFTIOP. nwi. Qed.

Lemma nw_UTYPE imm rd op : nw (execute_UTYPE imm rd op).
Proof. unfold execute_UTYPE. nwi. Qed.

Lemma nw_snp pc : nw (set_next_pc pc).
Proof. unfold set_next_pc. cbv zeta. apply nw_bind0; [apply nw_write; not_prot | apply nw_ret]. Qed.

Lemma nw_MUL rs2 rs1 rd mop : nw (execute_MUL rs2 rs1 rd mop).
Proof. unfold execute_MUL. nwi. Qed.
Lemma nw_DIV rs2 rs1 rd u : nw (execute_DIV rs2 rs1 rd u).
Proof. unfold execute_DIV. nwi. Qed.
Lemma nw_REM rs2 rs1 rd u : nw (execute_REM rs2 rs1 rd u).
Proof. unfold execute_REM. nwi. Qed.
Lemma nw_try_catch {E1 E2 A} (m: monad E1 A) (h: E1 -> monad E2 A) : nw m -> (forall e, nw (h e)) -> nw (try_catch m h).
Proof.
  induction m as [a | T o k IH]; intros Hm Hh.
  - exact I.
  - cbn [try_catch nw] in *. destruct o; cbn in *; try (intros; apply IH; [apply Hm | exact Hh]);
      first [ exact (Hh _) | (split; [apply Hm | apply IH; [apply Hm | exact Hh]]) ].
Qed.

Lemma nw_throw {E A} (e: E) : nw (throw e : monad E A).
Proof. cbn [nw]. intros x. exact I. Qed.

Lemma nw_liftR {R E A} (m: monad E A) : nw m -> nw (liftR m : monadR R E A).
Proof. intros H. unfold liftR. apply nw_try_catch; [exact H | intros e; apply nw_throw]. Qed.

Lemma nw_catch_early_return {A E} (m: monadR A E A) : nw m -> nw (catch_early_return m).
Proof.
  intros H. unfold catch_early_return. apply nw_try_catch; [exact H|].
  intros [a|e]; [apply nw_ret | apply nw_throw].
Qed.

Lemma nw_assert_exp c msg : nw (E := exception) (assert_exp c msg).
Proof. unfold assert_exp. destruct c; [apply nw_ret | cbn [nw]; intros x; destruct x]. Qed.

Ltac nwj := repeat (first [ apply nw_bind0 | apply nw_bind | apply nw_liftR | apply nw_ret | intro | apply nw_assert_exp
                | apply nw_snp | (apply nw_write; not_prot)
                | match goal with |- nw (match ?x with _ => _ end) => destruct x end
                | match goal with |- nw (if ?c then _ else _) => destruct c end ]).

Lemma nw_jump_to t : nw (jump_to t).
Proof. unfold jump_to. apply nw_catch_early_return. nwj. Qed.

Lemma nw_get_next_pc : nw (get_next_pc tt).
Proof. unfold get_next_pc. apply nw_read. Qed.

Lemma ce_Zicfilp' : currentlyEnabled Ext_Zicfilp = returnM false. Proof. reflexivity. Qed.

Lemma nw_update_elp rs1 : nw (update_elp_state rs1).
Proof. unfold update_elp_state. rewrite ce_Zicfilp'. apply nw_bind; [apply nw_ret | intros [|]; [apply nw_write; not_prot | apply nw_ret]]. Qed.

Ltac nwk := repeat (first [ apply nw_bind0 | apply nw_bind | apply nw_liftR | apply nw_ret | intro | apply nw_assert_exp
                | apply nw_snp | (apply nw_write; not_prot) | apply nw_rX_bits | apply nw_wX_bits | apply nw_jump_to
                | apply nw_get_next_pc | apply nw_update_elp | apply nw_read
                | match goal with |- nw (match ?x with _ => _ end) => destruct x end
                | match goal with |- nw (if ?c then _ else _) => destruct c end ]).

Lemma nw_BTYPE imm rs2 rs1 op : nw (execute_BTYPE imm rs2 rs1 op).
Proof. unfold execute_BTYPE. nwk. Qed.
Lemma nw_JAL imm rd : nw (execute_JAL imm rd).
Proof. unfold execute_JAL. nwk. Qed.
Lemma nw_JALR imm rs1 rd : nw (execute_JALR imm rs1 rd).
Proof. unfold execute_JALR. nwk. Qed.
Lemma nw_FENCEI f rs1 rd : nw (execute_FENCEI f rs1 rd).
Proof. unfold execute_FENCEI. nwk. Qed.
Lemma nw_FENCE a b c d e : nw (execute_FENCE a b c d e).
Proof. unfold execute_FENCE. nwk. Qed.

Lemma nw_FENCE_TSO : nw (execute_FENCE_TSO tt).
Proof. unfold execute_FENCE_TSO. nwk. Qed.

Lemma nw_runm {E A} (m: monad E A) (ms ms': mstate) (a: A) :
  nw m -> runm m ms = Some (a, ms') -> forall r, prot r -> fst ms' r = fst ms r.
Proof.
  revert ms. induction m as [a0 | T o k IH]; intros ms Hn H r Hr.
  - cbn in H. inversion H; subst. reflexivity.
  - cbn [runm nw] in *. destruct o; try discriminate;
      first [ exact (IH _ _ (Hn _) H r Hr)
            | (destruct Hn as [Hn1 Hn2]; rewrite (IH _ _ Hn2 H r Hr); cbn [fst]; apply supd_other; intros E'; apply Hn1; subst; exact Hr) ].
Qed.


(** Les relations d'état que lisent les théorèmes sont sur les registres protégés seulement. *)
Definition prot_same (st st': sstate) : Prop := forall r, prot r -> st' r = st r.

Lemma prot_pmpcfg : prot pmpcfg_n. Proof. unfold prot; tauto. Qed.
Lemma prot_pmpaddr : prot pmpaddr_n. Proof. unfold prot; tauto. Qed.
Lemma prot_mscratch : prot mscratch. Proof. unfold prot; tauto. Qed.
Lemma prot_mtval : prot mtval. Proof. unfold prot; tauto. Qed.
Lemma prot_mepc : prot mepc. Proof. unfold prot; tauto. Qed.
Lemma prot_mcause : prot mcause. Proof. unfold prot; tauto. Qed.
Lemma prot_mtvec : prot mtvec. Proof. unfold prot; tauto. Qed.
Lemma prot_mstatus : prot mstatus. Proof. unfold prot; tauto. Qed.
Lemma prot_misa : prot misa. Proof. unfold prot; tauto. Qed.
Lemma prot_priv : prot cur_privilege. Proof. unfold prot; tauto. Qed.

Lemma csr_rel_frame st st' cs : prot_same st st' -> csr_rel csr_tblA st cs -> csr_rel csr_tblA st' cs.
Proof.
  intros Hf H e He. pose proof (H e He) as Hh. cbn [csr_tblA In] in He.
  repeat (destruct He as [<-|He]); try contradiction;
    (cbn -[apc] in Hh |- *;
     repeat (first [ rewrite (Hf _ prot_pmpcfg) | rewrite (Hf _ prot_pmpaddr) | rewrite (Hf _ prot_mscratch)
                   | rewrite (Hf _ prot_mtval) | rewrite (Hf _ prot_mepc) | rewrite (Hf _ prot_mcause) ]); exact Hh).
Qed.

Lemma pmp_csr_rel_frame st st' c a0 a1 a2 a3 : prot_same st st' -> pmp_csr_rel st c a0 a1 a2 a3 -> pmp_csr_rel st' c a0 a1 a2 a3.
Proof.
  intros Hf H n Hn. destruct (H n Hn) as (H1 & H2 & H3). rewrite (Hf _ prot_pmpcfg), (Hf _ prot_pmpaddr). exact (conj H1 (conj H2 H3)).
Qed.

Lemma mst_rel_frame st st' cs : prot_same st st' -> mst_rel st cs -> mst_rel st' cs.
Proof. intros Hf H. unfold mst_rel in *. rewrite (Hf _ prot_mstatus). exact H. Qed.

Lemma mtv_rel_frame st st' cs : prot_same st st' -> mtv_rel st cs -> mtv_rel st' cs.
Proof. intros Hf H. unfold mtv_rel in *. rewrite (Hf _ prot_mtvec). exact H. Qed.

(** Application : les instructions de calcul conservent toutes ces relations (même [cs]). *)
Theorem frame_RTYPE rs2 rs1 rd op st st' (cs: PrivRegs) :
  run (execute_RTYPE rs2 rs1 rd op) st = Some (RETIRE_SUCCESS, st') ->
  csr_rel csr_tblA st cs -> mst_rel st cs -> mtv_rel st cs ->
  csr_rel csr_tblA st' cs /\ mst_rel st' cs /\ mtv_rel st' cs /\ st' cur_privilege = st cur_privilege /\ st' misa = st misa.
Proof.
  intros R H1 H2 H3. assert (Hs : prot_same st st') by exact (nw_run _ st st' _ (nw_RTYPE rs2 rs1 rd op) R).
  refine (conj (csr_rel_frame st st' cs Hs H1) (conj (mst_rel_frame st st' cs Hs H2) (conj (mtv_rel_frame st st' cs Hs H3) (conj _ _)))).
  - exact (Hs _ prot_priv).
  - exact (Hs _ prot_misa).
Qed.

(** Version générique : tout calcul sans écriture protégée conserve les relations d'état. *)
Theorem frame_nw {A} (m: monad exception A) (a: A) st st' (cs: PrivRegs) :
  nw m -> run m st = Some (a, st') ->
  csr_rel csr_tblA st cs -> mst_rel st cs -> mtv_rel st cs ->
  csr_rel csr_tblA st' cs /\ mst_rel st' cs /\ mtv_rel st' cs /\ st' cur_privilege = st cur_privilege /\ st' misa = st misa
  /\ forall c a0 a1 a2 a3, pmp_csr_rel st c a0 a1 a2 a3 -> pmp_csr_rel st' c a0 a1 a2 a3.
Proof.
  intros Hn R H1 H2 H3. assert (Hs : prot_same st st') by exact (nw_run _ st st' _ Hn R).
  refine (conj (csr_rel_frame st st' cs Hs H1) (conj (mst_rel_frame st st' cs Hs H2) (conj (mtv_rel_frame st st' cs Hs H3) (conj _ (conj _ _))))).
  - exact (Hs _ prot_priv).
  - exact (Hs _ prot_misa).
  - intros c a0 a1 a2 a3 H. exact (pmp_csr_rel_frame st st' c a0 a1 a2 a3 Hs H).
Qed.

Corollary frame_JALR imm rs1 rd st st' a (cs: PrivRegs) :
  run (execute_JALR imm rs1 rd) st = Some (a, st') -> csr_rel csr_tblA st cs -> mst_rel st cs -> mtv_rel st cs ->
  csr_rel csr_tblA st' cs /\ mst_rel st' cs /\ mtv_rel st' cs.
Proof. intros R H1 H2 H3. destruct (frame_nw _ a st st' cs (nw_JALR imm rs1 rd) R H1 H2 H3) as (A & B & C & _). tauto. Qed.

(** Instructions dont le résultat est explicite (calcul, chargements et rangements réussis : [sset st n v] ; sauts :
    [supd st nextPC v]) : les registres protégés ne bougent pas, sans passer par [nw]. *)
Lemma not_prot_xreg n : ~ prot (R_bitvector_32 (xreg n)).
Proof.
  unfold xreg. repeat (match goal with |- context [if ?c then _ else _] => destruct c end); not_prot.
Qed.

Lemma prot_same_sset st n v : prot_same st (sset st n v).
Proof.
  intros r Hr. unfold sset. destruct (Z.eqb n 0); [reflexivity|].
  apply supd_other. intros E. apply (not_prot_xreg n). rewrite E. exact Hr.
Qed.

Lemma prot_same_nextPC st v : prot_same st (supd st nextPC v).
Proof. intros r Hr. apply supd_other. intros E. subst r. revert Hr. not_prot. Qed.

Theorem frame_prot (st st': sstate) (cs: PrivRegs) :
  prot_same st st' -> csr_rel csr_tblA st cs -> mst_rel st cs -> mtv_rel st cs ->
  csr_rel csr_tblA st' cs /\ mst_rel st' cs /\ mtv_rel st' cs /\ st' cur_privilege = st cur_privilege /\ st' misa = st misa
  /\ forall c a0 a1 a2 a3, pmp_csr_rel st c a0 a1 a2 a3 -> pmp_csr_rel st' c a0 a1 a2 a3.
Proof.
  intros Hs H1 H2 H3.
  refine (conj (csr_rel_frame st st' cs Hs H1) (conj (mst_rel_frame st st' cs Hs H2) (conj (mtv_rel_frame st st' cs Hs H3) (conj _ (conj _ _))))).
  - exact (Hs _ prot_priv).
  - exact (Hs _ prot_misa).
  - intros c a0 a1 a2 a3 H. exact (pmp_csr_rel_frame st st' c a0 a1 a2 a3 Hs H).
Qed.

(** Chargements et rangements réussis (équivalences [runm_execute_*], état final [sset st rd data] ou [st]) :
    [frame_prot] avec [prot_same_sset] ou [prot_same] réflexive. *)
Corollary frame_load_ok st n data (cs: PrivRegs) :
  csr_rel csr_tblA st cs -> mst_rel st cs -> mtv_rel st cs ->
  csr_rel csr_tblA (sset st n data) cs /\ mst_rel (sset st n data) cs /\ mtv_rel (sset st n data) cs.
Proof. intros H1 H2 H3. destruct (frame_prot st (sset st n data) cs (prot_same_sset st n data) H1 H2 H3) as (A & B & C & _). tauto. Qed.
