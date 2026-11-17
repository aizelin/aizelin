(** * Conservation de [InvM] par les traps, [MRET] et les Zicsr sur [mtvec]

    [InvM] ajoute à [Inv] : [mstatus] propre et le bit [TW].  Les théorèmes de [SailInv.v], [SailInvMret.v] et
    [SailInvMtvec.v] donnent [Inv] ; ici on y ajoute les deux conjoints, en relisant l'état final de Sail
    ([trap_ms], [mret_ms_U], [mret_ms_M], inchangé pour [mtvec]) et celui de la spécification ([trap_final] et
    [mret_regs] ne touchent pas [r_tw]). *)

Set Default Timeout 900.
From Stdlib Require Import ZArith Lia List Bool.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute
  riscv.Spec.ExecuteCSR riscv.Spec.CSR riscv.Spec.CSRField riscv.Spec.CSRGetSet.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailBytes Aizelin.Sail.SailBitsZ Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrSpec
  Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailCsrGen Aizelin.Sail.SailCsrSpecGen Aizelin.Sail.SailCsrBr Aizelin.Sail.SailEquivCsrGen
  Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailCsrInst Aizelin.Sail.SailMret Aizelin.Sail.SailMretBits Aizelin.Sail.SailMretEq Aizelin.Sail.SailTrap
  Aizelin.Sail.SailDecode Aizelin.Sail.SailMretSpec Aizelin.Sail.SailTrapSpec Aizelin.Sail.SailTrapEq Aizelin.Sail.SailIllegalSpec Aizelin.Sail.SailIllegalEq
  Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMret Aizelin.Sail.SailCsrMtvec Aizelin.Sail.SailInvMtvec
  Aizelin.Sail.SailCsrMstatus Aizelin.Sail.SailInvMs Aizelin.Sail.SailEquivJump.
Import Defs.
Local Open Scope Z_scope.

(** ** Propreté après trap, après [MRET] *)

Lemma trap_ms_clean (w: mword 64) (p: Privilege) : (p = Machine \/ p = User) -> mclean w ->
  mclean (trap_ms w p) /\ tb (trap_ms w p) 21 = tb w 21.
Proof.
  intros Hp Hc. split.
  - intros j Hj H3 H7 H11 H12 H17 H21. unfold trap_ms, tb.
    repeat (rewrite tb_upd_g by lia).
    destruct Hp as [Hp|Hp]; subst p;
    (repeat (match goal with |- context [if ?c then _ else _] => let Hq := fresh "Hq" in destruct c eqn:Hq; [ true_leaf | ] end);
     exact (Hc j Hj H3 H7 H11 H12 H17 H21)).
  - unfold trap_ms, tb. repeat (rewrite tb_upd_g by lia). simp_ifs. reflexivity.
Qed.

Lemma mret_U_clean (w: mword 64) : mclean w -> mclean (mret_ms_U w) /\ tb (mret_ms_U w) 21 = tb w 21.
Proof.
  intros Hc. destruct (ms_U_bits w) as (T3 & T7 & T11 & T12 & T17 & T39 & To). split.
  - intros j Hj H3 H7 H11 H12 H17 H21. destruct (Z.eq_dec j 39) as [E|N].
    + subst j. exact T39.
    + rewrite (To j ltac:(lia) H3 H7 H11 H12 H17 N). exact (Hc j Hj H3 H7 H11 H12 H17 H21).
  - apply To; lia.
Qed.

Lemma mret_M_clean (w: mword 64) : mclean w -> mclean (mret_ms_M w) /\ tb (mret_ms_M w) 21 = tb w 21.
Proof.
  intros Hc. destruct (ms_M_bits w) as (T3 & T7 & T11 & T12 & T17 & T39 & To). split.
  - intros j Hj H3 H7 H11 H12 H17 H21. destruct (Z.eq_dec j 39) as [E|N].
    + subst j. exact T39.
    + rewrite (To j ltac:(lia) H3 H7 H11 H12 N). exact (Hc j Hj H3 H7 H11 H12 H17 H21).
  - apply To; lia.
Qed.

Lemma tw_trap (md: PrivMode) (code pc: Z) (cs: PrivRegs) : r_tw (trap_final md (raised_regs code pc cs)) = r_tw cs.
Proof. reflexivity. Qed.

Lemma tw_mret (cs: PrivRegs) : r_tw (mret_regs cs) = r_tw cs.
Proof. unfold mret_regs. destruct (Z.eqb (r_mpp cs) 3); reflexivity. Qed.

(** Après un trap : [InvM] se déduit de [Inv] et de [mstatus] = [trap_ms]. *)
Lemma invM_trap {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W} {Regs_ok: map.ok Registers} (st st1 st2: sstate) (s s': MPrivMachine) (p: Privilege) (code pc: Z) :
  (p = Machine \/ p = User) -> mclean (st mstatus) -> b2z (tb (st mstatus) 21) = r_tw (mpcsrs s) ->
  st1 mstatus = trap_ms (st mstatus) p -> st2 mstatus = st1 mstatus -> trap_result s s' code ->
  mclean (st2 mstatus) /\ b2z (tb (st2 mstatus) 21) = r_tw (mpcsrs s').
Proof.
  intros Hp Hc Mtw M1 M2 Tr. destruct (trap_ms_clean (st mstatus) p Hp Hc) as (C & T).
  rewrite M2, M1. refine (conj C _). rewrite T, (proj1 Tr), tw_trap. exact Mtw.
Qed.

Section Ev.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation rel := (@rel Mem Registers).
  Local Notation rel2 := (@rel2 Mem Registers).

  Theorem InvM_ecall (st: sstate) (s: MPrivMachine) (p: Privilege) :
    InvM st (mpcsrs s) -> rel st s -> (p = Machine \/ p = User) -> st cur_privilege = p -> mpmode s = pmode_of p ->
    exists st1 s', run (execute_ECALL tt) st = Some (Trap (p, ctx_ecall p, st PC), st)
      /\ run (handle_exception (ctx_ecall p)) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction Ecall)) s = OEarly s'
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    intros Hi Hrel Hp Hcp Hmd. destruct Hi as (Hinv & Hc & Mtw).
    destruct (Inv_ecall st s p Hinv Hrel Hp Hcp Hmd) as (st1 & s' & R1 & R2 & E & Hr & HI & Hpv & Hmd').
    destruct Hinv as (H1 & H2 & H3 & _).
    destruct (hyps_ecall p) as (Hgen & Hval & Hgva).
    destruct (run_handle_exception (ctx_ecall p) None Hgen Hval Hgva eq_refl eq_refl st p Hp Hcp (mtv_dir st _ H3))
      as (st1' & R1' & M1 & _). rewrite R2 in R1'. injection R1' as Hst1. subst st1'.
    assert (Hs : (mpmode s = Spec.Machine.Machine /\ code_of p = 11) \/ (mpmode s = Spec.Machine.User /\ code_of p = 8)).
    { destruct Hp as [H|H]; subst p; [left|right]; split; try exact Hmd; reflexivity. }
    destruct (exec_Ecall s (code_of p) Hs) as (s0 & E0 & Tr). rewrite E in E0. injection E0 as Hs0. subst s0.
    exists st1, s'. refine (conj R1 (conj R2 (conj E (conj Hr (conj _ (conj Hpv Hmd')))))).
    refine (conj HI _).
    exact (invM_trap st st1 (supd st1 PC (st1 nextPC)) s s' p (code_of p) 0 Hp Hc Mtw M1 (supd_other st1 PC (st1 nextPC) mstatus ltac:(discriminate)) Tr).
  Qed.

  Theorem InvM_ebreak (st: sstate) (s: MPrivMachine) (p: Privilege) :
    InvM st (mpcsrs s) -> rel st s -> (p = Machine \/ p = User) -> st cur_privilege = p -> mpmode s = pmode_of p ->
    exists st1 s', run (execute_EBREAK tt) st = Some (Trap (p, ctx_ebreak (st PC), st PC), st)
      /\ run (handle_exception (ctx_ebreak (st PC))) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction Ebreak)) s = OEarly s'
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    intros Hi Hrel Hp Hcp Hmd. destruct Hi as (Hinv & Hc & Mtw).
    destruct (Inv_ebreak st s p Hinv Hrel Hp Hcp Hmd) as (st1 & s' & R1 & R2 & E & Hr & HI & Hpv & Hmd').
    destruct Hinv as (H1 & H2 & H3 & _).
    destruct (hyps_ebreak (st PC)) as (Hgen & Hval & Hgva).
    destruct (run_handle_exception (ctx_ebreak (st PC)) None Hgen Hval Hgva eq_refl eq_refl st p Hp Hcp (mtv_dir st _ H3))
      as (st1' & R1' & M1 & _). rewrite R2 in R1'. injection R1' as Hst1. subst st1'.
    destruct (exec_Ebreak s) as (s0 & E0 & Tr). rewrite E in E0. injection E0 as Hs0. subst s0.
    exists st1, s'. refine (conj R1 (conj R2 (conj E (conj Hr (conj _ (conj Hpv Hmd')))))).
    refine (conj HI _).
    exact (invM_trap st st1 (supd st1 PC (st1 nextPC)) s s' p 3 0 Hp Hc Mtw M1 (supd_other st1 PC (st1 nextPC) mstatus ltac:(discriminate)) Tr).
  Qed.

  Theorem InvM_CSRRW_ro (st: sstate) (s: MPrivMachine) (csr: mword 12) (c: Z) (rs1 rd: regidx) (w: mword 32) :
    InvM st (mpcsrs s) -> rel st s -> uint csr = c -> uint (csrAccess csr) = 3 ->
    st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st1 s', run (execute_CSRReg csr rs1 rd CSRRW) st = Some (Illegal_Instruction tt, st)
      /\ run (handle_exception (ctx_illegal w)) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction (Csrrw (ridx rd) (ridx rs1) c))) s = OEarly s'
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    intros Hi Hrel Hc0 Hacc Hcp Hmd. destruct Hi as (Hinv & Hc & Mtw).
    destruct (Inv_CSRRW_ro st s csr c rs1 rd w Hinv Hrel Hc0 Hacc Hcp Hmd) as (st1 & s' & R1 & R2 & E & Hr & HI & Hpv & Hmd').
    destruct Hinv as (H1 & H2 & H3 & _).
    assert (Hbs : bitSlice c 10 12 = 3) by (rewrite <- (csrAccess_bitSlice csr c Hc0); exact Hacc).
    destruct (hyps_illegal w) as (Hgen & Hval & Hgva).
    destruct (run_handle_exception (ctx_illegal w) (Some w) Hgen Hval Hgva eq_refl eq_refl st Machine (or_introl eq_refl) Hcp (mtv_dir st _ H3))
      as (st1' & R1' & M1 & _). rewrite R2 in R1'. injection R1' as Hst1. subst st1'.
    destruct (exec_Csrrw_ro (ridx rd) (ridx rs1) c s Hbs) as (s0 & E0 & Tr). rewrite E in E0. injection E0 as Hs0. subst s0.
    exists st1, s'. refine (conj R1 (conj R2 (conj E (conj Hr (conj _ (conj Hpv Hmd')))))).
    refine (conj HI _).
    exact (invM_trap st st1 (supd st1 PC (st1 nextPC)) s s' Machine 2 0 (or_introl eq_refl) Hc Mtw M1 (supd_other st1 PC (st1 nextPC) mstatus ltac:(discriminate)) Tr).
  Qed.

  Theorem InvM_MRET (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> rel2 st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_MRET tt) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction Mret)) s = ONormal tt s'
      /\ rel2 st' s' /\ InvM st' (mpcsrs s')
      /\ ((st' cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine)
          \/ (st' cur_privilege = User /\ mpmode s' = Spec.Machine.User)).
  Proof.
    intros Hi Hrel Hp Hmd. destruct Hi as (Hinv & Hc & Mtw).
    destruct (Inv_MRET st s Hinv Hrel Hp Hmd) as (st' & s' & R & E & Hr & HI & Hpm).
    destruct Hinv as (H1 & (M3 & M7 & Mpp & M17) & H3 & H4 & H5 & H6).
    destruct (exec_Mret s Hmd) as (s0 & E0 & Cs & _). rewrite E in E0. injection E0 as Hs0. subst s0.
    assert (Htw : r_tw (mpcsrs s') = r_tw (mpcsrs s)) by (rewrite Cs; apply tw_mret).
    assert (Hcase: (tb (st mstatus) 11 = false /\ tb (st mstatus) 12 = false /\ r_mpp (mpcsrs s) = 0)
                   \/ (tb (st mstatus) 11 = true /\ tb (st mstatus) 12 = true /\ r_mpp (mpcsrs s) = 3)).
    { destruct (tb (st mstatus) 11) eqn:B11, (tb (st mstatus) 12) eqn:B12; cbn [b2z] in Mpp;
        first [ left; repeat split; lia | right; repeat split; lia | exfalso; lia ]. }
    exists st', s'. refine (conj R (conj E (conj Hr (conj _ Hpm)))).
    refine (conj HI _).
    destruct Hcase as [(B11 & B12 & Ep) | (B11 & B12 & Ep)].
    - destruct (run_MRET_U st Hp H6 (uint_mpp_0 _ B11 B12) (mpv_zero _ H5)) as (st0 & R0 & Hms & _).
      rewrite R in R0. injection R0 as Hst. subst st0.
      destruct (mret_U_clean (st mstatus) Hc) as (C & T).
      rewrite Hms, Htw. exact (conj C (eq_trans (f_equal b2z T) Mtw)).
    - destruct (run_MRET_M st Hp H6 (uint_mpp_3 _ B11 B12)) as (st0 & R0 & Hms & _).
      rewrite R in R0. injection R0 as Hst. subst st0.
      destruct (mret_M_clean (st mstatus) Hc) as (C & T).
      rewrite Hms, Htw. exact (conj C (eq_trans (f_equal b2z T) Mtw)).
  Qed.
End Ev.

(** Instructions sans CSR dont l'exécution ne touche pas les registres protégés (calcul, branchements, sauts, fences, chargements et rangements réussis, voir SailFrame.v) : la spécification ne change pas, [mstatus] non plus. *)
Theorem invM_noncsr (st st': sstate) (cs: PrivRegs) : prot_same st st' -> InvM st cs -> InvM st' cs.
Proof.
  intros Hs (H & Hc & Mtw). refine (conj (inv_noncsr st st' cs Hs H) (conj _ _)).
  - rewrite (Hs _ prot_mstatus). exact Hc.
  - unfold tb. rewrite (Hs _ prot_mstatus). exact Mtw.
Qed.
