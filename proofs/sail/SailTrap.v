(** * Entrée en trap côté Sail : ECALL, EBREAK

    [execute_ECALL] / [execute_EBREAK] rendent [Trap (priv, ctx, pc)] ; l'entrée en trap est [handle_exception ctx]
    (délégation, [trap_handler_inner] : [mcause], [mstatus], [mtval], [mepc], privilège, puis [nextPC]). *)

Set Default Timeout 300.
From Stdlib Require Import ZArith Lia List Bool.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailBytes Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailDecode Aizelin.Sail.SailJump
  Aizelin.Sail.SailMret.
Import Defs.
Local Open Scope Z_scope.

Lemma run_rd_medeleg (st: sstate) : run (read_reg medeleg : monad exception (mword 64)) st = Some (st medeleg, st).
Proof. reflexivity. Qed.
Lemma run_rd_hedeleg (st: sstate) : run (read_reg hedeleg : monad exception (mword 64)) st = Some (st hedeleg, st).
Proof. reflexivity. Qed.
Lemma ce_S : currentlyEnabled Ext_S = returnM false. Proof. reflexivity. Qed.
Lemma and_ff' (m: M bool) : and_boolM (returnM false) m = returnM false. Proof. reflexivity. Qed.

Lemma and_boolM_def (m1 m2: M bool) : and_boolM m1 m2 = (m1 >>= fun b => if b then m2 else returnM false). Proof. reflexivity. Qed.
Lemma run_ivp (st: sstate) : run (inVirtualPrivilege tt) st = Some (privLevel_is_virtual (st cur_privilege), st).
Proof. reflexivity. Qed.

Ltac dl := repeat (first [ rewrite run_bind | rewrite run_rd_medeleg | rewrite run_rd_hedeleg | rewrite run_ret | rewrite ce_S | rewrite and_ff'
                | rewrite ce_H | rewrite and_boolM_def | rewrite run_ivp | rewrite run_rd ]; cbv beta iota; supsimp).

Lemma run_deleg (e: ExceptionType) (p: Privilege) (st: sstate) : (p = Machine \/ p = User) ->
  run (exception_delegatee e p) st = Some (Machine, st).
Proof.
  intros [H|H]; subst p; unfold exception_delegatee; dl;
  (lazymatch goal with |- context [if bit_to_bool ?x then _ else _] => destruct (bit_to_bool x) end; dl).
  all: vm_compute; reflexivity.
Qed.

Lemma run_rd32 (r: register_bitvector_32) (st: sstate) : run (read_reg r : monad exception (mword 32)) st = Some (st r, st).
Proof. reflexivity. Qed.
Lemma run_rd64' (r: register_bitvector_64) (st: sstate) : run (read_reg r : monad exception (mword 64)) st = Some (st r, st).
Proof. reflexivity. Qed.

Lemma ce_Sdtrig : currentlyEnabled Ext_Sdtrig = returnM false. Proof. reflexivity. Qed.
Lemma mit (e: ExceptionType) a b : match_etrigger_triggers e a b = returnM tt.
Proof. unfold match_etrigger_triggers. rewrite ce_Sdtrig. reflexivity. Qed.
Lemma mict (a: Privilege) b : match_icount_triggers a b = returnM tt.
Proof. unfold match_icount_triggers. rewrite ce_Sdtrig. reflexivity. Qed.

Lemma prevent_pure (p: Privilege) (st: sstate) : (p = Machine \/ p = User) -> exists b, run (prevent_reentrance TA_Breakpoint p) st = Some (b, st).
Proof.
  intros [H|H]; subst p; unfold prevent_reentrance; cbn; eexists; reflexivity.
Qed.

Lemma cb_mcause v st : run (csr_name_write_callback "mcause" v) st = Some (tt, st). Proof. reflexivity. Qed.
Lemma cb_mtval v st : run (csr_name_write_callback "mtval" v) st = Some (tt, st). Proof. reflexivity. Qed.
Lemma cb_mepc v st : run (csr_name_write_callback "mepc" v) st = Some (tt, st). Proof. reflexivity. Qed.

Lemma run_track_trap (is_int: bool) (cause: mword 6) (st: sstate) : run (track_trap Machine is_int cause) st = Some (tt, st).
Proof.
  unfold track_trap.
  rewrite run_bind, run_read_mstatus_fn.
  repeat (first [ rewrite run_bind | rewrite run_bind0 | rewrite run_rd32 | rewrite run_ret | rewrite run_long_cb
                | rewrite cb_mcause | rewrite cb_mtval | rewrite cb_mepc | rewrite ce_H ]; cbv beta iota).
  reflexivity.
Qed.

Lemma hte a b c : handle_trap_extension a b c = tt. Proof. reflexivity. Qed.
Lemma gcpi : get_config_print_interrupt tt = false. Proof. reflexivity. Qed.

Lemma ptv (c: mword 32) (st: sstate) : trapVectorMode_forwards (_get_Mtvec_Mode (st mtvec)) = TV_Direct ->
  run (prepare_trap_vector Machine c) st = Some (concat_vec (_get_Mtvec_Base (st mtvec)) (('b"00") : mword 2), st).
Proof.
  intros H. unfold prepare_trap_vector. rewrite run_bind, run_rd32. cbv iota beta. unfold tvec_addr. rewrite H. cbv iota.
  rewrite run_ret. reflexivity.
Qed.

Definition trap_ms (w: mword 64) (p: Privilege) : mword 64 :=
  update_subrange_vec_dec
    (update_subrange_vec_dec
       (update_subrange_vec_dec
          (update_subrange_vec_dec (update_subrange_vec_dec w 7 7 (_get_Mstatus_MIE w)) 3 3 (('b"0") : mword 1))
          12 11 (privLevel_to_bits p))
       39 39 (bool_to_bit (privLevel_is_virtual p)))
    38 38 (bool_to_bit false).

Definition trap_mcause (w: mword 32) (cause: mword 6) : mword 32 :=
  update_subrange_vec_dec (update_subrange_vec_dec w (32 - 1) (32 - 1) (bool_to_bit false)) (32 - 2) 0 (zero_extend' (32 - 1) cause).

Lemma run_mdt (st: sstate) : run (machine_trap_set_mdt tt) st = Some (tt, st).
Proof. unfold machine_trap_set_mdt. rewrite ce_Smdbltrp. reflexivity. Qed.

Lemma run_trap_handler_M (c: TrapCause) (pc tvec: mword 32) (st st': sstate) :
  run (trap_handler_inner Machine c pc) st = Some (tvec, st') -> run (trap_handler Machine c pc) st = Some (tvec, st').
Proof.
  intros H. unfold trap_handler, catch_early_return. rewrite run_runG. apply runG_try_catch. cbv iota.
  unfold bind0. rewrite runG_bind.
  rewrite (runG_liftR (machine_trap_set_mdt tt) st tt st) by (rewrite <- run_runG; apply run_mdt).
  cbv iota. apply runG_liftR. rewrite <- run_runG. exact H.
Qed.

Section TH.
  Variable ctx : ExceptionContext.
  Variable xv : option (mword 32).
  Hypothesis Hgen : generate_trap_event (Exception ctx) = returnM tt.
  Hypothesis Hval : xtval_exception_value (ExceptionContext_trap ctx) (ExceptionContext_excinfo ctx) = xv.
  Hypothesis Hgva : xtval_is_gva ctx = false.
  Hypothesis Hi2 : ExceptionContext_excinfo2 ctx = None.
  Hypothesis Hinst : ExceptionContext_excinst ctx = None.

  Lemma run_th (st: sstate) (pc: mword 32) (p: Privilege) : (p = Machine \/ p = User) -> st cur_privilege = p ->
    trapVectorMode_forwards (_get_Mtvec_Mode (st mtvec)) = TV_Direct ->
    exists st' tvec, run (trap_handler_inner Machine (Exception ctx) pc) st = Some (tvec, st')
      /\ st' mstatus = trap_ms (st mstatus) p
      /\ st' mcause = trap_mcause (st mcause) (exceptionType_bits_forwards (ExceptionContext_trap ctx))
      /\ st' mtval = tval xv /\ st' mepc = pc /\ st' cur_privilege = Machine
      /\ tvec = concat_vec (_get_Mtvec_Base (st mtvec)) (('b"00") : mword 2)
      /\ forall r : register, r <> mcause -> r <> mstatus -> r <> mtval -> r <> mtval2 -> r <> mtinst -> r <> mepc -> r <> cur_privilege -> st' r = st r.
  Proof.
    intros Hp Hcp Hdir. destruct (prevent_pure p st Hp) as (b & Hb).
    do 2 eexists. split.
    - unfold trap_handler_inner. cbv zeta iota. rewrite Hval, Hgva, Hi2, Hinst. cbv iota.
      rewrite gcpe, gcpi. cbn [orb]. cbv iota.
      repeat (first [ rewrite run_bind | rewrite run_bind0 | rewrite run_rd32 | rewrite run_rd64' | rewrite run_rd | rewrite run_wr
                    | rewrite run_ret | rewrite run_ivp | rewrite hs_Zicfilp | rewrite Hgen | rewrite ce_Sdtrig | rewrite hte
                    | rewrite run_track_trap | rewrite mit | rewrite mict | rewrite Hcp | rewrite Hb | rewrite ptv by (supsimp; exact Hdir) ]; cbv beta iota; supsimp).
      reflexivity.
    - refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
      + supsimp. reflexivity.
      + supsimp. reflexivity.
      + supsimp. reflexivity.
      + supsimp. reflexivity.
      + supsimp. reflexivity.
      + reflexivity.
      + intros r H1 H2 H3 H4 H5 H6 H7.
        repeat (rewrite supd_other by (apply not_eq_sym; assumption)). reflexivity.
  Qed.

  Lemma run_handle_exception (st: sstate) (p: Privilege) : (p = Machine \/ p = User) -> st cur_privilege = p ->
    trapVectorMode_forwards (_get_Mtvec_Mode (st mtvec)) = TV_Direct ->
    exists st', run (handle_exception ctx) st = Some (tt, st')
      /\ st' mstatus = trap_ms (st mstatus) p
      /\ st' mcause = trap_mcause (st mcause) (exceptionType_bits_forwards (ExceptionContext_trap ctx))
      /\ st' mtval = tval xv /\ st' mepc = st PC /\ st' cur_privilege = Machine
      /\ st' nextPC = concat_vec (_get_Mtvec_Base (st mtvec)) (('b"00") : mword 2)
      /\ forall r : register, r <> mcause -> r <> mstatus -> r <> mtval -> r <> mtval2 -> r <> mtinst -> r <> mepc
                              -> r <> cur_privilege -> r <> nextPC -> st' r = st r.
  Proof.
    intros Hp Hcp Hdir.
    destruct (run_th st (st PC) p Hp Hcp Hdir) as (st1 & tvec & R1 & M1 & C1 & V1 & E1 & P1 & T1 & F1).
    exists (supd st1 nextPC tvec).
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
    - unfold handle_exception, exception_handler.
      repeat (first [ rewrite run_bind | rewrite run_bind0 | rewrite run_rd | rewrite run_rd32 | rewrite Hcp
                    | rewrite run_deleg by exact Hp | rewrite gcpe | rewrite run_ret
                    | rewrite (run_trap_handler_M _ _ _ _ _ R1) | rewrite run_snp ]; cbv beta iota; supsimp).
      reflexivity.
    - rewrite supd_other by discriminate. exact M1.
    - rewrite supd_other by discriminate. exact C1.
    - rewrite supd_other by discriminate. exact V1.
    - rewrite supd_other by discriminate. exact E1.
    - rewrite supd_other by discriminate. exact P1.
    - rewrite supd_same. exact T1.
    - intros r H1 H2 H3 H4 H5 H6 H7 H8. rewrite supd_other by (apply not_eq_sym; exact H8).
      apply F1; assumption.
  Qed.
End TH.

(** Les contextes d'exception de ECALL et EBREAK en privilège Machine ou User. *)
Definition ctx_ecall (p: Privilege) : ExceptionContext :=
  {| ExceptionContext_trap := match p with User => E_U_EnvCall tt | _ => E_M_EnvCall tt end;
     ExceptionContext_excinfo_is_gva := false;
     ExceptionContext_excinfo := zeros' 32;
     ExceptionContext_excinfo2 := None;
     ExceptionContext_excinst := None;
     ExceptionContext_excinst_offset := zeros' 5;
     ExceptionContext_ext := None |}.

Definition ctx_ebreak (pc: mword 32) : ExceptionContext :=
  {| ExceptionContext_trap := E_Breakpoint Brk_Software;
     ExceptionContext_excinfo_is_gva := false;
     ExceptionContext_excinfo := pc;
     ExceptionContext_excinfo2 := None;
     ExceptionContext_excinst := None;
     ExceptionContext_excinst_offset := zeros' 5;
     ExceptionContext_ext := None |}.

Lemma run_execute_ECALL (st: sstate) (p: Privilege) : (p = Machine \/ p = User) -> st cur_privilege = p ->
  run (execute_ECALL tt) st = Some (Trap (p, ctx_ecall p, st PC), st).
Proof.
  intros Hp Hcp. unfold execute_ECALL. rewrite run_bind, run_rd, Hcp. cbv iota.
  destruct Hp as [H|H]; subst p; (unfold trap; rewrite run_bind, run_rd, Hcp; cbv iota; rewrite run_bind, run_rd32; cbv iota; reflexivity).
Qed.

Lemma run_execute_EBREAK (st: sstate) (p: Privilege) : (p = Machine \/ p = User) -> st cur_privilege = p ->
  run (execute_EBREAK tt) st = Some (Trap (p, ctx_ebreak (st PC), st PC), st).
Proof.
  intros Hp Hcp. unfold execute_EBREAK, exception_context, trap.
  repeat (first [ rewrite run_bind | rewrite run_rd32 | rewrite run_rd | rewrite run_ivp | rewrite run_ret | rewrite Hcp ]; cbv beta iota).
  destruct Hp as [H|H]; subst p; reflexivity.
Qed.

Lemma hyps_ecall p : generate_trap_event (Exception (ctx_ecall p)) = returnM tt
  /\ xtval_exception_value (ExceptionContext_trap (ctx_ecall p)) (ExceptionContext_excinfo (ctx_ecall p)) = None
  /\ xtval_is_gva (ctx_ecall p) = false.
Proof. destruct p; repeat split; reflexivity. Qed.

Lemma hyps_ebreak pc : generate_trap_event (Exception (ctx_ebreak pc)) = returnM tt
  /\ xtval_exception_value (ExceptionContext_trap (ctx_ebreak pc)) (ExceptionContext_excinfo (ctx_ebreak pc)) = None
  /\ xtval_is_gva (ctx_ebreak pc) = false.
Proof. repeat split; reflexivity. Qed.
