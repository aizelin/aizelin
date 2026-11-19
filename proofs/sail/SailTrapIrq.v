(** * Entrée en trap d'une interruption côté Sail : [handle_interrupt i Machine]

    Même effet que [handle_exception] pour [mstatus] ([trap_ms]), [mepc] (le pc), le privilège et [nextPC], mais [mcause]
    reçoit le bit d'interruption à 1 ([trap_mcause_i]) et [mtval] vaut 0 (l'information de l'interruption est nulle).
    Délégation à Machine seulement (la configuration n'a pas de mode S). *)

Set Default Timeout 600.
From Stdlib Require Import ZArith Lia List Bool.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailBytes Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailDecode Aizelin.Sail.SailJump
  Aizelin.Sail.SailMret Aizelin.Sail.SailTrap.
Import Defs.
Local Open Scope Z_scope.

Definition trap_mcause_i (w: mword 32) (cause: mword 6) : mword 32 :=
  update_subrange_vec_dec (update_subrange_vec_dec w (32 - 1) (32 - 1) (bool_to_bit true)) (32 - 2) 0 (zero_extend' (32 - 1) cause).

Lemma gen_irq (i: InterruptType) : generate_trap_event (Interrupt i) = returnM tt.
Proof. reflexivity. Qed.

Lemma run_th_irq (i: InterruptType) (st: sstate) (pc: mword 32) (p: Privilege) : (p = Machine \/ p = User) -> st cur_privilege = p ->
  trapVectorMode_forwards (_get_Mtvec_Mode (st mtvec)) = TV_Direct ->
  exists st' tvec, run (trap_handler_inner Machine (Interrupt i) pc) st = Some (tvec, st')
    /\ st' mstatus = trap_ms (st mstatus) p
    /\ st' mcause = trap_mcause_i (st mcause) (trapCause_bits (Interrupt i))
    /\ st' mtval = zeros' 32 /\ st' mepc = pc /\ st' cur_privilege = Machine
    /\ tvec = concat_vec (_get_Mtvec_Base (st mtvec)) (('b"00") : mword 2)
    /\ forall r : register, r <> mcause -> r <> mstatus -> r <> mtval -> r <> mtval2 -> r <> mtinst -> r <> mepc -> r <> cur_privilege -> st' r = st r.
Proof.
  intros Hp Hcp Hdir. destruct (prevent_pure p st Hp) as (b & Hb).
  do 2 eexists. split.
  - unfold trap_handler_inner. cbv zeta iota. rewrite gcpe, gcpi. cbn [orb]. cbv iota.
    repeat (first [ rewrite run_bind | rewrite run_bind0 | rewrite run_rd32 | rewrite run_rd64' | rewrite run_rd | rewrite run_wr
                  | rewrite run_ret | rewrite run_ivp | rewrite hs_Zicfilp | rewrite gen_irq | rewrite ce_Sdtrig | rewrite hte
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

Lemma run_handle_interrupt (i: InterruptType) (st: sstate) (p: Privilege) : (p = Machine \/ p = User) -> st cur_privilege = p ->
  trapVectorMode_forwards (_get_Mtvec_Mode (st mtvec)) = TV_Direct ->
  exists st', run (handle_interrupt i Machine) st = Some (tt, st')
    /\ st' mstatus = trap_ms (st mstatus) p
    /\ st' mcause = trap_mcause_i (st mcause) (trapCause_bits (Interrupt i))
    /\ st' mtval = zeros' 32 /\ st' mepc = st PC /\ st' cur_privilege = Machine
    /\ st' nextPC = concat_vec (_get_Mtvec_Base (st mtvec)) (('b"00") : mword 2)
    /\ forall r : register, r <> mcause -> r <> mstatus -> r <> mtval -> r <> mtval2 -> r <> mtinst -> r <> mepc
                            -> r <> cur_privilege -> r <> nextPC -> st' r = st r.
Proof.
  intros Hp Hcp Hdir.
  destruct (run_th_irq i st (st PC) p Hp Hcp Hdir) as (st1 & tvec & R1 & M1 & C1 & V1 & E1 & P1 & T1 & F1).
  exists (supd st1 nextPC tvec).
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
  - unfold handle_interrupt.
    repeat (first [ rewrite run_bind | rewrite run_bind0 | rewrite run_rd | rewrite run_rd32 | rewrite Hcp
                  | rewrite (run_trap_handler_M _ _ _ _ _ R1) | rewrite run_snp | rewrite run_ret ]; cbv beta iota; supsimp).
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
