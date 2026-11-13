(** * Sauts et branchements dans l'interprète [run] (côté Sail seulement)

    Pour une cible de saut alignée sur 4 octets (l'adresse mal alignée déclenche un trap, non traité ici) :
    [jump_to] réussit et écrit [nextPC] seul ; [execute_BTYPE] (six branchements), [execute_JAL] et [execute_JALR]
    réussissent avec l'état final donné explicitement ([nextPC] changé si le branchement est pris, [rd := nextPC]
    pour les sauts avec lien).  [runG] est l'interprète pour un type d'exception quelconque : les gardes de Sail
    ([catch_early_return], [liftR]) vivent dans [monadR].  Le lien avec la spécification (relation d'état étendue à
    [nextPC], effet de [setPC] dans [exec_free]) reste à faire.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailBits.
Import Defs.
Local Open Scope Z_scope.

(** L'interprète pour un type d'exception quelconque (les gardes de Sail sont dans [monadR]). *)
Fixpoint runG {E A: Type} (m: monad E A) (st: sstate) : option (A * sstate) :=
  match m with
  | Interface.Ret a => Some (a, st)
  | Interface.Next o k =>
      match o in (Interface.outcome _ T) return (T -> monad E A) -> option (A * sstate) with
      | Interface.RegRead r _ => fun k => runG (k (st r)) st
      | Interface.RegWrite r _ v => fun k => runG (k tt) (supd st r v)
      | Interface.Message _ => fun k => runG (k tt) st
      | _ => fun _ => None
      end k
  end.

Lemma run_runG {A} (m: monad exception A) st : run m st = runG m st.
Proof.
  revert st. induction m as [a | T o k IH]; intros st; [reflexivity|].
  cbn [run runG]. destruct o; try reflexivity; apply IH.
Qed.

Lemma runG_bind {E A B} (m: monad E A) (f: A -> monad E B) st :
  runG (m >>= f) st = match runG m st with Some (a, st') => runG (f a) st' | None => None end.
Proof.
  unfold bind. revert st. induction m as [a | T o k IH]; intros st; [reflexivity|].
  cbn [Interface.iMon_bind runG]. destruct o; try reflexivity; apply IH.
Qed.

Lemma runG_ret {E A} (a: A) st : runG (returnm a : monad E A) st = Some (a, st).
Proof. reflexivity. Qed.

Lemma runG_try_catch {E1 E2 A} (m: monad E1 A) (h: E1 -> monad E2 A) st a st' :
  runG m st = Some (a, st') -> runG (try_catch m h) st = Some (a, st').
Proof.
  revert st. induction m as [a0 | T o k IH]; intros st H.
  - cbn in H. inversion H; subst. reflexivity.
  - cbn [try_catch runG] in *.
    destruct o; try discriminate; apply IH; exact H.
Qed.

Lemma runG_liftR {R E A} (m: monad E A) st a st' :
  runG m st = Some (a, st') -> runG (liftR m : monadR R E A) st = Some (a, st').
Proof. intros H. unfold liftR. apply runG_try_catch. exact H. Qed.

Lemma run_set_next_pc t st : run (set_next_pc t) st = Some (tt, supd st nextPC t).
Proof. reflexivity. Qed.

Lemma uint_access_n {a} (x: mword a) n : 0 <= n -> uint (access_vec_dec x n) = Z.shiftr (uint x) n mod 2.
Proof.
  intros Hn. unfold access_vec_dec, access_mword_dec, slice. rewrite uint_bv'.
  unfold MachineWord.MachineWord.slice. rewrite bv_extract_unsigned.
  unfold bv_wrap, bv_modulus, MachineWord.MachineWord.Z_idx.
  rewrite uint_bv'. rewrite Z2N.id by lia. reflexivity.
Qed.

Lemma acc_zero (t: mword 32) n (K: mword 1) : 0 <= n -> Z.testbit (uint t) n = false -> uint K = 0 ->
  access_vec_dec t n = K.
Proof.
  intros Hn Hb HK. apply bv_eq. rewrite <- !uint_bv'. rewrite uint_access_n by lia. rewrite HK.
  rewrite Zmod_odd. rewrite <- Z.bit0_odd. rewrite Z.shiftr_spec by lia. rewrite Z.add_0_l, Hb. reflexivity.
Qed.

Lemma align_bit (t: mword 32) j : 0 <= j < 2 -> uint t mod 4 = 0 -> Z.testbit (uint t) j = false.
Proof.
  intros Hj Ha. change 4 with (2 ^ 2) in Ha.
  rewrite <- (Z.mod_pow2_bits_low (uint t) 2 j) by lia. rewrite Ha. apply Z.bits_0.
Qed.

Lemma runG_retR {E R A} (a: A) st : runG (returnR R a : monadR R E A) st = Some (a, st).
Proof. reflexivity. Qed.
Lemma runG_liftR_ret {R E A} (a: A) st : runG (liftR (returnm a : monad E A) : monadR R E A) st = Some (a, st).
Proof. apply runG_liftR. reflexivity. Qed.
Lemma runG_liftR_set t st : runG (liftR (set_next_pc t) : monadR ExecutionResult exception unit) st = Some (tt, supd st nextPC t).
Proof. apply runG_liftR. reflexivity. Qed.
Lemma ce_zca : currentlyEnabled Ext_Zca = returnM false.
Proof. reflexivity. Qed.

Lemma run_jump_to t st : Z.modulo (uint t) 4 = 0 ->
  run (jump_to t) st = Some (RETIRE_SUCCESS, supd st nextPC t).
Proof.
  intros Ha. rewrite run_runG. unfold jump_to, catch_early_return.
  apply runG_try_catch. cbn [ext_control_check_pc].
  assert (B0: access_vec_dec t 0 = ('b"0" : mword 1)) by (apply acc_zero; [lia | apply align_bit; [lia | exact Ha] | rewrite uint_bv'; reflexivity]).
  assert (B1: access_vec_dec t 1 = ('b"0" : mword 1)) by (apply acc_zero; [lia | apply align_bit; [lia | exact Ha] | rewrite uint_bv'; reflexivity]).
  rewrite B0, B1.
  assert (E1: eq_vec ('b"0" : mword 1) ('b"0" : mword 1) = true) by reflexivity.
  assert (E2: bit_to_bool ('b"0" : mword 1) = false) by reflexivity.
  rewrite E1, E2. rewrite ce_zca. unfold and_boolM, assert_exp, bind0.
  cbv iota beta.
  repeat (first [rewrite runG_bind | rewrite runG_ret | rewrite runG_retR | rewrite runG_liftR_ret | rewrite runG_liftR_set | cbv beta iota]).
  reflexivity.
Qed.

Definition sail_bop (op: bop) (a b: mword 32) : bool :=
  match op with
  | BEQ => eq_vec a b | BNE => neq_vec a b
  | BLT => zopz0zI_s a b | BGE => zopz0zKzJ_s a b
  | BLTU => zopz0zI_u a b | BGEU => zopz0zKzJ_u a b
  end.

Lemma run_read_PC st : run ((read_reg PC) : M (mword 32)) st = Some (st PC, st).
Proof. reflexivity. Qed.

Lemma run_BTYPE imm rs2 rs1 op st :
  (sail_bop op (sget st (ridx rs1)) (sget st (ridx rs2)) = true -> uint (add_vec (st PC) (sign_extend' 32 imm)) mod 4 = 0) ->
  run (execute_BTYPE imm rs2 rs1 op) st =
  Some (RETIRE_SUCCESS, if sail_bop op (sget st (ridx rs1)) (sget st (ridx rs2)) then supd st nextPC (add_vec (st PC) (sign_extend' 32 imm)) else st).
Proof.
  intros Hal. destruct op; unfold execute_BTYPE; cbn [sail_bop] in *; runsimp;
    (match goal with |- run (if ?c then _ else _) _ = _ => destruct c eqn:E end;
     [ rewrite run_bind, run_read_PC; cbv beta iota; rewrite run_jump_to by (apply Hal; reflexivity); reflexivity
     | rewrite run_ret; reflexivity ]).
Qed.

Lemma run_get_next_pc st : run (get_next_pc tt) st = Some (st nextPC, st).
Proof. reflexivity. Qed.

Lemma run_JAL imm rd (st: sstate) :
  uint (add_vec (st PC) (sign_extend' 32 imm)) mod 4 = 0 ->
  run (execute_JAL imm rd) st =
  Some (RETIRE_SUCCESS, sset (supd st nextPC (add_vec (st PC) (sign_extend' 32 imm))) (ridx rd) (st nextPC)).
Proof.
  intros Hal. unfold execute_JAL. rewrite run_bind, run_get_next_pc. cbv beta iota.
  rewrite run_bind, run_read_PC. cbv beta iota. rewrite run_bind, run_jump_to by exact Hal. cbv beta iota.
  unfold RETIRE_SUCCESS. cbv iota. runsimp. reflexivity.
Qed.

Definition jalr_target (a: mword 32) (imm: mword 12) : mword 32 :=
  update_vec_dec (add_vec a (sign_extend' 32 imm)) 0 ('b"0" : mword 1).

Lemma run_update_elp_state rs1 (st: sstate) : run (update_elp_state rs1) st = Some (tt, st).
Proof.
  unfold update_elp_state. assert (E: currentlyEnabled Ext_Zicfilp = returnM false) by reflexivity. rewrite E.
  rewrite run_bind, run_ret. cbv beta iota. apply run_ret.
Qed.

Lemma run_JALR imm rs1 rd (st: sstate) :
  uint (jalr_target (sget st (ridx rs1)) imm) mod 4 = 0 ->
  run (execute_JALR imm rs1 rd) st =
  Some (RETIRE_SUCCESS, sset (supd st nextPC (jalr_target (sget st (ridx rs1)) imm)) (ridx rd) (st nextPC)).
Proof.
  intros Hal. unfold execute_JALR. rewrite run_bind, run_bind0, run_update_elp_state. cbv beta iota.
  rewrite run_get_next_pc. cbv beta iota.
  rewrite run_bind, rX_bits_run. cbv beta iota. fold (jalr_target (sget st (ridx rs1)) imm).
  rewrite run_bind, run_jump_to by exact Hal. cbv beta iota.
  unfold RETIRE_SUCCESS. cbv iota. runsimp. reflexivity.
Qed.

(** Le répartiteur [execute] envoie chaque constructeur à sa clause. *)
Lemma execute_BTYPE_dispatch imm rs2 rs1 op : execute (BTYPE (imm, rs2, rs1, op)) = execute_BTYPE imm rs2 rs1 op.
Proof. reflexivity. Qed.
Lemma execute_JAL_dispatch imm rd : execute (JAL (imm, rd)) = execute_JAL imm rd.
Proof. reflexivity. Qed.
Lemma execute_JALR_dispatch imm rs1 rd : execute (JALR (imm, rs1, rd)) = execute_JALR imm rs1 rd.
Proof. reflexivity. Qed.
