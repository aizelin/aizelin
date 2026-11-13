(** * T8 : exécution des appels externes avec le contrat de l'[ecall] restreint à la mémoire du programme

    [T8Ext.ecall_contract] quantifie, dans sa dernière composante, sur TOUTE mémoire CompCert liée à l'état réduit ; le noyau
    ne le garantit que pour les mémoires confinées à la pile du processus et au code ([T8Kernel.ecall_contract_conf]).
    Ici le contrat est celui d'une mémoire donnée [m] : [ecall_contract_at addr m s w s'] ; il se déduit de
    [ecall_contract_conf Conf] dès que [Conf m] ([ecall_contract_at_of_conf]).

    DÉMONTRÉ.
    - [stepsEc] : [stepsE] avec ce contrat ; [stepsEc_steps] ([stepsE_steps] pour des instructions sans [ecall]).
    - [sim_ext_void_c], [sim_ext_recv_c] : mêmes énoncés que [T8Ext.sim_ext_void] / [sim_ext_recv] avec [stepsEc].
    - [sim_runx_c] : même énoncé que [T8Run2.sim_runx] avec des segments qui portent la mémoire de CompCert à leur point ;
      sous un invariant d état [Inv rs m] (conservé par les pas d instruction du code de [f] et par les deux étapes externes, et qui entraîne [Conf m]), toutes les mémoires des segments vérifient [Conf].
    Les noms existants ([stepsE], [sim_ext_*], [sim_runx]) ne changent pas.

    NON FAIT : réécrire les boucles de T8Prod.v / T8Cons.v (elles appellent [sim_runx]) avec [sim_runx_c] ; la réécriture ne
    touche que l'appel final ([Inv := Vinv] et [confined_prod] / [confined_cons], T8Conf.v). *)

From Coq Require Import ZArith List Lia Bool FunctionalExtensionality.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8Step t8.T8Run t8.T8Ext t8.T8Run2.
Require Import compcert.riscV.Machregs compcert.backend.Locations compcert.riscV.Conventions1.
Require Import compcert.lib.Coqlib compcert.lib.Integers compcert.common.AST compcert.common.Values
  compcert.common.Memdata compcert.common.Globalenvs compcert.common.Memory compcert.common.Events compcert.riscV.Asm.
Import ListNotations.
Local Open Scope Z_scope.

(** Le contrat de l'[ecall] pour la mémoire CompCert [m] : registres hors [a1] inchangés, [a1 = w], [pc] avance de 4,
    et la relation [mrel] de [m] est conservée. *)
Definition ecall_contract_at (addr: block -> Z -> Z) (m: Memory.Mem.mem) (s: st) (w: W) (s': st) : Prop :=
  (forall x, 0 <= x < MB -> x <> 11 -> regs s' x = regs s x) /\ regs s' 11 = w /\
  pc s' = Utility.add (pc s) (ZToReg 4) /\
  (mrel addr m s -> mrel addr m s').

Lemma ecall_contract_at_of_ctr addr s w s' m : ecall_contract addr s w s' -> ecall_contract_at addr m s w s'.
Proof. intros (A & B & C & D). exact (conj A (conj B (conj C (D m)))). Qed.

Fixpoint stepsEc (addr: block -> Z -> Z) (m: Memory.Mem.mem) (w: W) (l: list Instruction) (s: st) (P: st -> Prop) : Prop :=
  match l with
  | [] => P s
  | IInstruction i :: r => T8Sim.step i s (fun s1 => stepsEc addr m w r s1 P)
  | CSRInstruction Ecall :: r => forall s1, ecall_contract_at addr m s w s1 -> stepsEc addr m w r s1 P
  | _ => False
  end.

Lemma stepsEc_steps addr m w l : all_iinstr l -> forall s P, stepsEc addr m w l s P = steps l s P.
Proof.
  induction l as [|i r IH]; intros H s P; [reflexivity|].
  inversion H as [|? ? Hi Hr]; subst. destruct Hi as [j ->]. cbn [stepsEc steps].
  f_equal. apply functional_extensionality. intros s1. apply IH. exact Hr.
Qed.

Theorem sim_ext_void_c (addr: block -> Z -> Z) (k: Z) rs m s rp bs bf o1 w
  (S: srel addr rs s) (M: mrel addr m s)
  (HPC: rs PC = Vptr bs Ptrofs.zero) (HRA: rs (IR X1) = Vptr bf o1)
  (Hrng: 0 <= addr bf (Ptrofs.unsigned o1) < M32) (Hal: addr bf (Ptrofs.unsigned o1) mod 4 = 0) :
  forall P, (forall s2, srel addr ((set_pair rp Vundef (undef_caller_save_regs rs)) # PC <- (rs (IR X1))) s2 -> mrel addr m s2 -> P s2) ->
  stepsEc addr m w [IInstruction (Addi 17 0 k); CSRInstruction Ecall; IInstruction (Jalr 0 1 0)] s P.
Proof.
  intros P HP.
  pose proof S as S0. destruct S as (R & RP & Pr).
  cbn [stepsEc]. rewrite step_addi. cbv beta.
  intros s2 (C1 & C2 & C3 & C4).
  set (s1 := adv (setr s 17 (Utility.add (getr s 0) (ZToReg k)))) in *.
  assert (G1: getr s2 1 = ZToReg (addr bf (Ptrofs.unsigned o1))).
  { assert (E: getr s2 1 = regs s2 1) by reflexivity. rewrite E.
    assert (H1: 0 <= 1 < MB) by (unfold MB; lia). assert (H2: 1 <> 11) by discriminate.
    rewrite (C1 1 H1 H2).
    assert (E2: regs s1 1 = getr s (rnum X1)) by reflexivity. rewrite E2.
    exact (RP X1 bf o1 HRA). }
  assert (Hal2: Zmod.unsigned (getr s2 1) mod 4 = 0).
  { rewrite G1, unsigned_zreg. rewrite (Z.mod_small (addr bf (Ptrofs.unsigned o1)) 4294967296) by (unfold M32 in Hrng; lia). exact Hal. }
  rewrite step_jalr0 by exact Hal2.
  assert (Gk: forall r, r <> X11 -> r <> X17 -> getr s2 (rnum r) = getr s (rnum r)).
  { intros r N11 N17.
    assert (E1: getr s2 (rnum r) = regs s2 (rnum r)) by (unfold getr; rewrite rnum_pos; reflexivity).
    assert (E2: getr s (rnum r) = regs s (rnum r)) by (unfold getr; rewrite rnum_pos; reflexivity).
    rewrite E1, E2.
    assert (H1: 0 <= rnum r < MB) by (pose proof (rnum_small r); unfold MB; lia).
    assert (H2: rnum r <> 11) by (intro E; apply N11; apply rnum_inj; exact E).
    rewrite (C1 (rnum r) H1 H2).
    change (regs s1 (rnum r)) with (if rnum r =? 17 then (Utility.add (getr s 0) (ZToReg k)) else regs s (rnum r)).
    destruct (rnum r =? 17) eqn:E17; [|reflexivity].
    apply Z.eqb_eq in E17. exfalso. apply N17. apply rnum_inj. exact E17. }
  apply HP.
  - split; [|split].
    + intros r n H. destruct (ext_void_inv rs rp (rs (IR X1)) r (Vint n) ltac:(discriminate) H) as (HU & N10 & N11 & N17).
      rewrite getr_pc_indep. rewrite (Gk r N11 N17). apply R. exact (kept_val rs r (Vint n) ltac:(discriminate) HU).
    + intros r b0 o0 H. destruct (ext_void_inv rs rp (rs (IR X1)) r (Vptr b0 o0) ltac:(discriminate) H) as (HU & N10 & N11 & N17).
      rewrite getr_pc_indep. rewrite (Gk r N11 N17). apply RP. exact (kept_val rs r (Vptr b0 o0) ltac:(discriminate) HU).
    + exists bf, o1. rewrite Pregmap.gss. split; [exact HRA|]. simpl. exact G1.
  - intros b o k0 Hl. rewrite rdb_mkst. apply C4.
    + unfold s1. apply mrel_adv. apply mrel_setr; [unfold MB; lia | exact M].
    + exact Hl.
Qed.

Theorem sim_ext_recv_c (addr: block -> Z -> Z) rs m s n bs bf o1 w
  (S: srel addr rs s) (M: mrel addr m s)
  (HPC: rs PC = Vptr bs Ptrofs.zero) (HRA: rs (IR X1) = Vptr bf o1)
  (Hw: w = ZToReg (Int.unsigned n))
  (Hrng: 0 <= addr bf (Ptrofs.unsigned o1) < M32) (Hal: addr bf (Ptrofs.unsigned o1) mod 4 = 0) :
  forall P, (forall s2, srel addr ((set_pair (One (IR X10)) (Vint n) (undef_caller_save_regs rs)) # PC <- (rs (IR X1))) s2 -> mrel addr m s2 -> P s2) ->
  stepsEc addr m w [IInstruction (Addi 11 0 (-1)); IInstruction (Addi 17 0 2); CSRInstruction Ecall;
                 IInstruction (Addi 10 11 0); IInstruction (Jalr 0 1 0)] s P.
Proof.
  intros P HP.
  pose proof S as S0. destruct S as (R & RP & Pr).
  cbn [stepsEc]. rewrite step_addi. cbv beta. rewrite step_addi. cbv beta.
  intros s2 (C1 & C2 & C3 & C4).
  set (sA := adv (setr s 11 (Utility.add (getr s 0) (ZToReg (-1))))) in *.
  set (sB := adv (setr sA 17 (Utility.add (getr sA 0) (ZToReg 2)))) in *.
  assert (Gs: forall x, x <> 11 -> x <> 17 -> regs sB x = regs s x).
  { intros x N11 N17.
    change (regs sB x) with (if x =? 17 then (Utility.add (getr sA 0) (ZToReg 2)) else regs sA x).
    change (regs sA x) with (if x =? 11 then (Utility.add (getr s 0) (ZToReg (-1))) else regs s x).
    destruct (x =? 17) eqn:E17; [apply Z.eqb_eq in E17; congruence|].
    destruct (x =? 11) eqn:E11; [apply Z.eqb_eq in E11; congruence|]. reflexivity. }
  assert (G2: forall x, 0 <= x < MB -> x <> 11 -> x <> 17 -> regs s2 x = regs s x).
  { intros x Hx N11 N17. rewrite (C1 x Hx N11). apply Gs; assumption. }
  assert (G1: getr s2 1 = ZToReg (addr bf (Ptrofs.unsigned o1))).
  { assert (E: getr s2 1 = regs s2 1) by reflexivity. rewrite E.
    assert (H1: 0 <= 1 < MB) by (unfold MB; lia).
    rewrite (G2 1 H1 ltac:(discriminate) ltac:(discriminate)).
    assert (E2: regs s 1 = getr s (rnum X1)) by reflexivity. rewrite E2.
    exact (RP X1 bf o1 HRA). }
  assert (Ga0: getr s2 11 = w).
  { assert (E: getr s2 11 = regs s2 11) by reflexivity. rewrite E. exact C2. }
  rewrite step_addi. cbv beta. rewrite Ga0, add_zero_r.
  set (s3 := adv (setr s2 10 w)).
  assert (G31: getr s3 1 = ZToReg (addr bf (Ptrofs.unsigned o1))).
  { rewrite <- G1. unfold s3. rewrite getr_adv. unfold getr at 1. simpl.
    unfold setr. simpl. unfold getr. simpl. reflexivity. }
  assert (Hal2: Zmod.unsigned (getr s3 1) mod 4 = 0).
  { rewrite G31, unsigned_zreg. rewrite (Z.mod_small (addr bf (Ptrofs.unsigned o1)) 4294967296) by (unfold M32 in Hrng; lia). exact Hal. }
  rewrite step_jalr0 by exact Hal2.
  assert (Gk: forall r, r <> X10 -> r <> X11 -> r <> X17 -> getr s3 (rnum r) = getr s (rnum r)).
  { intros r N10 N11 N17.
    assert (E3: getr s3 (rnum r) = getr s2 (rnum r)).
    { unfold s3. rewrite getr_adv. change (getr (setr s2 10 w) (rnum r)) with (getr (setr s2 (rnum X10) w) (rnum r)). apply setr_get_other. intro E; apply N10; symmetry; exact E. }
    rewrite E3.
    assert (E1: getr s2 (rnum r) = regs s2 (rnum r)) by (unfold getr; rewrite rnum_pos; reflexivity).
    assert (E2: getr s (rnum r) = regs s (rnum r)) by (unfold getr; rewrite rnum_pos; reflexivity).
    rewrite E1, E2.
    apply G2; [pose proof (rnum_small r); unfold MB; lia | intro E; apply N11; apply rnum_inj; exact E | intro E; apply N17; apply rnum_inj; exact E]. }
  assert (G10: getr s3 (rnum X10) = w).
  { unfold s3. rewrite getr_adv. change (getr (setr s2 10 w) (rnum X10)) with (getr (setr s2 (rnum X10) w) (rnum X10)). apply setr_get_same. }
  apply HP.
  - split; [|split].
    + intros r n0 H. destruct (ext_res_inv rs n (rs (IR X1)) r (Vint n0) ltac:(discriminate) H) as [(E1 & E2)|(HU & N10 & N11 & N17)].
      * subst r. injection E2 as E2. subst n0. rewrite getr_pc_indep, G10, Hw. reflexivity.
      * rewrite getr_pc_indep. rewrite (Gk r N10 N11 N17). apply R. exact (kept_val rs r (Vint n0) ltac:(discriminate) HU).
    + intros r b0 o0 H. destruct (ext_res_inv rs n (rs (IR X1)) r (Vptr b0 o0) ltac:(discriminate) H) as [(E1 & E2)|(HU & N10 & N11 & N17)].
      * discriminate E2.
      * rewrite getr_pc_indep. rewrite (Gk r N10 N11 N17). apply RP. exact (kept_val rs r (Vptr b0 o0) ltac:(discriminate) HU).
    + exists bf, o1. rewrite Pregmap.gss. split; [exact HRA|]. simpl. exact G31.
  - intros b o k0 Hl. rewrite rdb_mkst.
    assert (M3: mrel addr m s3).
    { unfold s3. apply mrel_adv. apply mrel_setr; [unfold MB; lia|]. apply C4.
      unfold sB, sA. apply mrel_adv. apply mrel_setr; [unfold MB; lia|]. apply mrel_adv. apply mrel_setr; [unfold MB; lia|]. exact M. }
    apply M3. exact Hl.
Qed.

(** * [sim_runx_c] : [sim_runx] avec des segments qui portent la mémoire de CompCert *)

Definition segc := (Memory.Mem.mem * W * list Instruction)%type.

Fixpoint stepsSegsC (addr: block -> Z -> Z) (l: list segc) (s: st) (P: st -> Prop) : Prop :=
  match l with
  | [] => P s
  | (m, w, i) :: r => stepsEc addr m w i s (fun s1 => stepsSegsC addr r s1 P)
  end.

Section RunXC.
Variables (ge: genv) (f: function) (bf: block) (a0: Z) (symtab ls: list (positive * Z)) (L: list Instruction)
          (symaddr: block -> Z -> Z).
Variable Hp : Archi.ptr64 = false.
Variable Hbe : Archi.big_endian = false.
Variable Hlay : layout a0 (fn_code f) = Some ls.
Variable Hexp : expand_code (mkenv (assoc symtab) (assoc ls)) a0 (fn_code f) = Some L.
Variable Ha0 : a0 mod 4 = 0.
Variable Hrange : forall i, 0 <= iaddr a0 (fn_code f) i < M32.
Variable Hlen : Z.of_nat (length (fn_code f)) < M32.
Variables (stub_void: block -> Z -> Prop) (stub_recv: block -> Prop).
Local Notation addr := (laddr bf a0 (fn_code f) symaddr).
Local Notation env := (mkenv (assoc symtab) (assoc ls)).
Local Notation runx_ok := (runx_ok ge f bf a0 symtab symaddr stub_void stub_recv).

(** [Inv rs m] : invariant sur l'état CompCert ((rs, m)) ; [Hinv] : conservé par un pas d'instruction du code de [f] ;
    [HinvV], [HinvR] : conservé par les deux étapes externes (la mémoire est inchangée, [rs] change) ; [Hconf] : il entraîne
    [Conf] de la mémoire.  Toutes les mémoires des segments vérifient alors [Conf]. *)
Theorem sim_runx_c (Inv : regset -> Memory.Mem.mem -> Prop) (Conf : Memory.Mem.mem -> Prop)
  (Hconf : forall rs m, Inv rs m -> Conf m)
  (Hinv : forall o ins rs m rs1 m1, rs PC = Vptr bf o ->
          nth_error (fn_code f) (Z.to_nat (Ptrofs.unsigned o)) = Some ins -> Inv rs m ->
          exec_instr ge f ins rs m = Next rs1 m1 -> Inv rs1 m1)
  (HinvV : forall rs m ef bs o1, rs PC = Vptr bs Ptrofs.zero -> Genv.find_funct_ptr ge bs = Some (External ef) ->
          rs (IR X1) = Vptr bf o1 -> Inv rs m ->
          Inv ((set_pair (loc_external_result (ef_sig ef)) Vundef (undef_caller_save_regs rs)) # PC <- (rs (IR X1))) m)
  (HinvR : forall rs m ef bs o1 nn, rs PC = Vptr bs Ptrofs.zero -> Genv.find_funct_ptr ge bs = Some (External ef) ->
          rs (IR X1) = Vptr bf o1 -> Inv rs m ->
          Inv ((set_pair (One (IR X10)) (Vint nn) (undef_caller_save_regs rs)) # PC <- (rs (IR X1))) m)
  n rs m rs2 m2 (R: runx_ok rs m n rs2 m2) (H0 : Inv rs m) :
  exists Ls : list segc, Forall (fun sg => Conf (fst (fst sg))) Ls /\
    forall s, srel addr rs s -> mrel addr m s ->
    stepsSegsC addr Ls s (fun s2 => srel addr rs2 s2 /\ mrel addr m2 s2).
Proof.
  revert H0.
  induction R as [rs m | rs m o ins rs1 m1 n rs2 m2 HPC Hi Hops Hex R IH
                 | rs m ef args t bs o1 k w n rs2 m2 HPC Hfun Hargs Hext Hstub HRA Hrng Hal R IH
                 | rs m ef args t bs o1 nn n rs2 m2 HPC Hfun Hargs Hrp Hext Hstub HRA Hrng Hal R IH]; intros H0.
  - exists []. split; [constructor|]. intros s S M. cbn [stepsSegsC]. split; assumption.
  - destruct (expand_code_at env (fn_code f) a0 L (Z.to_nat (Ptrofs.unsigned o)) ins Hexp Hi) as [l Hl].
    assert (Hl': expand env (addr bf (Ptrofs.unsigned o)) ins = Some l).
    { rewrite (addr_bf f bf a0 symaddr (Ptrofs.unsigned o) ltac:(pose proof (Ptrofs.unsigned_range o); lia)). exact Hl. }
    destruct (IH (Hinv o ins rs m rs1 m1 HPC Hi H0 Hex)) as [Ls' [IHF IH']].
    exists ((m, ZToReg 0, l) :: Ls'). split; [constructor; [exact (Hconf _ _ H0) | exact IHF]|]. intros s S M.
    destruct (sim_instr_all ge f bf a0 symtab ls symaddr m Hp Hbe Hlay Ha0 Hrange Hlen rs s o ins l S M HPC Hi Hl' Hops)
      as (rs1' & m1' & s1 & Hex' & Hst & Hs1 & Hm1).
    rewrite Hex in Hex'. injection Hex' as E1 E2. subst rs1' m1'.
    cbn [stepsSegsC]. rewrite (stepsEc_steps _ _ _ _ (expand_iinstr ge addr symtab rs m _ _ _ _ Hops Hl')), Hst.
    exact (IH' s1 Hs1 Hm1).
  - destruct (IH (HinvV rs m ef bs o1 HPC Hfun HRA H0)) as [Ls' [IHF IH']].
    exists ((m, w, void_code k) :: Ls'). split; [constructor; [exact (Hconf _ _ H0) | exact IHF]|]. intros s S M. cbn [stepsSegsC].
    eapply (sim_ext_void_c addr k rs m s (loc_external_result (ef_sig ef)) bs bf o1 w S M HPC HRA Hrng Hal).
    intros s2 S2 M2. exact (IH' s2 S2 M2).
  - destruct (IH (HinvR rs m ef bs o1 nn HPC Hfun HRA H0)) as [Ls' [IHF IH']].
    exists ((m, ZToReg (Int.unsigned nn), recv_code) :: Ls'). split; [constructor; [exact (Hconf _ _ H0) | exact IHF]|]. intros s S M. cbn [stepsSegsC].
    eapply (sim_ext_recv_c addr rs m s nn bs bf o1 (ZToReg (Int.unsigned nn)) S M HPC HRA eq_refl Hrng Hal).
    intros s2 S2 M2. exact (IH' s2 S2 M2).
Qed.

End RunXC.

Print Assumptions sim_ext_void_c.
Print Assumptions sim_ext_recv_c.
Print Assumptions sim_runx_c.
