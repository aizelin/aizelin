(** * T8 : [Rz] à chaque [ecall] des segments de [sim_runx_c]

    DÉMONTRÉ.
    - [stepsEcZ] : comme [stepsEc], mais l'[ecall] exige aussi [Rz] de l'état avant l'appel (ce que demande [EcallLink]).
    - [Rz_stepsEcZ] : si chaque instruction entière du segment vérifie [StepRz] et si [Rz s], alors [stepsEc … s Q] entraîne
      [stepsEcZ … s (Q /\ Rz)] ; [stepsEcZ_mono].
    - [segOK_void], [segOK_recv] : les deux segments d'appel externe vérifient [StepRz].
    - [sim_runx_cz] : [sim_runx_c] avec, en plus, [Rz] de l'état de départ en hypothèse, [segOK] de chaque segment dans la
      conclusion, [Rz] à chaque [ecall] (par [stepsSegsCZ]) et [Rz] de l'état d'arrivée.

    NON FAIT : [Rz] de l'état de départ des programmes (c'est [T8Rz.Rz_s0_prod] / [Rz_s0_cons]) branché dans les boucles ;
    [EcallLink] (T8End.v). *)
From Coq Require Import ZArith List Lia Bool FunctionalExtensionality.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8Step t8.T8Run t8.T8Ext t8.T8Run2 t8.T8Kernel t8.T8Rz t8.T8ExtConf t8.T8RzRun t8.T8RzSeg.
Require Import compcert.riscV.Machregs compcert.backend.Locations compcert.riscV.Conventions1.
Require Import compcert.lib.Coqlib compcert.lib.Integers compcert.common.AST compcert.common.Values
  compcert.common.Memdata compcert.common.Globalenvs compcert.common.Memory compcert.common.Events compcert.riscV.Asm.
Import ListNotations.
Local Open Scope Z_scope.

Fixpoint stepsEcZ (addr: block -> Z -> Z) (m: Memory.Mem.mem) (w: W) (l: list Instruction) (s: st) (P: st -> Prop) : Prop :=
  match l with
  | [] => P s
  | IInstruction i :: r => T8Sim.step i s (fun s1 => stepsEcZ addr m w r s1 P)
  | CSRInstruction Ecall :: r => Rz s /\ forall s1, ecall_contract_at addr m s w s1 -> stepsEcZ addr m w r s1 P
  | _ => False
  end.

Definition segOK (l: list Instruction) : Prop := forall i, In (IInstruction i) l -> StepRz i.

Fixpoint stepsSegsCZ (addr: block -> Z -> Z) (l: list segc) (s: st) (P: st -> Prop) : Prop :=
  match l with
  | [] => P s
  | (m, w, i) :: r => stepsEcZ addr m w i s (fun s1 => stepsSegsCZ addr r s1 P)
  end.

Lemma stepsEcZ_mono addr m w l : forall s (P Q : st -> Prop), (forall s1, P s1 -> Q s1) -> stepsEcZ addr m w l s P -> stepsEcZ addr m w l s Q.
Proof.
  induction l as [|ins r IH]; intros s P Q H HP; [exact (H _ HP)|].
  destruct ins as [i|a|a|a|a|a|a|a|c|a]; cbn [stepsEcZ] in HP |- *; try contradiction.
  - refine (step_mono _ _ _ _ _ HP). intros s1 H1. exact (IH s1 P Q H H1).
  - destruct c; try contradiction. destruct HP as [Hz HP]. split; [exact Hz|].
    intros s1 Hc. exact (IH s1 P Q H (HP s1 Hc)).
Qed.

Lemma Rz_stepsEcZ addr m w (l : list Instruction) :
  segOK l -> forall s Q, Rz s -> stepsEc addr m w l s Q -> stepsEcZ addr m w l s (fun s1 => Q s1 /\ Rz s1).
Proof.
  induction l as [|ins r IH]; intros Hs s Q Hz H.
  - exact (conj H Hz).
  - destruct ins as [i|a|a|a|a|a|a|a|c|a]; cbn [stepsEc stepsEcZ] in H |- *; try contradiction.
    + pose proof (Hs i (or_introl eq_refl) s (fun s1 => stepsEc addr m w r s1 Q) Hz H) as H1.
      refine (step_mono _ _ _ _ _ H1).
      intros s1 (Hr & Hz1).
      exact (IH (fun j Hj => Hs j (or_intror Hj)) s1 Q Hz1 Hr).
    + destruct c; try contradiction.
      split; [exact Hz|].
      intros s1 Hc.
      assert (Hz1 : Rz s1).
      { intros x Hx. destruct Hc as (C1 & _).
        assert (Hb : 0 <= x < MB) by (unfold MB in *; lia).
        assert (Hn : x <> 11) by lia.
        rewrite (C1 x Hb Hn). exact (Hz x Hx). }
      exact (IH (fun j Hj => Hs j (or_intror Hj)) s1 Q Hz1 (H s1 Hc)).
Qed.

Lemma segOK_void k : segOK (void_code k).
Proof.
  unfold segOK, void_code. intros i Hi. cbn [In] in Hi.
  repeat (destruct Hi as [Hi|Hi]; [inversion Hi; subst|]); try contradiction.
  - apply StepRz_addi; lia.
  - apply StepRz_jalr0.
Qed.

Lemma segOK_recv : segOK recv_code.
Proof.
  unfold segOK, recv_code. intros i Hi. cbn [In] in Hi.
  repeat (destruct Hi as [Hi|Hi]; [inversion Hi; subst|]); try contradiction.
  - apply StepRz_addi; lia.
  - apply StepRz_addi; lia.
  - apply StepRz_addi; lia.
  - apply StepRz_jalr0.
Qed.

Section RunXZ.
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

Theorem sim_runx_cz (Inv : regset -> Memory.Mem.mem -> Prop) (Conf : Memory.Mem.mem -> Prop)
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
  exists Ls : list segc, Forall (fun sg => Conf (fst (fst sg))) Ls /\ Forall (fun sg => segOK (snd sg)) Ls /\
    forall s, Rz s -> srel addr rs s -> mrel addr m s ->
    stepsSegsCZ addr Ls s (fun s2 => srel addr rs2 s2 /\ mrel addr m2 s2 /\ Rz s2).
Proof.
  revert H0.
  induction R as [rs m | rs m o ins rs1 m1 n rs2 m2 HPC Hi Hops Hex R IH
                 | rs m ef args t bs o1 k w n rs2 m2 HPC Hfun Hargs Hext Hstub HRA Hrng Hal R IH
                 | rs m ef args t bs o1 nn n rs2 m2 HPC Hfun Hargs Hrp Hext Hstub HRA Hrng Hal R IH]; intros H0.
  - exists []. split; [constructor|]. split; [constructor|]. intros s Hz S M. cbn [stepsSegsCZ]. exact (conj S (conj M Hz)).
  - destruct (expand_code_at env (fn_code f) a0 L (Z.to_nat (Ptrofs.unsigned o)) ins Hexp Hi) as [l Hl].
    assert (Hl': expand env (addr bf (Ptrofs.unsigned o)) ins = Some l).
    { rewrite (addr_bf f bf a0 symaddr (Ptrofs.unsigned o) ltac:(pose proof (Ptrofs.unsigned_range o); lia)). exact Hl. }
    destruct (IH (Hinv o ins rs m rs1 m1 HPC Hi H0 Hex)) as [Ls' [IHF [IHS IH']]].
    assert (Hseg : segOK l) by exact (expand_StepRz ge addr symtab rs m _ _ ins l Hops Hl').
    exists ((m, ZToReg 0, l) :: Ls'). split; [constructor; [exact (Hconf _ _ H0) | exact IHF]|].
    split; [constructor; [exact Hseg | exact IHS]|]. intros s Hz S M.
    destruct (sim_instr_all ge f bf a0 symtab ls symaddr m Hp Hbe Hlay Ha0 Hrange Hlen rs s o ins l S M HPC Hi Hl' Hops)
      as (rs1' & m1' & s1 & Hex' & Hst & Hs1 & Hm1).
    rewrite Hex in Hex'. injection Hex' as E1 E2. subst rs1' m1'.
    cbn [stepsSegsCZ].
    assert (HS : stepsEc addr m (ZToReg 0) l s (fun s2 => Rz s2 -> stepsSegsCZ addr Ls' s2 (fun s3 => srel addr rs2 s3 /\ mrel addr m2 s3 /\ Rz s3))).
    { rewrite (stepsEc_steps _ _ _ _ (expand_iinstr ge addr symtab rs m _ _ _ _ Hops Hl')), Hst.
      intros Hz1. exact (IH' s1 Hz1 Hs1 Hm1). }
    refine (stepsEcZ_mono _ _ _ _ _ _ _ _ (Rz_stepsEcZ addr m _ l Hseg s _ Hz HS)).
    intros s2 (Hp2 & Hz2). exact (Hp2 Hz2).
  - destruct (IH (HinvV rs m ef bs o1 HPC Hfun HRA H0)) as [Ls' [IHF [IHS IH']]].
    exists ((m, w, void_code k) :: Ls'). split; [constructor; [exact (Hconf _ _ H0) | exact IHF]|].
    split; [constructor; [exact (segOK_void k) | exact IHS]|]. intros s Hz S M. cbn [stepsSegsCZ].
    assert (HS : stepsEc addr m w (void_code k) s (fun s2 => Rz s2 -> stepsSegsCZ addr Ls' s2 (fun s3 => srel addr rs2 s3 /\ mrel addr m2 s3 /\ Rz s3))).
    { eapply (sim_ext_void_c addr k rs m s (loc_external_result (ef_sig ef)) bs bf o1 w S M HPC HRA Hrng Hal).
      intros s2 S2 M2 Hz2. exact (IH' s2 Hz2 S2 M2). }
    refine (stepsEcZ_mono _ _ _ _ _ _ _ _ (Rz_stepsEcZ addr m w _ (segOK_void k) s _ Hz HS)).
    intros s2 (Hp2 & Hz2). exact (Hp2 Hz2).
  - destruct (IH (HinvR rs m ef bs o1 nn HPC Hfun HRA H0)) as [Ls' [IHF [IHS IH']]].
    exists ((m, ZToReg (Int.unsigned nn), recv_code) :: Ls'). split; [constructor; [exact (Hconf _ _ H0) | exact IHF]|].
    split; [constructor; [exact segOK_recv | exact IHS]|]. intros s Hz S M. cbn [stepsSegsCZ].
    assert (HS : stepsEc addr m (ZToReg (Int.unsigned nn)) recv_code s (fun s2 => Rz s2 -> stepsSegsCZ addr Ls' s2 (fun s3 => srel addr rs2 s3 /\ mrel addr m2 s3 /\ Rz s3))).
    { eapply (sim_ext_recv_c addr rs m s nn bs bf o1 (ZToReg (Int.unsigned nn)) S M HPC HRA eq_refl Hrng Hal).
      intros s2 S2 M2 Hz2. exact (IH' s2 Hz2 S2 M2). }
    refine (stepsEcZ_mono _ _ _ _ _ _ _ _ (Rz_stepsEcZ addr m _ _ segOK_recv s _ Hz HS)).
    intros s2 (Hp2 & Hz2). exact (Hp2 Hz2).
Qed.

End RunXZ.

Print Assumptions Rz_stepsEcZ.
Print Assumptions sim_runx_cz.
