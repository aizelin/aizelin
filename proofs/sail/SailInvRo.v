(** * Zicsr sur les CSR en lecture seule (0xF11 à 0xF15) : trap illégal à l'écriture, lecture sans effet (fichier engendré)

    mvendorid, marchid, mimpid, mhartid, mconfigptr.  Écriture ([wr_needed]) : Sail refuse l'accès ([check_CSR_access] : CSRWrite ou CSRReadWrite sur un CSR
    de bits 11:10 = 3) et la spécification lève l'exception 2 ; [InvM_CSR_<hex>_w_{reg,imm}] : entrée en trap des deux côtés, [rel] et [InvM] conservés
    (par [SailInvIllegal.InvM_illegal_trap]).  Lecture (csrrs/csrrc avec rs1 = x0 ou imm = 0) : [InvM_CSR_<hex>_r_{reg,imm}], les deux côtés réussissent,
    seul rd change, [InvM] conservé.  La valeur lue par Sail (registre du modèle) n'est pas comparée à celle de la spécification (0).
    Fichier engendré par [scripts/sail-gen-inv-ro.py].

    Axiomes : ceux de [SailInvCnt] et [SailCsrUndefTrap]. *)

Set Default Timeout 900.
From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Utility.FreeMonad riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute.
Require Import riscv.Spec.ExecuteCSR riscv.Spec.CSR riscv.Spec.CSRField riscv.Spec.CSRGetSet.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailBytes Aizelin.Sail.SailBitsZ Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrSpec
  Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailCsrGen Aizelin.Sail.SailCsrSpecGen Aizelin.Sail.SailCsrBr Aizelin.Sail.SailEquivCsrGen
  Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailCsrInst Aizelin.Sail.SailMret Aizelin.Sail.SailTrap Aizelin.Sail.SailDecode
  Aizelin.Sail.SailTrapSpec Aizelin.Sail.SailIllegalSpec Aizelin.Sail.SailIllegalSail Aizelin.Sail.SailIllegalEq
  Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvIllegal Aizelin.Sail.SailCsrUndef Aizelin.Sail.SailCsrUndefTrap Aizelin.Sail.SailInvCnt Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailCsrBr Aizelin.Sail.SailCsrSpecGen.
Require Import riscv.Spec.CSRSpec.
Import Defs.
Local Open Scope Z_scope.

Definition iW (i: InstructionCSR) : bool :=
  match i with
  | Csrrw _ _ _ | Csrrwi _ _ _ => true
  | Csrrs _ r _ | Csrrc _ r _ => negb (Z.eqb r 0)
  | Csrrsi _ z _ | Csrrci _ z _ => negb (Z.eqb z 0)
  | _ => false
  end.

Lemma ro_access_w (op: csrop) (b isz: bool) : wr_needed op isz ->
  csr_access_type op b isz = CSRWrite \/ csr_access_type op b isz = CSRReadWrite.
Proof.
  destruct op, b, isz; cbv [wr_needed csr_access_type]; intros H;
    first [ (left; reflexivity) | (right; reflexivity) | (exfalso; discriminate H) ].
Qed.

Lemma ro_access_r (op: csrop) (b isz: bool) : (match op with CSRRW => False | _ => isz = true end) -> csr_access_type op b isz = CSRRead.
Proof. destruct op, b; cbv [csr_access_type]; intros H; first [ contradiction | (rewrite H; reflexivity) ]. Qed.

Lemma iW_reg (op: csrop) (rs1: regidx) (rd cnum: Z) : wr_needed op (generic_eq rs1 zreg) -> iW (csr_ci_reg op rd (ridx rs1) cnum) = true.
Proof.
  destruct op; cbv [wr_needed csr_ci_reg iW]; intros H; [reflexivity | | ];
    rewrite gz_regidx in H; rewrite H; reflexivity.
Qed.

Lemma iW_imm (op: csrop) (imm: mword 5) (rd cnum: Z) : wr_needed op (eq_vec imm (zeros' 5)) -> iW (csr_ci_imm op rd (uint imm) cnum) = true.
Proof.
  destruct op; cbv [wr_needed csr_ci_imm iW]; intros H; [reflexivity | | ];
    rewrite gz_imm in H; rewrite H; reflexivity.
Qed.

Section Ro.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation rel := (@rel Mem Registers).

  Variable c : mword 12.
  Variable rdv : sstate -> mword 32.
  Hypothesis hRead : forall st, run (read_CSR c) st = Some (rdv st, st).
  Hypothesis hCheckW : forall acc, (acc = CSRWrite \/ acc = CSRReadWrite) -> check_CSR_result c Machine acc = returnM (CSR_Illegal tt).
  Hypothesis hCheckR : forall st, run (check_CSR_result c Machine CSRRead) st = Some (CSR_Check_OK tt, st).
  Hypothesis hExt : ext_check_CSR c Machine CSRRead = true.
  Hypothesis hCbR : forall st v, run (csr_id_read_callback c v) st = Some (tt, st).
  Hypothesis hn344 : eq_vec c (Ox"344") = false.
  Hypothesis hn144 : eq_vec c (Ox"144") = false.
  Variable cnum : Z.
  Variable X : Spec.CSR.CSR.
  Variable g : PrivRegs -> Z.
  Hypothesis hX : Spec.CSR.lookupCSR cnum = X.
  Hypothesis hGet : forall s : MPrivMachine, exec_free (CSRGetSet.getCSR X) s = ONormal (g s.(mpcsrs)) s.
  Hypothesis hRO : Z.eqb (bitSlice cnum 10 12) 3 = true.
  Hypothesis hPermR : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice cnum 8 10)))
    (andb (Z.eqb (bitSlice cnum 10 12) 3) false)) (negb (ExecuteCSR.csr_exists cnum)) = false.

  (** Sail, écriture : accès refusé. *)
  Lemma ro_doCSR_w (v: mword 32) (rd: regidx) (op: csrop) (acc: CSRAccessType) (st: sstate) :
    st cur_privilege = Machine -> (acc = CSRWrite \/ acc = CSRReadWrite) ->
    run (doCSR c v rd op acc) st = Some (Illegal_Instruction tt, st).
  Proof using All.
    intros Hp Ha. unfold doCSR. rewrite run_bind, run_rd, Hp. cbv iota. rewrite (hCheckW acc Ha). reflexivity.
  Qed.

  Lemma ro_exec_reg_w (rs1 rd: regidx) (op: csrop) (st: sstate) :
    st cur_privilege = Machine -> wr_needed op (generic_eq rs1 zreg) ->
    run (execute_CSRReg c rs1 rd op) st = Some (Illegal_Instruction tt, st).
  Proof using All.
    intros Hp Hw. unfold execute_CSRReg. cbv zeta. rewrite run_bind, rX_bits_run. cbv iota beta.
    exact (ro_doCSR_w _ rd op _ st Hp (ro_access_w op _ _ Hw)).
  Qed.

  Lemma ro_exec_imm_w (imm: mword 5) (rd: regidx) (op: csrop) (st: sstate) :
    st cur_privilege = Machine -> wr_needed op (eq_vec imm (zeros' 5)) ->
    run (execute_CSRImm c imm rd op) st = Some (Illegal_Instruction tt, st).
  Proof using All.
    intros Hp Hw. unfold execute_CSRImm. cbv zeta.
    exact (ro_doCSR_w _ rd op _ st Hp (ro_access_w op _ _ Hw)).
  Qed.

  (** Sail, lecture : accès accordé, seul rd change. *)
  Lemma ro_doCSR_r (op: csrop) (v: mword 32) (rd: regidx) (st: sstate) : st cur_privilege = Machine ->
    run (doCSR c v rd op CSRRead) st = Some (RETIRE_SUCCESS, sset st (ridx rd) (rdv st)).
  Proof using All.
    intros H. unfold doCSR. rewrite run_read_reg_bind, H. cbv iota.
    rewrite run_bind, hCheckR. cbv iota beta.
    rewrite run_read_reg_bind, H. cbv iota.
    rewrite hExt. change (not true) with false. cbv iota.
    rewrite gen_ne_true_rd. cbv iota beta. rewrite run_bind, hRead. cbv iota beta.
    rewrite hn344, hn144. cbv iota beta. rewrite run_bind, run_ret. cbv iota beta.
    rewrite gen_eq_true_rd. cbv iota. rewrite run_bind0, run_bind0, hCbR, wX_bits_run, run_ret. reflexivity.
  Qed.

  Lemma ro_exec_reg_r (rs1 rd: regidx) (op: csrop) (st: sstate) :
    st cur_privilege = Machine -> (match op with CSRRW => False | _ => generic_eq rs1 zreg = true end) ->
    run (execute_CSRReg c rs1 rd op) st = Some (RETIRE_SUCCESS, sset st (ridx rd) (rdv st)).
  Proof using All.
    intros Hp Hz. unfold execute_CSRReg. cbv zeta. rewrite run_bind, rX_bits_run. cbv iota beta.
    rewrite (ro_access_r op (generic_eq rd zreg) _ Hz). exact (ro_doCSR_r op _ rd st Hp).
  Qed.

  Lemma ro_exec_imm_r (imm: mword 5) (rd: regidx) (op: csrop) (st: sstate) :
    st cur_privilege = Machine -> (match op with CSRRW => False | _ => eq_vec imm (zeros' 5) = true end) ->
    run (execute_CSRImm c imm rd op) st = Some (RETIRE_SUCCESS, sset st (ridx rd) (rdv st)).
  Proof using All.
    intros Hp Hz. unfold execute_CSRImm. cbv zeta.
    rewrite (ro_access_r op (generic_eq rd zreg) _ Hz). exact (ro_doCSR_r op _ rd st Hp).
  Qed.

  (** Spécification, écriture : checkPermissions lève l'exception 2. *)
  Lemma ro_exec_perm {A} (isW: bool) (k: unit -> free _ _ A) (s: MPrivMachine) :
    isW = true ->
    exists s', exec_free (Monads.Bind (checkPermissions isW cnum) k) s = OEarly s' /\ trap_result s s' 2.
  Proof using All.
    intros HW. cbv [checkPermissions]. rewrite exec_free_bind, exec_free_bind, ef_getPrivMode. cbv beta iota.
    cbv [Monads.when].
    assert (E : orb (orb (PrivMode_ltb (mpmode s) (decodePrivMode (bitSlice cnum 8 10))) (andb (Z.eqb (bitSlice cnum 10 12) 3) isW))
                    (negb (ExecuteCSR.csr_exists cnum)) = true).
    { rewrite hRO, HW. cbn [andb]. rewrite Bool.orb_true_r. reflexivity. }
    rewrite E. cbv iota.
    destruct (exec_raise 2 s ltac:(lia) (trap_okb_raised 2 (regToZ_unsigned (spc s)) (mpcsrs s) ltac:(tauto))) as (s' & E1 & R).
    rewrite E1. exists s'. split; [reflexivity | exact R].
  Qed.

  Lemma ro_exec_csr_w (i: InstructionCSR) (s: MPrivMachine) :
    (match i with Csrrw _ _ c' | Csrrs _ _ c' | Csrrc _ _ c' | Csrrwi _ _ c' | Csrrsi _ _ c' | Csrrci _ _ c' => c' = cnum | _ => False end) ->
    iW i = true ->
    exists s', exec_free (Execute.execute (CSRInstruction i)) s = OEarly s' /\ trap_result s s' 2.
  Proof using All.
    intros Hi HW. change (Execute.execute (CSRInstruction i)) with (ExecuteCSR.execute i).
    destruct i; try contradiction; cbn in HW; cbv [ExecuteCSR.execute]; rewrite Hi; apply ro_exec_perm; exact HW.
  Qed.

  (** Spécification, lecture : checkPermissions false passe, rien n'est écrit. *)
  Lemma ro_gen_perm0 {T} (k: unit -> free _ _ T) (s: MPrivMachine) : s.(mpmode) = Spec.Machine.Machine ->
    exec_free (Monads.Bind (checkPermissions false cnum) k) s = exec_free (k tt) s.
  Proof using All.
    intros Hm. cbv [checkPermissions]. rewrite exec_free_bind, exec_free_bind, ef_getPrivMode, Hm. cbv beta iota.
    rewrite hPermR. cbv [Monads.when]. cbv iota beta.
    change (exec_free (Monads.Return tt) s) with (ONormal tt s : outcome unit MPrivMachine). cbv iota. reflexivity.
  Qed.

  Lemma ro_gen_getCSR {T} (k: W -> free _ _ T) (s: MPrivMachine) :
    exec_free (Monads.Bind (CSRSpec.getCSR X) k) s = exec_free (k (ZToReg (g s.(mpcsrs)))) s.
  Proof using All.
    change (CSRSpec.getCSR X) with (Monads.Bind (CSRGetSet.getCSR X) (fun r => Monads.Return (ZToReg r))).
    rewrite exec_free_bind, exec_free_bind, hGet. cbv iota beta.
    change (exec_free (Monads.Return (ZToReg (g (mpcsrs s)))) s) with (ONormal (ZToReg (g (mpcsrs s))) s : outcome (W) MPrivMachine).
    cbv iota. reflexivity.
  Qed.

  Lemma ro_when_false {T} (x: W) (k: unit -> free _ _ T) (s: MPrivMachine) :
    exec_free (Monads.Bind (Monads.when false (CSRSpec.setCSR X x)) k) s = exec_free (k tt) s.
  Proof using All.
    cbv [Monads.when].
    change (exec_free (Monads.Bind (Monads.Return tt) k) s) with (exec_free (k tt) s). reflexivity.
  Qed.

  Local Notation EX i := (exec_free (Execute.execute (CSRInstruction i))).

  Lemma ro_Csrrs rd rs1 (s: MPrivMachine) : s.(mpmode) = Spec.Machine.Machine -> Z.eqb rs1 0 = true ->
    EX (Csrrs rd rs1 cnum) s = ONormal tt (upd_regs s rd (ZToReg (g s.(mpcsrs)))).
  Proof using All.
    intros Hm Hz. change (Execute.execute (CSRInstruction (Csrrs rd rs1 cnum))) with (ExecuteCSR.execute (Csrrs rd rs1 cnum)).
    cbv [ExecuteCSR.execute]. rewrite hX. rewrite Hz. cbn [negb]. rewrite (ro_gen_perm0 _ s Hm).
    rewrite exec_free_bind, ef_getRegister'. cbv iota beta.
    rewrite ro_gen_getCSR, ro_when_false. cbv iota beta. rewrite (exec_alu0 rd). reflexivity.
  Qed.

  Lemma ro_Csrrc rd rs1 (s: MPrivMachine) : s.(mpmode) = Spec.Machine.Machine -> Z.eqb rs1 0 = true ->
    EX (Csrrc rd rs1 cnum) s = ONormal tt (upd_regs s rd (ZToReg (g s.(mpcsrs)))).
  Proof using All.
    intros Hm Hz. change (Execute.execute (CSRInstruction (Csrrc rd rs1 cnum))) with (ExecuteCSR.execute (Csrrc rd rs1 cnum)).
    cbv [ExecuteCSR.execute]. rewrite hX. rewrite Hz. cbn [negb]. rewrite (ro_gen_perm0 _ s Hm).
    rewrite exec_free_bind, ef_getRegister'. cbv iota beta.
    rewrite ro_gen_getCSR, ro_when_false. cbv iota beta. rewrite (exec_alu0 rd). reflexivity.
  Qed.

  Lemma ro_Csrrsi rd zimm (s: MPrivMachine) : s.(mpmode) = Spec.Machine.Machine -> Z.eqb zimm 0 = true ->
    EX (Csrrsi rd zimm cnum) s = ONormal tt (upd_regs s rd (ZToReg (g s.(mpcsrs)))).
  Proof using All.
    intros Hm Hz. change (Execute.execute (CSRInstruction (Csrrsi rd zimm cnum))) with (ExecuteCSR.execute (Csrrsi rd zimm cnum)).
    cbv [ExecuteCSR.execute]. rewrite hX. rewrite Hz. cbn [negb]. rewrite (ro_gen_perm0 _ s Hm).
    rewrite ro_gen_getCSR, ro_when_false. cbv iota beta. rewrite (exec_alu0 rd). reflexivity.
  Qed.

  Lemma ro_Csrrci rd zimm (s: MPrivMachine) : s.(mpmode) = Spec.Machine.Machine -> Z.eqb zimm 0 = true ->
    EX (Csrrci rd zimm cnum) s = ONormal tt (upd_regs s rd (ZToReg (g s.(mpcsrs)))).
  Proof using All.
    intros Hm Hz. change (Execute.execute (CSRInstruction (Csrrci rd zimm cnum))) with (ExecuteCSR.execute (Csrrci rd zimm cnum)).
    cbv [ExecuteCSR.execute]. rewrite hX. rewrite Hz. cbn [negb]. rewrite (ro_gen_perm0 _ s Hm).
    rewrite ro_gen_getCSR, ro_when_false. cbv iota beta. rewrite (exec_alu0 rd). reflexivity.
  Qed.

  Local Notation trapconcl st s s' st1 := (rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine).

  Theorem InvM_ro_w_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) (w: mword 32) :
    wr_needed op (generic_eq rs1 zreg) ->
    InvM st (mpcsrs s) -> rel st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st1 s', run (execute_CSRReg c rs1 rd op) st = Some (Illegal_Instruction tt, st)
      /\ run (handle_exception (ctx_illegal w)) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) cnum))) s = OEarly s'
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof using All.
    intros Hw Hi Hrel Hcp Hmd.
    destruct (ro_exec_csr_w (csr_ci_reg op (ridx rd) (ridx rs1) cnum) s ltac:(destruct op; exact eq_refl) (iW_reg op rs1 (ridx rd) cnum Hw)) as (s' & E & Tr).
    destruct (InvM_illegal_trap st s s' w Hi Hrel Hcp Hmd Tr) as (st1 & R & Hr & HI & Hpv & Hmd').
    exists st1, s'. exact (conj (ro_exec_reg_w rs1 rd op st Hcp Hw) (conj R (conj E (conj Hr (conj HI (conj Hpv Hmd')))))).
  Qed.

  Theorem InvM_ro_w_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) (w: mword 32) :
    wr_needed op (eq_vec imm (zeros' 5)) ->
    InvM st (mpcsrs s) -> rel st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st1 s', run (execute_CSRImm c imm rd op) st = Some (Illegal_Instruction tt, st)
      /\ run (handle_exception (ctx_illegal w)) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) cnum))) s = OEarly s'
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof using All.
    intros Hw Hi Hrel Hcp Hmd.
    destruct (ro_exec_csr_w (csr_ci_imm op (ridx rd) (uint imm) cnum) s ltac:(destruct op; exact eq_refl) (iW_imm op imm (ridx rd) cnum Hw)) as (s' & E & Tr).
    destruct (InvM_illegal_trap st s s' w Hi Hrel Hcp Hmd Tr) as (st1 & R & Hr & HI & Hpv & Hmd').
    exists st1, s'. exact (conj (ro_exec_imm_w imm rd op st Hcp Hw) (conj R (conj E (conj Hr (conj HI (conj Hpv Hmd')))))).
  Qed.

  Theorem InvM_ro_r_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    (match op with CSRRW => False | _ => generic_eq rs1 zreg = true end) ->
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg c rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) cnum))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof using All.
    intros Hz HI Hp Hm.
    assert (Hps: prot_same st (sset st (ridx rd) (rdv st))) by exact (prot_same_sset st (ridx rd) (rdv st)).
    assert (Hz0 : op <> CSRRW /\ Z.eqb (ridx rs1) 0 = true).
    { destruct op; try contradiction; (rewrite gz_regidx in Hz; split; [discriminate | exact Hz]). }
    destruct Hz0 as [Hn Hz0].
    refine (ex_intro _ (sset st (ridx rd) (rdv st)) (ex_intro _ (upd_regs s (ridx rd) (ZToReg (g s.(mpcsrs)))) (conj _ (conj _ (conj _ _))))).
    - exact (ro_exec_reg_r rs1 rd op st Hp Hz).
    - destruct op; cbv [csr_ci_reg]; [contradiction | exact (ro_Csrrs _ _ s Hm Hz0) | exact (ro_Csrrc _ _ s Hm Hz0)].
    - exact (invM_noncsr st _ _ Hps HI).
    - rewrite (Hps _ prot_priv). exact Hp.
  Qed.

  Theorem InvM_ro_r_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    (match op with CSRRW => False | _ => eq_vec imm (zeros' 5) = true end) ->
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm c imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) cnum))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof using All.
    intros Hz HI Hp Hm.
    assert (Hps: prot_same st (sset st (ridx rd) (rdv st))) by exact (prot_same_sset st (ridx rd) (rdv st)).
    assert (Hz0 : Z.eqb (uint imm) 0 = true).
    { destruct op; try contradiction; rewrite gz_imm in Hz; exact Hz. }
    refine (ex_intro _ (sset st (ridx rd) (rdv st)) (ex_intro _ (upd_regs s (ridx rd) (ZToReg (g s.(mpcsrs)))) (conj _ (conj _ (conj _ _))))).
    - exact (ro_exec_imm_r imm rd op st Hp Hz).
    - destruct op; cbv [csr_ci_imm]; [contradiction | exact (ro_Csrrsi _ _ s Hm Hz0) | exact (ro_Csrrci _ _ s Hm Hz0)].
    - exact (invM_noncsr st _ _ Hps HI).
    - rewrite (Hps _ prot_priv). exact Hp.
  Qed.
End Ro.


(** CSR 0xF11 : mvendorid *)
Lemma mF11_read : read_CSR (Ox"F11") = (read_reg mvendorid >>= fun w => returnM (zero_extend' 32 w)).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Definition mF11_rdv (st: sstate) : mword 32 := zero_extend' 32 (st mvendorid).
Lemma mF11_hRead (st: sstate) : run (read_CSR (Ox"F11")) st = Some (mF11_rdv st, st).
Proof. rewrite mF11_read. reflexivity. Qed.
Lemma mF11_checkW (acc: CSRAccessType) : (acc = CSRWrite \/ acc = CSRReadWrite) -> check_CSR_result (Ox"F11") Machine acc = returnM (CSR_Illegal tt).
Proof. intros [-> | ->]; vm_compute; reflexivity. Qed.
Lemma mF11_checkR (st: sstate) : run (check_CSR_result (Ox"F11") Machine CSRRead) st = Some (CSR_Check_OK tt, st).
Proof. vm_compute. reflexivity. Qed.
Lemma mF11_ext : ext_check_CSR (Ox"F11") Machine CSRRead = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mF11_rcb (st: sstate) v : run (csr_id_read_callback (Ox"F11") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mF11_n344 : eq_vec (Ox"F11" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mF11_n144 : eq_vec (Ox"F11" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mF11_lookup : Spec.CSR.lookupCSR 3857 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mF11_ro : Z.eqb (bitSlice 3857 10 12) 3 = true. Proof. vm_compute. reflexivity. Qed.
Lemma mF11_permR : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 3857 8 10)))
    (andb (Z.eqb (bitSlice 3857 10 12) 3) false)) (negb (ExecuteCSR.csr_exists 3857)) = false.
Proof. vm_compute. reflexivity. Qed.

Section IF11.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation rel := (@rel Mem Registers).

  Lemma mF11_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_F11_w_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) (w: mword 32) :
    wr_needed op (generic_eq rs1 zreg) ->
    InvM st (mpcsrs s) -> rel st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st1 s', run (execute_CSRReg (Ox"F11") rs1 rd op) st = Some (Illegal_Instruction tt, st)
      /\ run (handle_exception (ctx_illegal w)) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 3857))) s = OEarly s'
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    exact (InvM_ro_w_reg (Ox"F11") mF11_rdv mF11_hRead mF11_checkW mF11_checkR mF11_ext mF11_rcb mF11_n344 mF11_n144 3857 Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0)
      mF11_lookup mF11_hGet mF11_ro mF11_permR op rs1 rd st s w).
  Qed.

  Theorem InvM_CSR_F11_w_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) (w: mword 32) :
    wr_needed op (eq_vec imm (zeros' 5)) ->
    InvM st (mpcsrs s) -> rel st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st1 s', run (execute_CSRImm (Ox"F11") imm rd op) st = Some (Illegal_Instruction tt, st)
      /\ run (handle_exception (ctx_illegal w)) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 3857))) s = OEarly s'
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    exact (InvM_ro_w_imm (Ox"F11") mF11_rdv mF11_hRead mF11_checkW mF11_checkR mF11_ext mF11_rcb mF11_n344 mF11_n144 3857 Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0)
      mF11_lookup mF11_hGet mF11_ro mF11_permR op imm rd st s w).
  Qed.

  Theorem InvM_CSR_F11_r_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    (match op with CSRRW => False | _ => generic_eq rs1 zreg = true end) ->
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"F11") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 3857))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_ro_r_reg (Ox"F11") mF11_rdv mF11_hRead mF11_checkW mF11_checkR mF11_ext mF11_rcb mF11_n344 mF11_n144 3857 Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0)
      mF11_lookup mF11_hGet mF11_ro mF11_permR op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_F11_r_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    (match op with CSRRW => False | _ => eq_vec imm (zeros' 5) = true end) ->
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"F11") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 3857))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_ro_r_imm (Ox"F11") mF11_rdv mF11_hRead mF11_checkW mF11_checkR mF11_ext mF11_rcb mF11_n344 mF11_n144 3857 Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0)
      mF11_lookup mF11_hGet mF11_ro mF11_permR op imm rd st s).
  Qed.
End IF11.


(** CSR 0xF12 : marchid *)
Lemma mF12_read : read_CSR (Ox"F12") = (read_reg marchid).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Definition mF12_rdv (st: sstate) : mword 32 := st marchid.
Lemma mF12_hRead (st: sstate) : run (read_CSR (Ox"F12")) st = Some (mF12_rdv st, st).
Proof. rewrite mF12_read. reflexivity. Qed.
Lemma mF12_checkW (acc: CSRAccessType) : (acc = CSRWrite \/ acc = CSRReadWrite) -> check_CSR_result (Ox"F12") Machine acc = returnM (CSR_Illegal tt).
Proof. intros [-> | ->]; vm_compute; reflexivity. Qed.
Lemma mF12_checkR (st: sstate) : run (check_CSR_result (Ox"F12") Machine CSRRead) st = Some (CSR_Check_OK tt, st).
Proof. vm_compute. reflexivity. Qed.
Lemma mF12_ext : ext_check_CSR (Ox"F12") Machine CSRRead = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mF12_rcb (st: sstate) v : run (csr_id_read_callback (Ox"F12") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mF12_n344 : eq_vec (Ox"F12" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mF12_n144 : eq_vec (Ox"F12" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mF12_lookup : Spec.CSR.lookupCSR 3858 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mF12_ro : Z.eqb (bitSlice 3858 10 12) 3 = true. Proof. vm_compute. reflexivity. Qed.
Lemma mF12_permR : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 3858 8 10)))
    (andb (Z.eqb (bitSlice 3858 10 12) 3) false)) (negb (ExecuteCSR.csr_exists 3858)) = false.
Proof. vm_compute. reflexivity. Qed.

Section IF12.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation rel := (@rel Mem Registers).

  Lemma mF12_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_F12_w_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) (w: mword 32) :
    wr_needed op (generic_eq rs1 zreg) ->
    InvM st (mpcsrs s) -> rel st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st1 s', run (execute_CSRReg (Ox"F12") rs1 rd op) st = Some (Illegal_Instruction tt, st)
      /\ run (handle_exception (ctx_illegal w)) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 3858))) s = OEarly s'
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    exact (InvM_ro_w_reg (Ox"F12") mF12_rdv mF12_hRead mF12_checkW mF12_checkR mF12_ext mF12_rcb mF12_n344 mF12_n144 3858 Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0)
      mF12_lookup mF12_hGet mF12_ro mF12_permR op rs1 rd st s w).
  Qed.

  Theorem InvM_CSR_F12_w_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) (w: mword 32) :
    wr_needed op (eq_vec imm (zeros' 5)) ->
    InvM st (mpcsrs s) -> rel st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st1 s', run (execute_CSRImm (Ox"F12") imm rd op) st = Some (Illegal_Instruction tt, st)
      /\ run (handle_exception (ctx_illegal w)) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 3858))) s = OEarly s'
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    exact (InvM_ro_w_imm (Ox"F12") mF12_rdv mF12_hRead mF12_checkW mF12_checkR mF12_ext mF12_rcb mF12_n344 mF12_n144 3858 Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0)
      mF12_lookup mF12_hGet mF12_ro mF12_permR op imm rd st s w).
  Qed.

  Theorem InvM_CSR_F12_r_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    (match op with CSRRW => False | _ => generic_eq rs1 zreg = true end) ->
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"F12") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 3858))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_ro_r_reg (Ox"F12") mF12_rdv mF12_hRead mF12_checkW mF12_checkR mF12_ext mF12_rcb mF12_n344 mF12_n144 3858 Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0)
      mF12_lookup mF12_hGet mF12_ro mF12_permR op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_F12_r_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    (match op with CSRRW => False | _ => eq_vec imm (zeros' 5) = true end) ->
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"F12") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 3858))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_ro_r_imm (Ox"F12") mF12_rdv mF12_hRead mF12_checkW mF12_checkR mF12_ext mF12_rcb mF12_n344 mF12_n144 3858 Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0)
      mF12_lookup mF12_hGet mF12_ro mF12_permR op imm rd st s).
  Qed.
End IF12.


(** CSR 0xF13 : mimpid *)
Lemma mF13_read : read_CSR (Ox"F13") = (read_reg mimpid).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Definition mF13_rdv (st: sstate) : mword 32 := st mimpid.
Lemma mF13_hRead (st: sstate) : run (read_CSR (Ox"F13")) st = Some (mF13_rdv st, st).
Proof. rewrite mF13_read. reflexivity. Qed.
Lemma mF13_checkW (acc: CSRAccessType) : (acc = CSRWrite \/ acc = CSRReadWrite) -> check_CSR_result (Ox"F13") Machine acc = returnM (CSR_Illegal tt).
Proof. intros [-> | ->]; vm_compute; reflexivity. Qed.
Lemma mF13_checkR (st: sstate) : run (check_CSR_result (Ox"F13") Machine CSRRead) st = Some (CSR_Check_OK tt, st).
Proof. vm_compute. reflexivity. Qed.
Lemma mF13_ext : ext_check_CSR (Ox"F13") Machine CSRRead = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mF13_rcb (st: sstate) v : run (csr_id_read_callback (Ox"F13") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mF13_n344 : eq_vec (Ox"F13" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mF13_n144 : eq_vec (Ox"F13" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mF13_lookup : Spec.CSR.lookupCSR 3859 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mF13_ro : Z.eqb (bitSlice 3859 10 12) 3 = true. Proof. vm_compute. reflexivity. Qed.
Lemma mF13_permR : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 3859 8 10)))
    (andb (Z.eqb (bitSlice 3859 10 12) 3) false)) (negb (ExecuteCSR.csr_exists 3859)) = false.
Proof. vm_compute. reflexivity. Qed.

Section IF13.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation rel := (@rel Mem Registers).

  Lemma mF13_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_F13_w_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) (w: mword 32) :
    wr_needed op (generic_eq rs1 zreg) ->
    InvM st (mpcsrs s) -> rel st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st1 s', run (execute_CSRReg (Ox"F13") rs1 rd op) st = Some (Illegal_Instruction tt, st)
      /\ run (handle_exception (ctx_illegal w)) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 3859))) s = OEarly s'
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    exact (InvM_ro_w_reg (Ox"F13") mF13_rdv mF13_hRead mF13_checkW mF13_checkR mF13_ext mF13_rcb mF13_n344 mF13_n144 3859 Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0)
      mF13_lookup mF13_hGet mF13_ro mF13_permR op rs1 rd st s w).
  Qed.

  Theorem InvM_CSR_F13_w_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) (w: mword 32) :
    wr_needed op (eq_vec imm (zeros' 5)) ->
    InvM st (mpcsrs s) -> rel st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st1 s', run (execute_CSRImm (Ox"F13") imm rd op) st = Some (Illegal_Instruction tt, st)
      /\ run (handle_exception (ctx_illegal w)) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 3859))) s = OEarly s'
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    exact (InvM_ro_w_imm (Ox"F13") mF13_rdv mF13_hRead mF13_checkW mF13_checkR mF13_ext mF13_rcb mF13_n344 mF13_n144 3859 Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0)
      mF13_lookup mF13_hGet mF13_ro mF13_permR op imm rd st s w).
  Qed.

  Theorem InvM_CSR_F13_r_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    (match op with CSRRW => False | _ => generic_eq rs1 zreg = true end) ->
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"F13") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 3859))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_ro_r_reg (Ox"F13") mF13_rdv mF13_hRead mF13_checkW mF13_checkR mF13_ext mF13_rcb mF13_n344 mF13_n144 3859 Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0)
      mF13_lookup mF13_hGet mF13_ro mF13_permR op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_F13_r_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    (match op with CSRRW => False | _ => eq_vec imm (zeros' 5) = true end) ->
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"F13") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 3859))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_ro_r_imm (Ox"F13") mF13_rdv mF13_hRead mF13_checkW mF13_checkR mF13_ext mF13_rcb mF13_n344 mF13_n144 3859 Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0)
      mF13_lookup mF13_hGet mF13_ro mF13_permR op imm rd st s).
  Qed.
End IF13.


(** CSR 0xF14 : mhartid *)
Lemma mF14_read : read_CSR (Ox"F14") = (read_reg mhartid).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Definition mF14_rdv (st: sstate) : mword 32 := st mhartid.
Lemma mF14_hRead (st: sstate) : run (read_CSR (Ox"F14")) st = Some (mF14_rdv st, st).
Proof. rewrite mF14_read. reflexivity. Qed.
Lemma mF14_checkW (acc: CSRAccessType) : (acc = CSRWrite \/ acc = CSRReadWrite) -> check_CSR_result (Ox"F14") Machine acc = returnM (CSR_Illegal tt).
Proof. intros [-> | ->]; vm_compute; reflexivity. Qed.
Lemma mF14_checkR (st: sstate) : run (check_CSR_result (Ox"F14") Machine CSRRead) st = Some (CSR_Check_OK tt, st).
Proof. vm_compute. reflexivity. Qed.
Lemma mF14_ext : ext_check_CSR (Ox"F14") Machine CSRRead = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mF14_rcb (st: sstate) v : run (csr_id_read_callback (Ox"F14") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mF14_n344 : eq_vec (Ox"F14" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mF14_n144 : eq_vec (Ox"F14" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mF14_lookup : Spec.CSR.lookupCSR 3860 = Spec.CSR.MHartID.
Proof. vm_compute. reflexivity. Qed.
Lemma mF14_ro : Z.eqb (bitSlice 3860 10 12) 3 = true. Proof. vm_compute. reflexivity. Qed.
Lemma mF14_permR : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 3860 8 10)))
    (andb (Z.eqb (bitSlice 3860 10 12) 3) false)) (negb (ExecuteCSR.csr_exists 3860)) = false.
Proof. vm_compute. reflexivity. Qed.

Section IF14.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation rel := (@rel Mem Registers).

  Lemma mF14_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHartID) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_F14_w_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) (w: mword 32) :
    wr_needed op (generic_eq rs1 zreg) ->
    InvM st (mpcsrs s) -> rel st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st1 s', run (execute_CSRReg (Ox"F14") rs1 rd op) st = Some (Illegal_Instruction tt, st)
      /\ run (handle_exception (ctx_illegal w)) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 3860))) s = OEarly s'
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    exact (InvM_ro_w_reg (Ox"F14") mF14_rdv mF14_hRead mF14_checkW mF14_checkR mF14_ext mF14_rcb mF14_n344 mF14_n144 3860 Spec.CSR.MHartID (fun _ : PrivRegs => 0)
      mF14_lookup mF14_hGet mF14_ro mF14_permR op rs1 rd st s w).
  Qed.

  Theorem InvM_CSR_F14_w_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) (w: mword 32) :
    wr_needed op (eq_vec imm (zeros' 5)) ->
    InvM st (mpcsrs s) -> rel st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st1 s', run (execute_CSRImm (Ox"F14") imm rd op) st = Some (Illegal_Instruction tt, st)
      /\ run (handle_exception (ctx_illegal w)) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 3860))) s = OEarly s'
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    exact (InvM_ro_w_imm (Ox"F14") mF14_rdv mF14_hRead mF14_checkW mF14_checkR mF14_ext mF14_rcb mF14_n344 mF14_n144 3860 Spec.CSR.MHartID (fun _ : PrivRegs => 0)
      mF14_lookup mF14_hGet mF14_ro mF14_permR op imm rd st s w).
  Qed.

  Theorem InvM_CSR_F14_r_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    (match op with CSRRW => False | _ => generic_eq rs1 zreg = true end) ->
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"F14") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 3860))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_ro_r_reg (Ox"F14") mF14_rdv mF14_hRead mF14_checkW mF14_checkR mF14_ext mF14_rcb mF14_n344 mF14_n144 3860 Spec.CSR.MHartID (fun _ : PrivRegs => 0)
      mF14_lookup mF14_hGet mF14_ro mF14_permR op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_F14_r_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    (match op with CSRRW => False | _ => eq_vec imm (zeros' 5) = true end) ->
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"F14") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 3860))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_ro_r_imm (Ox"F14") mF14_rdv mF14_hRead mF14_checkW mF14_checkR mF14_ext mF14_rcb mF14_n344 mF14_n144 3860 Spec.CSR.MHartID (fun _ : PrivRegs => 0)
      mF14_lookup mF14_hGet mF14_ro mF14_permR op imm rd st s).
  Qed.
End IF14.


(** CSR 0xF15 : mconfigptr *)
Lemma mF15_read : read_CSR (Ox"F15") = (read_reg mconfigptr).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Definition mF15_rdv (st: sstate) : mword 32 := st mconfigptr.
Lemma mF15_hRead (st: sstate) : run (read_CSR (Ox"F15")) st = Some (mF15_rdv st, st).
Proof. rewrite mF15_read. reflexivity. Qed.
Lemma mF15_checkW (acc: CSRAccessType) : (acc = CSRWrite \/ acc = CSRReadWrite) -> check_CSR_result (Ox"F15") Machine acc = returnM (CSR_Illegal tt).
Proof. intros [-> | ->]; vm_compute; reflexivity. Qed.
Lemma mF15_checkR (st: sstate) : run (check_CSR_result (Ox"F15") Machine CSRRead) st = Some (CSR_Check_OK tt, st).
Proof. vm_compute. reflexivity. Qed.
Lemma mF15_ext : ext_check_CSR (Ox"F15") Machine CSRRead = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mF15_rcb (st: sstate) v : run (csr_id_read_callback (Ox"F15") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mF15_n344 : eq_vec (Ox"F15" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mF15_n144 : eq_vec (Ox"F15" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mF15_lookup : Spec.CSR.lookupCSR 3861 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mF15_ro : Z.eqb (bitSlice 3861 10 12) 3 = true. Proof. vm_compute. reflexivity. Qed.
Lemma mF15_permR : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 3861 8 10)))
    (andb (Z.eqb (bitSlice 3861 10 12) 3) false)) (negb (ExecuteCSR.csr_exists 3861)) = false.
Proof. vm_compute. reflexivity. Qed.

Section IF15.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation rel := (@rel Mem Registers).

  Lemma mF15_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_F15_w_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) (w: mword 32) :
    wr_needed op (generic_eq rs1 zreg) ->
    InvM st (mpcsrs s) -> rel st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st1 s', run (execute_CSRReg (Ox"F15") rs1 rd op) st = Some (Illegal_Instruction tt, st)
      /\ run (handle_exception (ctx_illegal w)) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 3861))) s = OEarly s'
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    exact (InvM_ro_w_reg (Ox"F15") mF15_rdv mF15_hRead mF15_checkW mF15_checkR mF15_ext mF15_rcb mF15_n344 mF15_n144 3861 Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0)
      mF15_lookup mF15_hGet mF15_ro mF15_permR op rs1 rd st s w).
  Qed.

  Theorem InvM_CSR_F15_w_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) (w: mword 32) :
    wr_needed op (eq_vec imm (zeros' 5)) ->
    InvM st (mpcsrs s) -> rel st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st1 s', run (execute_CSRImm (Ox"F15") imm rd op) st = Some (Illegal_Instruction tt, st)
      /\ run (handle_exception (ctx_illegal w)) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 3861))) s = OEarly s'
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    exact (InvM_ro_w_imm (Ox"F15") mF15_rdv mF15_hRead mF15_checkW mF15_checkR mF15_ext mF15_rcb mF15_n344 mF15_n144 3861 Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0)
      mF15_lookup mF15_hGet mF15_ro mF15_permR op imm rd st s w).
  Qed.

  Theorem InvM_CSR_F15_r_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    (match op with CSRRW => False | _ => generic_eq rs1 zreg = true end) ->
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"F15") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 3861))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_ro_r_reg (Ox"F15") mF15_rdv mF15_hRead mF15_checkW mF15_checkR mF15_ext mF15_rcb mF15_n344 mF15_n144 3861 Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0)
      mF15_lookup mF15_hGet mF15_ro mF15_permR op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_F15_r_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    (match op with CSRRW => False | _ => eq_vec imm (zeros' 5) = true end) ->
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"F15") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 3861))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_ro_r_imm (Ox"F15") mF15_rdv mF15_hRead mF15_checkW mF15_checkR mF15_ext mF15_rcb mF15_n344 mF15_n144 3861 Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0)
      mF15_lookup mF15_hGet mF15_ro mF15_permR op imm rd st s).
  Qed.
End IF15.
