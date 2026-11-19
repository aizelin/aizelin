#!/usr/bin/env python3
"""Engendre SailInvRo.v : Zicsr sur les CSR en lecture seule mvendorid, marchid, mimpid, mhartid, mconfigptr (0xF11 à 0xF15).

Écriture (csrrw ; csrrs/csrrc avec rs1 <> x0 ; imm <> 0) : le contrôle d'accès de Sail refuse (CSRWrite, CSRReadWrite sur un CSR dont les bits 11:10 valent 3) et
la spécification lève l'exception 2 (checkPermissions) : trap illégal des deux côtés, [InvM] conservé par [SailInvIllegal.InvM_illegal_trap].
Lecture (csrrs/csrrc avec rs1 = x0 ; imm = 0) : les deux côtés réussissent sans rien écrire (hors rd), [InvM] conservé.
Usage : sail-gen-inv-ro.py   (le dépôt contient exactement la sortie ; lit proofs/sail/SailCsrUndefTrap.v pour l'en-tête).
"""
import os, sys

root = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
und = open(os.path.join(root, 'proofs/sail/SailCsrUndefTrap.v'), encoding='utf-8').read()
hdr = und[und.index('Set Default Timeout'):und.index('Lemma check_res_undef')]
hdr = hdr.rstrip('\n').replace('Aizelin.Sail.SailCsrUndef.', 'Aizelin.Sail.SailCsrUndef Aizelin.Sail.SailCsrUndefTrap Aizelin.Sail.SailInvCnt Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailCsrBr Aizelin.Sail.SailCsrSpecGen.' + chr(10) + 'Require Import riscv.Spec.CSRSpec.')

doc = '''(** * Zicsr sur les CSR en lecture seule (0xF11 à 0xF15) : trap illégal à l'écriture, lecture sans effet (fichier engendré)

    mvendorid, marchid, mimpid, mhartid, mconfigptr.  Écriture ([wr_needed]) : Sail refuse l'accès ([check_CSR_access] : CSRWrite ou CSRReadWrite sur un CSR
    de bits 11:10 = 3) et la spécification lève l'exception 2 ; [InvM_CSR_<hex>_w_{reg,imm}] : entrée en trap des deux côtés, [rel] et [InvM] conservés
    (par [SailInvIllegal.InvM_illegal_trap]).  Lecture (csrrs/csrrc avec rs1 = x0 ou imm = 0) : [InvM_CSR_<hex>_r_{reg,imm}], les deux côtés réussissent,
    seul rd change, [InvM] conservé.  La valeur lue par Sail (registre du modèle) n'est pas comparée à celle de la spécification (0).
    Fichier engendré par [scripts/sail-gen-inv-ro.py].

    Axiomes : ceux de [SailInvCnt] et [SailCsrUndefTrap]. *)

'''

body = r'''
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
'''

# (hex, numéro, CSR de la spécification, registre du modèle, lecture avec zero_extend')
csrs = [("F11", 3857, "Spec.CSR.InvalidCSR", "mvendorid", True),
        ("F12", 3858, "Spec.CSR.InvalidCSR", "marchid", False),
        ("F13", 3859, "Spec.CSR.InvalidCSR", "mimpid", False),
        ("F14", 3860, "Spec.CSR.MHartID", "mhartid", False),
        ("F15", 3861, "Spec.CSR.InvalidCSR", "mconfigptr", False)]

inst = r'''
(** CSR 0x%(h)s : %(reg)s *)
Lemma m%(h)s_read : read_CSR (Ox"%(h)s") = %(readbody)s.
Proof. unfold read_CSR. sel. reflexivity. Qed.
Definition m%(h)s_rdv (st: sstate) : mword 32 := %(rdv)s.
Lemma m%(h)s_hRead (st: sstate) : run (read_CSR (Ox"%(h)s")) st = Some (m%(h)s_rdv st, st).
Proof. rewrite m%(h)s_read. reflexivity. Qed.
Lemma m%(h)s_checkW (acc: CSRAccessType) : (acc = CSRWrite \/ acc = CSRReadWrite) -> check_CSR_result (Ox"%(h)s") Machine acc = returnM (CSR_Illegal tt).
Proof. intros [-> | ->]; vm_compute; reflexivity. Qed.
Lemma m%(h)s_checkR (st: sstate) : run (check_CSR_result (Ox"%(h)s") Machine CSRRead) st = Some (CSR_Check_OK tt, st).
Proof. vm_compute. reflexivity. Qed.
Lemma m%(h)s_ext : ext_check_CSR (Ox"%(h)s") Machine CSRRead = true.
Proof. vm_compute. reflexivity. Qed.
Lemma m%(h)s_rcb (st: sstate) v : run (csr_id_read_callback (Ox"%(h)s") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m%(h)s_n344 : eq_vec (Ox"%(h)s" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m%(h)s_n144 : eq_vec (Ox"%(h)s" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m%(h)s_lookup : Spec.CSR.lookupCSR %(c)d = %(sc)s.
Proof. vm_compute. reflexivity. Qed.
Lemma m%(h)s_ro : Z.eqb (bitSlice %(c)d 10 12) 3 = true. Proof. vm_compute. reflexivity. Qed.
Lemma m%(h)s_permR : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice %(c)d 8 10)))
    (andb (Z.eqb (bitSlice %(c)d 10 12) 3) false)) (negb (ExecuteCSR.csr_exists %(c)d)) = false.
Proof. vm_compute. reflexivity. Qed.

Section I%(h)s.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation rel := (@rel Mem Registers).

  Lemma m%(h)s_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR %(sc)s) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_%(h)s_w_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) (w: mword 32) :
    wr_needed op (generic_eq rs1 zreg) ->
    InvM st (mpcsrs s) -> rel st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st1 s', run (execute_CSRReg (Ox"%(h)s") rs1 rd op) st = Some (Illegal_Instruction tt, st)
      /\ run (handle_exception (ctx_illegal w)) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) %(c)d))) s = OEarly s'
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    exact (InvM_ro_w_reg (Ox"%(h)s") m%(h)s_rdv m%(h)s_hRead m%(h)s_checkW m%(h)s_checkR m%(h)s_ext m%(h)s_rcb m%(h)s_n344 m%(h)s_n144 %(c)d %(sc)s (fun _ : PrivRegs => 0)
      m%(h)s_lookup m%(h)s_hGet m%(h)s_ro m%(h)s_permR op rs1 rd st s w).
  Qed.

  Theorem InvM_CSR_%(h)s_w_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) (w: mword 32) :
    wr_needed op (eq_vec imm (zeros' 5)) ->
    InvM st (mpcsrs s) -> rel st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st1 s', run (execute_CSRImm (Ox"%(h)s") imm rd op) st = Some (Illegal_Instruction tt, st)
      /\ run (handle_exception (ctx_illegal w)) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) %(c)d))) s = OEarly s'
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    exact (InvM_ro_w_imm (Ox"%(h)s") m%(h)s_rdv m%(h)s_hRead m%(h)s_checkW m%(h)s_checkR m%(h)s_ext m%(h)s_rcb m%(h)s_n344 m%(h)s_n144 %(c)d %(sc)s (fun _ : PrivRegs => 0)
      m%(h)s_lookup m%(h)s_hGet m%(h)s_ro m%(h)s_permR op imm rd st s w).
  Qed.

  Theorem InvM_CSR_%(h)s_r_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    (match op with CSRRW => False | _ => generic_eq rs1 zreg = true end) ->
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"%(h)s") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) %(c)d))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_ro_r_reg (Ox"%(h)s") m%(h)s_rdv m%(h)s_hRead m%(h)s_checkW m%(h)s_checkR m%(h)s_ext m%(h)s_rcb m%(h)s_n344 m%(h)s_n144 %(c)d %(sc)s (fun _ : PrivRegs => 0)
      m%(h)s_lookup m%(h)s_hGet m%(h)s_ro m%(h)s_permR op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_%(h)s_r_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    (match op with CSRRW => False | _ => eq_vec imm (zeros' 5) = true end) ->
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"%(h)s") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) %(c)d))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_ro_r_imm (Ox"%(h)s") m%(h)s_rdv m%(h)s_hRead m%(h)s_checkW m%(h)s_checkR m%(h)s_ext m%(h)s_rcb m%(h)s_n344 m%(h)s_n144 %(c)d %(sc)s (fun _ : PrivRegs => 0)
      m%(h)s_lookup m%(h)s_hGet m%(h)s_ro m%(h)s_permR op imm rd st s).
  Qed.
End I%(h)s.
'''

out = [doc + hdr, body]
names = []
for h, c, sc, reg, ze in csrs:
    if ze:
        readbody = "(read_reg %s >>= fun w => returnM (zero_extend' 32 w))" % reg
        rdv = "zero_extend' 32 (st %s)" % reg
    else:
        readbody = "(read_reg %s)" % reg
        rdv = "st %s" % reg
    names += ['InvM_CSR_%s_%s' % (h, k) for k in ('w_reg', 'w_imm', 'r_reg', 'r_imm')]
    out.append(inst % dict(h=h, c=c, sc=sc, reg=reg, readbody=readbody, rdv=rdv))
if len(sys.argv) > 1 and sys.argv[1] == "--names":
    print(" ".join(names))
else:
    sys.stdout.write("\n".join(out))
