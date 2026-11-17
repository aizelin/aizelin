#!/usr/bin/env python3
"""Engendre SailInvNop.v : InvM conservé par les Zicsr sur pmpcfg1..3 (0x3A1..0x3A3) et pmpaddr4..15 (0x3B4..0x3BF).

Le modèle Sail ne gère que quatre entrées PMP ([sys_pmp_usable_count]) : écrire ces CSR ne change aucun registre ([pmpWriteCfgReg] et
[pmpWriteAddrReg] rendent [tt] sans écrire).  La spécification n'a pas de champ pour eux : [lookupCSR] rend [InvalidCSR], lecture 0, écriture ignorée.
Usage : sail-gen-inv-nop.py   (le dépôt contient exactement la sortie).
"""
import sys

csrs = []  # (hex, cnum, kind, n)
for i in (1, 2, 3):
    csrs.append(("3A%d" % i, 0x3A0 + i - 0x3A0 + 0x3A0 - 0x3A0 + (0x3A0) - 0x3A0 if False else 928 + i, "cfg", i))
for i in range(4, 16):
    csrs.append(("3B%X" % i, 944 + i, "addr", i))

hdr = r'''(** * Conservation de [InvM] par les Zicsr sur pmpcfg1..3 et pmpaddr4..15 (fichier engendré)

    Le modèle Sail ne gère que quatre entrées PMP ([sys_pmp_usable_count] = 4) : [pmpWriteCfgReg n] pour [n] de 1 à 3 et [pmpWriteAddrReg n] pour
    [n] de 4 à 15 ne changent rien ; la spécification n'a pas de champ pour ces CSR ([lookupCSR] rend [InvalidCSR], lecture 0, écriture ignorée).
    [InvM_nop_reg] et [InvM_nop_imm] : pour tout CSR dont l'écriture de Sail ne change aucun registre protégé et dont la spécification ignore
    l'écriture, les deux côtés réussissent et [InvM] est conservé ; les instances [InvM_CSR_<hex>_{reg,imm}] couvrent les quinze CSR.
    Fichier engendré par [scripts/sail-gen-inv-nop.py].

    Axiomes : ceux de [SailCsrInst]. *)

Set Default Timeout 900.
From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute.
Require Import riscv.Spec.ExecuteCSR riscv.Spec.CSR riscv.Spec.CSRField riscv.Spec.CSRGetSet.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailBytes Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrSpec
  Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailCsrGen Aizelin.Sail.SailCsrSpecGen Aizelin.Sail.SailCsrBr Aizelin.Sail.SailEquivCsrGen
  Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailCsrInst Aizelin.Sail.SailDecode Aizelin.Sail.SailMret Aizelin.Sail.SailFrame Aizelin.Sail.SailInv
  Aizelin.Sail.SailMretBits Aizelin.Sail.SailCsrMstatus Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailInvTbl Aizelin.Sail.SailInvMisa.
Import Defs.
Local Open Scope Z_scope.

Definition rdvc (c: mword 12) (st: sstate) : mword 32 :=
  match run (read_CSR c) st with Some (x, _) => x | None => zeros' 32 end.

Lemma pmpReadCfg_pure (n: Z) (st: sstate) : exists x, run (pmpReadCfgReg n) st = Some (x, st).
Proof. unfold pmpReadCfgReg. rewrite !run_read_reg_bind. eexists. apply run_ret. Qed.

Lemma pmpReadAddr_pure (n: Z) (st: sstate) : exists x, run (pmpReadAddrReg n) st = Some (x, st).
Proof. unfold pmpReadAddrReg. rewrite !run_read_reg_bind. cbv zeta. eexists. apply run_ret. Qed.

Section Nop.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma nop_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma nop_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma nop_cs_same (op: csrop) (xm: W) (isz: bool) (rd: Z) (s: MPrivMachine) :
    mpcsrs (spec_res (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) op xm isz rd s) = mpcsrs s.
  Proof.
    destruct (spec_res_form (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) op xm isz rd s) as [E|[u E]]; exact E.
  Qed.

  Section Gen.
    Variable c : mword 12.
    Variable cnum : Z.
    Variable rdv : sstate -> mword 32.
    Variable wres : sstate -> mword 32 -> mword 32.
    Variable wst : sstate -> mword 32 -> sstate.
    Hypothesis hRead : forall st, run (read_CSR c) st = Some (rdv st, st).
    Hypothesis hWrite : forall st v, run (write_CSR c v) st = Some (Ok (wres st v), wst st v).
    Hypothesis hCheck : forall acc st, run (check_CSR_result c Machine acc) st = Some (CSR_Check_OK tt, st).
    Hypothesis hExt : forall acc, ext_check_CSR c Machine acc = true.
    Hypothesis hCbW : forall st v, run (csr_id_write_callback c v) st = Some (tt, st).
    Hypothesis hCbR : forall st v, run (csr_id_read_callback c v) st = Some (tt, st).
    Hypothesis hn344 : eq_vec c (Ox"344") = false.
    Hypothesis hn144 : eq_vec c (Ox"144") = false.
    Hypothesis hX : Spec.CSR.lookupCSR cnum = Spec.CSR.InvalidCSR.
    Hypothesis hPerm : forall b, orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice cnum 8 10)))
      (andb (Z.eqb (bitSlice cnum 10 12) 3) b)) (negb (ExecuteCSR.csr_exists cnum)) = false.
    Hypothesis hFr : forall st v r, prot r -> wst st v r = st r.

    Theorem InvM_nop_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
      InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
      exists st' s', run (execute_CSRReg c rs1 rd op) st = Some (RETIRE_SUCCESS, st')
        /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) cnum))) s = ONormal tt s'
        /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
    Proof.
      intros HI Hp Hm.
      pose proof (run_CSRReg_gen c rdv wres wst (fun (_: sstate) (_: mword 32) => True)
        hRead (fun st v _ => hWrite st v) hCheck hExt hCbW hCbR hn344 hn144 rs1 rd op st Hp (fun _ => I)) as R.
      set (st' := csr_res rdv wst op (sget st (ridx rs1)) rd (generic_eq rs1 zreg) st) in *.
      assert (Hps: prot_same st st') by exact (csr_res_ps rdv wst op _ rd _ st (fun v' r Hr => hFr st v' r Hr)).
      refine (ex_intro _ st' (ex_intro _ (spec_res (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) op (MinimalMMIO.getReg (sregs s) (ridx rs1)) (Z.eqb (ridx rs1) 0) (ridx rd) s) (conj R (conj _ (conj _ _))))).
      - destruct op; cbv [csr_ci_reg].
        + rewrite (gen_Csrrw cnum Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) hX nop_hGet nop_hSet hPerm (ridx rd) (ridx rs1) s Hm). reflexivity.
        + rewrite (gen_Csrrs cnum Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) hX nop_hGet nop_hSet hPerm (ridx rd) (ridx rs1) s Hm). reflexivity.
        + rewrite (gen_Csrrc cnum Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) hX nop_hGet nop_hSet hPerm (ridx rd) (ridx rs1) s Hm). reflexivity.
      - rewrite nop_cs_same. exact (invM_noncsr st st' _ Hps HI).
      - rewrite (Hps _ prot_priv). exact Hp.
    Qed.

    Theorem InvM_nop_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
      InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
      exists st' s', run (execute_CSRImm c imm rd op) st = Some (RETIRE_SUCCESS, st')
        /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) cnum))) s = ONormal tt s'
        /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
    Proof.
      intros HI Hp Hm.
      pose proof (run_CSRImm_gen c rdv wres wst (fun (_: sstate) (_: mword 32) => True)
        hRead (fun st v _ => hWrite st v) hCheck hExt hCbW hCbR hn344 hn144 imm rd op st Hp (fun _ => I)) as R.
      set (st' := csr_res rdv wst op (zero_extend' 32 imm) rd (eq_vec imm (zeros' 5)) st) in *.
      assert (Hps: prot_same st st') by exact (csr_res_ps rdv wst op _ rd _ st (fun v' r Hr => hFr st v' r Hr)).
      refine (ex_intro _ st' (ex_intro _ (spec_res (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) op (Zmod.of_Z (2 ^ 32) (uint imm) : W) (Z.eqb (uint imm) 0) (ridx rd) s) (conj R (conj _ (conj _ _))))).
      - destruct op; cbv [csr_ci_imm].
        + rewrite (gen_Csrrwi cnum Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) hX nop_hGet nop_hSet hPerm (ridx rd) (uint imm) s Hm). reflexivity.
        + rewrite (gen_Csrrsi cnum Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) hX nop_hGet nop_hSet hPerm (ridx rd) (uint imm) s Hm). reflexivity.
        + rewrite (gen_Csrrci cnum Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) hX nop_hGet nop_hSet hPerm (ridx rd) (uint imm) s Hm). reflexivity.
      - rewrite nop_cs_same. exact (invM_noncsr st st' _ Hps HI).
      - rewrite (Hps _ prot_priv). exact Hp.
    Qed.
  End Gen.
End Nop.
'''

inst = r'''
(** CSR 0x%(h)s : %(desc)s *)
Lemma m%(h)s_write (v: mword 32) : write_CSR (Ox"%(h)s") v = (%(w)s %(n)d v >> (%(r)s %(n)d >>= fun w => returnM (Ok w))).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m%(h)s_read : read_CSR (Ox"%(h)s") = %(r)s %(n)d.
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m%(h)s_nop (v: mword 32) (st: sstate) : run (%(w)s %(n)d v) st = Some (tt, st).
Proof. vm_compute. reflexivity. Qed.
Lemma m%(h)s_hRead (st: sstate) : run (read_CSR (Ox"%(h)s")) st = Some (rdvc (Ox"%(h)s") st, st).
Proof.
  destruct (%(rp)s %(n)d st) as [x Hx]. unfold rdvc. rewrite m%(h)s_read, Hx. reflexivity.
Qed.
Lemma m%(h)s_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"%(h)s") v) st = Some (Ok (rdvc (Ox"%(h)s") st), st).
Proof.
  rewrite m%(h)s_write, run_bind0, m%(h)s_nop.
  destruct (%(rp)s %(n)d st) as [x Hx]. refine (eq_trans (run_bind _ _ st) _). rewrite Hx. cbv beta iota. rewrite run_ret.
  unfold rdvc. rewrite m%(h)s_read, Hx. reflexivity.
Qed.
Lemma m%(h)s_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"%(h)s") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m%(h)s_ext (acc: CSRAccessType) : ext_check_CSR (Ox"%(h)s") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m%(h)s_lookup : Spec.CSR.lookupCSR %(c)d = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m%(h)s_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice %(c)d 8 10)))
    (andb (Z.eqb (bitSlice %(c)d 10 12) 3) b)) (negb (ExecuteCSR.csr_exists %(c)d)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m%(h)s_n344 : eq_vec (Ox"%(h)s" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m%(h)s_n144 : eq_vec (Ox"%(h)s" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m%(h)s_wcb (st: sstate) v : run (csr_id_write_callback (Ox"%(h)s") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m%(h)s_rcb (st: sstate) v : run (csr_id_read_callback (Ox"%(h)s") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I%(h)s.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Theorem InvM_CSR_%(h)s_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"%(h)s") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) %(c)d))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_reg (Ox"%(h)s") %(c)d (rdvc (Ox"%(h)s")) (fun st _ => rdvc (Ox"%(h)s") st) (fun st _ => st)
      m%(h)s_hRead (fun st v => m%(h)s_hWrite st v) m%(h)s_check m%(h)s_ext m%(h)s_wcb m%(h)s_rcb m%(h)s_n344 m%(h)s_n144 m%(h)s_lookup m%(h)s_perm
      (fun st v r _ => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_%(h)s_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"%(h)s") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) %(c)d))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_imm (Ox"%(h)s") %(c)d (rdvc (Ox"%(h)s")) (fun st _ => rdvc (Ox"%(h)s") st) (fun st _ => st)
      m%(h)s_hRead (fun st v => m%(h)s_hWrite st v) m%(h)s_check m%(h)s_ext m%(h)s_wcb m%(h)s_rcb m%(h)s_n344 m%(h)s_n144 m%(h)s_lookup m%(h)s_perm
      (fun st v r _ => eq_refl) op imm rd st s).
  Qed.
End I%(h)s.
'''

out = [hdr]
for h, c, kind, n in csrs:
    if kind == "cfg":
        d = dict(h=h, c=c, n=n, w="pmpWriteCfgReg", r="pmpReadCfgReg", rp="pmpReadCfg_pure", desc="pmpcfg%d (entrées %d à %d : ignorées par Sail)" % (n, 4 * n, 4 * n + 3))
    else:
        d = dict(h=h, c=c, n=n, w="pmpWriteAddrReg", r="pmpReadAddrReg", rp="pmpReadAddr_pure", desc="pmpaddr%d (entrée ignorée par Sail)" % n)
    out.append(inst % d)
sys.stdout.write("\n".join(out))
