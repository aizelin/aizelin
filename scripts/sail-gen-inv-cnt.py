#!/usr/bin/env python3
"""Engendre SailInvCnt.v : InvM conservé par les Zicsr sur les compteurs mcycle, minstret, mcycleh, minstreth (0xB00, 0xB02, 0xB80, 0xB82).

Sail : ces CSR lisent et écrivent les registres [mcycle], [minstret] (et [minstret_increment] pour minstret), qui ne sont pas protégés par [InvM] ;
la spécification lit 0 et ignore l'écriture ([lookupCSR] rend [MCycle], [MInstRet] ou [InvalidCSR], tous à lecture 0 et écriture sans effet).
Le théorème général [InvM_cnt_reg] / [InvM_cnt_imm] reprend celui de [SailInvNop] avec le CSR de la spécification en paramètre.
Usage : sail-gen-inv-cnt.py   (le dépôt contient exactement la sortie ; lit proofs/sail/SailInvNop.v).
"""
import os, re, sys

root = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
nop = open(os.path.join(root, 'proofs/sail/SailInvNop.v'), encoding='utf-8').read()
a = nop.index('  Section Gen.')
b = nop.index('  End Gen.') + len('  End Gen.')
gen = nop[a:b]
gen = gen.replace('    Variable cnum : Z.\n', '    Variable cnum : Z.\n    Variable sc : Spec.CSR.CSR.\n')
gen = gen.replace('    Hypothesis hX : Spec.CSR.lookupCSR cnum = Spec.CSR.InvalidCSR.\n',
  '    Hypothesis hX : Spec.CSR.lookupCSR cnum = sc.\n'
  '    Hypothesis hGetS : forall s : MPrivMachine, exec_free (CSRGetSet.getCSR sc) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.\n'
  '    Hypothesis hSetS : forall (v: Z) (s : MPrivMachine), exec_free (CSRGetSet.setCSR sc v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).\n')
assert 'Hypothesis hGetS' in gen
gen = re.sub(r'(gen_Csrr[a-z]+) cnum Spec\.CSR\.InvalidCSR', r'\1 cnum sc', gen)
gen = gen.replace('hX nop_hGet nop_hSet hPerm', 'hX hGetS hSetS hPerm')
assert 'InvalidCSR' not in gen and 'nop_hGet' not in gen
gen = gen.replace('InvM_nop_reg', 'InvM_cnt_reg').replace('InvM_nop_imm', 'InvM_cnt_imm').replace('Section Gen.', 'Section Gen2.').replace('End Gen.', 'End Gen2.')

hdr = nop[nop.index('Set Default Timeout'):nop.index('Definition rdvc')]
hdr = hdr.rstrip('\n').replace('Aizelin.Sail.SailInvMisa.', 'Aizelin.Sail.SailInvMisa Aizelin.Sail.SailInvNop.')
doc = '''(** * Conservation de [InvM] par les Zicsr sur mcycle, minstret, mcycleh et minstreth (fichier engendré)

    Sail : [read_CSR] et [write_CSR] de 0xB00, 0xB02, 0xB80 et 0xB82 lisent et écrivent [mcycle] et [minstret] (et [minstret_increment] pour
    minstret), registres que [InvM] ne protège pas ; le CSR rend dans [rd] la valeur de Sail (qui compte les cycles), la spécification lit 0
    et ignore l'écriture : la valeur lue n'est pas comparée (voir le §5 bis du cadrage).  [InvM_cnt_reg] et [InvM_cnt_imm] : pour tout CSR dont
    l'écriture de Sail ne change aucun registre protégé et dont la spécification (CSR [sc]) lit 0 et ignore l'écriture, les deux côtés réussissent
    et [InvM] est conservé ; instances [InvM_CSR_<hex>_{reg,imm}].
    Fichier engendré par [scripts/sail-gen-inv-cnt.py].

    Axiomes : ceux de [SailInvNop]. *)

'''
body = '''
Lemma prot_ne (r': register) : (forall r, prot r -> r <> r') -> forall (st: sstate) (x: Arch.reg_type r') (r: register), prot r -> supd st r' x r = st r.
Proof. intros H st x r Hp. rewrite supd_other; [reflexivity | intros E; exact (H r Hp (eq_sym E))]. Qed.

Lemma run_wr1 (r: register) (x: Arch.reg_type r) (st: sstate) : run (write_reg r x) st = Some (tt, supd st r x).
Proof. reflexivity. Qed.

Ltac prot_ne_tac := let rr := fresh "rr" in let Hq := fresh "Hq" in intros rr Hq; unfold prot in Hq;
  destruct Hq as [H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]; subst rr; discriminate.

Section Cnt.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

''' + gen + '''
End Cnt.
'''

# instances : (hex, cnum, spec CSR, registre, (hi, lo), minstret ?)
insts = [
  ("B00", 2816, "Spec.CSR.MCycle", "mcycle", (31, 0), False),
  ("B02", 2818, "Spec.CSR.MInstRet", "minstret", (31, 0), True),
  ("B80", 2944, "Spec.CSR.InvalidCSR", "mcycle", (63, 32), False),
  ("B82", 2946, "Spec.CSR.InvalidCSR", "minstret", (63, 32), True),
]

inst = r'''
(** CSR 0x%(h)s : %(desc)s *)
Lemma m%(h)s_read : read_CSR (Ox"%(h)s") = (read_reg %(reg)s >>= fun w => returnM (subrange_vec_dec w %(hi)d %(lo)d)).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m%(h)s_write (v: mword 32) : write_CSR (Ox"%(h)s") v =
  (read_reg %(reg)s >>= fun w => write_reg %(reg)s (update_subrange_vec_dec w %(hi)d %(lo)d v) >> %(inc)sreturnM (Ok v)).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m%(h)s_hRead (st: sstate) : run (read_CSR (Ox"%(h)s")) st = Some ((fun st : sstate => subrange_vec_dec (st %(reg)s) %(hi)d %(lo)d) st, st).
Proof. rewrite m%(h)s_read, run_read_reg_bind. cbv beta iota. apply run_ret. Qed.
Definition m%(h)s_wst (st: sstate) (v: mword 32) : sstate := %(wst)s.
Lemma m%(h)s_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"%(h)s") v) st = Some (Ok ((fun (_: sstate) (v: mword 32) => v) st v), m%(h)s_wst st v).
Proof.
  rewrite m%(h)s_write, run_read_reg_bind. cbv beta iota.
  %(proof)s
Qed.
Lemma m%(h)s_fr (st: sstate) (v: mword 32) (r: register) : prot r -> m%(h)s_wst st v r = st r.
Proof.
  intros Hp. unfold m%(h)s_wst. %(fr)s
Qed.
Lemma m%(h)s_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"%(h)s") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m%(h)s_ext (acc: CSRAccessType) : ext_check_CSR (Ox"%(h)s") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m%(h)s_lookup : Spec.CSR.lookupCSR %(c)d = %(sc)s.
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

  Lemma m%(h)s_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR %(sc)s) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m%(h)s_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR %(sc)s v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_%(h)s_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"%(h)s") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) %(c)d))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"%(h)s") %(c)d %(sc)s (fun st : sstate => subrange_vec_dec (st %(reg)s) %(hi)d %(lo)d) (fun (_: sstate) (v: mword 32) => v) m%(h)s_wst
      m%(h)s_hRead m%(h)s_hWrite m%(h)s_check m%(h)s_ext m%(h)s_wcb m%(h)s_rcb m%(h)s_n344 m%(h)s_n144 m%(h)s_lookup m%(h)s_hGet m%(h)s_hSet m%(h)s_perm
      (fun st v r Hr => m%(h)s_fr st v r Hr) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_%(h)s_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"%(h)s") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) %(c)d))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"%(h)s") %(c)d %(sc)s (fun st : sstate => subrange_vec_dec (st %(reg)s) %(hi)d %(lo)d) (fun (_: sstate) (v: mword 32) => v) m%(h)s_wst
      m%(h)s_hRead m%(h)s_hWrite m%(h)s_check m%(h)s_ext m%(h)s_wcb m%(h)s_rcb m%(h)s_n344 m%(h)s_n144 m%(h)s_lookup m%(h)s_hGet m%(h)s_hSet m%(h)s_perm
      (fun st v r Hr => m%(h)s_fr st v r Hr) op imm rd st s).
  Qed.
End I%(h)s.
'''

out = [doc + hdr, body]
for h, c, sc, reg, (hi, lo), ins in insts:
    if ins:
        wst = "supd (supd st %s (update_subrange_vec_dec (st %s) %d %d v)) minstret_increment false" % (reg, reg, hi, lo)
        incl = "write_reg minstret_increment false >> "
        proof = "rewrite run_bind0. rewrite run_write_reg_bind0. cbv beta iota. rewrite run_wr1. rewrite run_ret. reflexivity."
        fr = "rewrite (prot_ne minstret_increment ltac:(prot_ne_tac) _ _ r Hp). exact (prot_ne %s ltac:(prot_ne_tac) _ _ r Hp)." % reg
    else:
        wst = "supd st %s (update_subrange_vec_dec (st %s) %d %d v)" % (reg, reg, hi, lo)
        incl = ""
        proof = "rewrite run_write_reg_bind0. rewrite run_ret. reflexivity."
        fr = "exact (prot_ne %s ltac:(prot_ne_tac) _ _ r Hp)." % reg
    desc = "%s bits %d..%d" % (reg, hi, lo)
    out.append(inst % dict(h=h, c=c, sc=sc, reg=reg, hi=hi, lo=lo, wst=wst, inc=incl, proof=proof, fr=fr, desc=desc))
sys.stdout.write("\n".join(out))
