#!/usr/bin/env python3
"""Engendre SailInvHpm.v : InvM conservé par les Zicsr sur mhpmcounter3..31 (0xB03..0xB1F), mhpmcounterh3..31 (0xB83..0xB9F) et mhpmevent3..31
(0x323..0x33F), 87 numéros.

Sail : [sys_writable_hpm_counters] = 0, donc [write_mhpmcounter] et [write_mhpmevent] ne changent rien ; la lecture rend le champ du vecteur de
registres [mhpmcounter] ou [mhpmevent] (non protégés par [InvM]) ; l'écriture rend [Ok] de la valeur relue.  La spécification lit 0 et ignore
l'écriture ([MHPMCounter<n>] : [CZero] ; mhpmcounterh et mhpmevent : [lookupCSR] rend [InvalidCSR]).  Le théorème général est [InvM_cnt_reg] /
[InvM_cnt_imm] de [SailInvCnt].
Usage : sail-gen-inv-hpm.py [--names]   (--names : liste des théorèmes ; le dépôt contient exactement la sortie ; lit proofs/sail/SailInvCnt.v pour l'en-tête).
"""
import os, sys

root = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
cnt = open(os.path.join(root, 'proofs/sail/SailInvCnt.v'), encoding='utf-8').read()
hdr = cnt[cnt.index('Set Default Timeout'):cnt.index('Lemma prot_ne')]
hdr = hdr.rstrip('\n').replace('Aizelin.Sail.SailInvNop.', 'Aizelin.Sail.SailInvNop Aizelin.Sail.SailInvCnt.')
doc = '''(** * Conservation de [InvM] par les Zicsr sur mhpmcounter, mhpmcounterh et mhpmevent (fichier engendré)

    Numéros 0xB03..0xB1F (mhpmcounter3..31), 0xB83..0xB9F (mhpmcounterh3..31) et 0x323..0x33F (mhpmevent3..31) : 87 CSR.
    Sail : [sys_writable_hpm_counters] est nul, donc [write_mhpmcounter] et [write_mhpmevent] ne changent aucun registre ; la lecture rend le champ du
    vecteur de registres [mhpmcounter] ou [mhpmevent] (que [InvM] ne protège pas) et l'écriture rend [Ok] de la valeur relue.  La spécification lit 0 et
    ignore l'écriture.  Instances [InvM_CSR_<hex>_{reg,imm}] du théorème général [SailInvCnt.InvM_cnt_reg] / [InvM_cnt_imm].
    Fichier engendré par [scripts/sail-gen-inv-hpm.py].

    Axiomes : ceux de [SailInvCnt]. *)

'''

inst = r'''
(** CSR 0x%(h)s : %(desc)s *)
Lemma m%(h)s_read : read_CSR (Ox"%(h)s") = (hpmidx_from_bits (('b"%(idx)s") : mword 5) >>= fun w => %(rd)s w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m%(h)s_hRead (st: sstate) : run (read_CSR (Ox"%(h)s")) st = Some (m%(h)s_rdv st, st).
Proof. rewrite m%(h)s_read. reflexivity. Qed.
Lemma m%(h)s_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"%(h)s") v) st = Some (Ok (m%(h)s_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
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
    exact (InvM_cnt_reg (Ox"%(h)s") %(c)d %(sc)s m%(h)s_rdv (fun (st: sstate) (_: mword 32) => m%(h)s_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m%(h)s_hRead m%(h)s_hWrite m%(h)s_check m%(h)s_ext m%(h)s_wcb m%(h)s_rcb m%(h)s_n344 m%(h)s_n144 m%(h)s_lookup m%(h)s_hGet m%(h)s_hSet m%(h)s_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_%(h)s_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"%(h)s") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) %(c)d))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"%(h)s") %(c)d %(sc)s m%(h)s_rdv (fun (st: sstate) (_: mword 32) => m%(h)s_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m%(h)s_hRead m%(h)s_hWrite m%(h)s_check m%(h)s_ext m%(h)s_wcb m%(h)s_rcb m%(h)s_n344 m%(h)s_n144 m%(h)s_lookup m%(h)s_hGet m%(h)s_hSet m%(h)s_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I%(h)s.
'''

out = [doc + hdr]
names = []
for n in range(3, 32):
    idx = format(n, '05b')
    # (base, registre, lecture, (hi, lo), CSR de la spécification, description)
    fams = [
        (0xB00, 'mhpmcounter', 'read_mhpmcounter', (31, 0), 'Spec.CSR.MHPMCounter%d' % n, 'mhpmcounter%d bits 31..0' % n),
        (0xB80, 'mhpmcounter', 'read_mhpmcounterh', (63, 32), 'Spec.CSR.InvalidCSR', 'mhpmcounter%d bits 63..32 (mhpmcounterh%d)' % (n, n)),
        (0x320, 'mhpmevent', 'read_mhpmevent', (31, 0), 'Spec.CSR.InvalidCSR', 'mhpmevent%d bits 31..0' % n),
    ]
    for base, reg, rd, (hi, lo), sc, desc in fams:
        c = base + n
        h = '%03X' % c
        names += ['InvM_CSR_%s_reg' % h, 'InvM_CSR_%s_imm' % h]
        out.append('\nDefinition m%s_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st %s) %d) %d %d.' % (h, reg, n, hi, lo))
        out.append(inst % dict(h=h, c=c, sc=sc, idx=idx, rd=rd, desc=desc))
if len(sys.argv) > 1 and sys.argv[1] == "--names":
    print(" ".join(names))
else:
    sys.stdout.write("\n".join(out))
