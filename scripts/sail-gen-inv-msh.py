#!/usr/bin/env python3
"""Engendre SailInvMsh.v : Zicsr sur mstatush (0x310), [InvM] conservé.

Sail : écrire mstatush range [legalize_mstatus o {v, bas(o)}] dans mstatus.  Quand [InvM] tient (mstatus propre : seuls MIE, MPIE, MPP, MPRV et TW peuvent être non nuls ;
MPP vaut 0 ou 3, donc ses deux bits sont égaux ; misa = misa_coeur), le résultat est exactement [o] : les bits 3, 7, 11, 12, 17 et 21 sont ceux de [{v, bas(o)}] et donc de [o]
([leg_b*], [mpp_leg_ok]), les autres sont nuls des deux côtés ([leg_clean]).  L'écriture ne change donc aucun registre ; la spécification lit 0 et ignore l'écriture ([InvalidCSR]).
Le cadre est celui de [SailInvCntK], avec [hWrite] et [hFr] sous la précondition [K] (ici [K310]).
Usage : sail-gen-inv-msh.py [--names]   (le dépôt contient exactement la sortie ; lit proofs/sail/SailInvCntK.v).
"""
import os, sys

root = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
cntk = open(os.path.join(root, 'proofs/sail/SailInvCntK.v'), encoding='utf-8').read()
hdr = cntk[cntk.index('Set Default Timeout'):cntk.index('Section GenK.')]
hdr = hdr.rstrip('\n').replace('Aizelin.Sail.SailMret.', 'Aizelin.Sail.SailMret Aizelin.Sail.SailInvCntK Aizelin.Sail.SailCsrMstatusInst Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailMretEq.')
assert 'SailMretEq.' in hdr

doc = '''(** * Zicsr sur mstatush (0x310) : l'écriture de Sail ne change rien sous [InvM] (fichier engendré)

    Sail range [legalize_mstatus o {v, bas(o)}] dans [mstatus].  Sous [K310] (mstatus propre, MPP = 0 ou 3, [misa = misa_coeur], que [InvM] donne : [K310_of_InvM]) le
    résultat est [o] ([legal_X_eq]) : l'écriture ne change aucun registre, y compris [mstatus] ([wst310_same]).  La spécification (CSR [InvalidCSR]) lit 0 et ignore l'écriture.
    [InvM_cntK2_reg] et [InvM_cntK2_imm] : le théorème de [SailInvCntK] avec [hWrite] et [hFr] sous la précondition ; instances [InvM_CSR_310_{reg,imm}].
    Fichier engendré par [scripts/sail-gen-inv-msh.py].

    Axiomes : ceux de [SailInvCntK]. *)

'''

# Gen2K de SailInvCntK, avec hWrite et hFr sous K
a = cntk.index('  Section Gen2K.')
b = cntk.index('  End Gen2K.') + len('  End Gen2K.')
g2 = cntk[a:b]
g2 = g2.replace('Section Gen2K.', 'Section Gen2K2.').replace('End Gen2K.', 'End Gen2K2.')
old = '    Hypothesis hWrite : forall st v, run (write_CSR c v) st = Some (Ok (wres st v), wst st v).\n'
assert old in g2
g2 = g2.replace(old, '    Hypothesis hWrite : forall st v, K st -> run (write_CSR c v) st = Some (Ok (wres st v), wst st v).\n')
old = '    Hypothesis hFr : forall st v r, prot r -> wst st v r = st r.\n'
assert old in g2
g2 = g2.replace(old, '    Hypothesis hFr : forall st v r, K st -> prot r -> wst st v r = st r.\n')
for who, arg in (('Reg', 'rs1'), ('Imm', 'imm')):
    old = '''pose proof (run_CSR%s_genK c rdv wres wst (fun (_: sstate) (_: mword 32) => True) K
        hRead (fun st v _ => hWrite st v) hCheck hExt hCbW hCbR hn344 hn144 %s rd op st Hp (hK st _ HI) (fun _ => I)) as R.''' % (who, arg)
    new = '''pose proof (run_CSR%s_genK c rdv wres wst (fun (st0: sstate) (_: mword 32) => K st0) K
        hRead (fun st0 v Hk => hWrite st0 v Hk) hCheck hExt hCbW hCbR hn344 hn144 %s rd op st Hp (hK st _ HI) (fun _ => hK st _ HI)) as R.''' % (who, arg)
    assert old in g2, who
    g2 = g2.replace(old, new)
old = '(fun v\' r Hr => hFr st v\' r Hr)'
assert old in g2
g2 = g2.replace(old, '(fun v\' r Hr => hFr st v\' r (hK st _ HI) Hr)')
g2 = g2.replace('InvM_cntK_reg', 'InvM_cntK2_reg').replace('InvM_cntK_imm', 'InvM_cntK2_imm')
assert 'hFr st v\' r (hK st _ HI) Hr' in g2

body = r'''
Section CntK2.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
''' + g2 + r'''
End CntK2.

Definition wsrcH (st: sstate) (v: mword 32) : mword 64 := concat_vec v (subrange_vec_dec (st mstatus) 31 0).

Definition wst310 (st: sstate) (v: mword 32) : sstate :=
  supd st mstatus (legal_pure (st mstatus) (wsrcH st v) (mpp_leg (wsrcH st v))).

Definition m310_rdv (st: sstate) : mword 32 := subrange_vec_dec (_update_Mstatus_SDT (st mstatus) ('b"0")) 63 32.

Definition m310_wres (st: sstate) (v: mword 32) : mword 32 :=
  subrange_vec_dec (_update_Mstatus_SDT (legal_pure (st mstatus) (wsrcH st v) (mpp_leg (wsrcH st v))) ('b"0")) 63 32.

Definition K310 (st: sstate) : Prop := st misa = misa_coeur /\ mclean (st mstatus) /\ tb (st mstatus) 11 = tb (st mstatus) 12.

Lemma K310_of_InvM (st: sstate) (cs: PrivRegs) : InvM st cs -> K310 st.
Proof.
  intros ((H1 & H2 & H3 & H4 & H5 & H6) & Hc & Mtw).
  refine (conj H6 (conj Hc _)).
  destruct H2 as (_ & _ & Hm & _).
  destruct (tb (st mstatus) 11) eqn:E1, (tb (st mstatus) 12) eqn:E2; unfold b2z in Hm; try reflexivity; exfalso; lia.
Qed.

Lemma wsrcH_low (st: sstate) (v: mword 32) (j: Z) : 0 <= j < 32 -> tb (wsrcH st v) j = tb (st mstatus) j.
Proof.
  intros Hj. unfold tb, wsrcH. etransitivity; [exact (tb_concat_low v (subrange_vec_dec (st mstatus) 31 0) j Hj) |].
  rewrite uint_sub32, Z.shiftr_0_r, Z.mod_pow2_bits_low by lia. reflexivity.
Qed.

Lemma mppH_bits (st: sstate) (v: mword 32) :
  Z.testbit (uint (_get_Mstatus_MPP (wsrcH st v))) 0 = tb (st mstatus) 11 /\ Z.testbit (uint (_get_Mstatus_MPP (wsrcH st v))) 1 = tb (st mstatus) 12.
Proof.
  assert (E : uint (_get_Mstatus_MPP (wsrcH st v)) = Z.shiftr (uint (wsrcH st v)) 11 mod 2 ^ (12 - 11 + 1))
    by exact (uint_subrange (wsrcH st v) 12 11 ltac:(lia) ltac:(lia)).
  rewrite E. split.
  - rewrite Z.mod_pow2_bits_low by lia. rewrite Z.shiftr_spec by lia. change (0 + 11) with 11.
    exact (wsrcH_low st v 11 ltac:(lia)).
  - rewrite Z.mod_pow2_bits_low by lia. rewrite Z.shiftr_spec by lia. change (1 + 11) with 12.
    exact (wsrcH_low st v 12 ltac:(lia)).
Qed.

Lemma mppH_legal (st: sstate) (v: mword 32) : K310 st ->
  mpp_leg (wsrcH st v) = _get_Mstatus_MPP (wsrcH st v).
Proof.
  intros (_ & _ & Heq). unfold mpp_leg.
  destruct (mppH_bits st v) as (B0 & B1).
  set (x := uint (_get_Mstatus_MPP (wsrcH st v))) in *.
  pose proof (uint_range (_get_Mstatus_MPP (wsrcH st v))) as R. specialize (R ltac:(lia)). fold x in R.
  change (2 ^ (12 - 11 + 1)) with 4 in R.
  assert (Hx : x = 0 \/ x = 3).
  { assert (H4 : x = 0 \/ x = 1 \/ x = 2 \/ x = 3) by lia.
    destruct H4 as [E|[E|[E|E]]]; [left; exact E | | | right; exact E].
    - rewrite E in B0, B1. assert (T0: Z.testbit 1 0 = true) by reflexivity. assert (T1: Z.testbit 1 1 = false) by reflexivity.
      rewrite T0 in B0. rewrite T1 in B1. rewrite <- B0, <- B1 in Heq. discriminate.
    - rewrite E in B0, B1. assert (T0: Z.testbit 2 0 = false) by reflexivity. assert (T1: Z.testbit 2 1 = true) by reflexivity.
      rewrite T0 in B0. rewrite T1 in B1. rewrite <- B0, <- B1 in Heq. discriminate. }
  destruct Hx as [H|H]; rewrite H; reflexivity.
Qed.

Lemma legal_X_bits (st: sstate) (v: mword 32) (j: Z) : K310 st -> 0 <= j < 64 ->
  tb (legal_pure (st mstatus) (wsrcH st v) (mpp_leg (wsrcH st v))) j = tb (st mstatus) j.
Proof.
  intros HK Hj. destruct HK as (Hm & Hc & Heq) eqn:HKe. clear HKe.
  assert (HK' : K310 st) by exact (conj Hm (conj Hc Heq)).
  destruct (Z.eq_dec j 3) as [->|N3]; [rewrite leg_b3; exact (wsrcH_low st v 3 ltac:(lia))|].
  destruct (Z.eq_dec j 7) as [->|N7]; [rewrite leg_b7; exact (wsrcH_low st v 7 ltac:(lia))|].
  destruct (Z.eq_dec j 17) as [->|N17]; [rewrite leg_b17; exact (wsrcH_low st v 17 ltac:(lia))|].
  destruct (Z.eq_dec j 21) as [->|N21]; [rewrite leg_b21; exact (wsrcH_low st v 21 ltac:(lia))|].
  destruct (Z.eq_dec j 11) as [->|N11]; [rewrite leg_b11, (mppH_legal st v HK'); exact (proj1 (mppH_bits st v))|].
  destruct (Z.eq_dec j 12) as [->|N12]; [rewrite leg_b12, (mppH_legal st v HK'); exact (proj2 (mppH_bits st v))|].
  rewrite (leg_clean (st mstatus) (wsrcH st v) (mpp_leg (wsrcH st v)) Hc j Hj N3 N7 N11 N12 N17 N21). symmetry.
  exact (Hc j Hj N3 N7 N11 N12 N17 N21).
Qed.

Lemma legal_X_eq (st: sstate) (v: mword 32) : K310 st ->
  legal_pure (st mstatus) (wsrcH st v) (mpp_leg (wsrcH st v)) = st mstatus.
Proof.
  intros HK. set (X := legal_pure (st mstatus) (wsrcH st v) (mpp_leg (wsrcH st v))).
  apply mw_ext_gen. apply Z.bits_inj'. intros j Hj.
  destruct (Z_lt_dec j 64) as [L|L].
  - exact (legal_X_bits st v j HK ltac:(lia)).
  - pose proof (uint_range X) as R1. specialize (R1 ltac:(lia)).
    pose proof (uint_range (st mstatus)) as R2. specialize (R2 ltac:(lia)).
    rewrite (tb_hi' (uint X) 64 j) by lia. rewrite (tb_hi' (uint (st mstatus)) 64 j) by lia. reflexivity.
Qed.

Lemma wst310_same (st: sstate) (v: mword 32) (r: register) : K310 st -> prot r -> wst310 st v r = st r.
Proof.
  intros HK Hp. unfold wst310. rewrite (legal_X_eq st v HK). unfold prot in Hp.
  destruct Hp as [H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]; subst r;
    first [ (rewrite supd_same; reflexivity) | (rewrite supd_other by discriminate; reflexivity) ].
Qed.

(** CSR 0x310 : mstatush *)
Lemma m310_read : read_CSR (Ox"310") = (read_mstatus tt >>= fun w => returnM (subrange_vec_dec w 63 32)).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m310_hRead (st: sstate) : run (read_CSR (Ox"310")) st = Some (m310_rdv st, st).
Proof. rewrite m310_read. rewrite run_bind, run_read_mstatus. cbv iota. rewrite run_ret. reflexivity. Qed.
Lemma m310_write (v: mword 32) : write_CSR (Ox"310") v =
  (read_reg mstatus >>= fun w10 => read_reg mstatus >>= fun w11 =>
   legalize_mstatus w10 (concat_vec v (subrange_vec_dec w11 31 0)) >>= fun w12 =>
   write_reg mstatus w12 >> (read_mstatus tt >>= fun w13 => returnM (Ok (subrange_vec_dec w13 63 32)))).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m310_hWrite (st: sstate) (v: mword 32) : K310 st ->
  run (write_CSR (Ox"310") v) st = Some (Ok (m310_wres st v), wst310 st v).
Proof.
  intros (Hm & _ & _). rewrite m310_write.
  rewrite run_bind, run_rd64. cbv iota. rewrite run_bind, run_rd64. cbv iota.
  rewrite run_bind, (run_leg st _ _ Hm). cbv iota.
  rewrite run_bind0, run_wr. cbv iota.
  rewrite run_bind, run_read_mstatus. cbv iota. rewrite run_ret.
  unfold m310_wres, wst310, wsrcH, mpp_leg. rewrite supd_same. reflexivity.
Qed.
Lemma m310_check (acc: CSRAccessType) (st: sstate) : K310 st -> run (check_CSR_result (Ox"310") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. intros (Hm & _ & _). destruct acc; (vm_compute; try rewrite Hm; vm_compute; reflexivity). Qed.
Lemma m310_ext (acc: CSRAccessType) : ext_check_CSR (Ox"310") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m310_lookup : Spec.CSR.lookupCSR 784 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m310_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 784 8 10)))
    (andb (Z.eqb (bitSlice 784 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 784)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m310_n344 : eq_vec (Ox"310" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m310_n144 : eq_vec (Ox"310" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m310_wcb (st: sstate) v : run (csr_id_write_callback (Ox"310") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m310_rcb (st: sstate) v : run (csr_id_read_callback (Ox"310") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I310.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m310_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m310_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_310_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"310") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 784))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cntK2_reg (Ox"310") 784 Spec.CSR.InvalidCSR m310_rdv m310_wres wst310 K310
      m310_hRead m310_hWrite m310_check m310_ext m310_wcb m310_rcb m310_n344 m310_n144 m310_lookup m310_hGet m310_hSet m310_perm
      wst310_same K310_of_InvM op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_310_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"310") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 784))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cntK2_imm (Ox"310") 784 Spec.CSR.InvalidCSR m310_rdv m310_wres wst310 K310
      m310_hRead m310_hWrite m310_check m310_ext m310_wcb m310_rcb m310_n344 m310_n144 m310_lookup m310_hGet m310_hSet m310_perm
      wst310_same K310_of_InvM op imm rd st s).
  Qed.
End I310.
'''

names = ['InvM_CSR_310_reg', 'InvM_CSR_310_imm', 'InvM_cntK2_reg', 'InvM_cntK2_imm']
if len(sys.argv) > 1 and sys.argv[1] == '--names':
    print(' '.join(names))
else:
    sys.stdout.write(doc + hdr + '\n' + body)
