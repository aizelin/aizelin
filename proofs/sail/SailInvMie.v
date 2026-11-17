(** * Conservation de [InvM] par les Zicsr sur [mie]

    Sail : [write_CSR 0x304] lit [mie], le légalise ([legalize_mie], pure : les extensions S, H et Sscofpmf sont absentes) et le réécrit : seul
    le registre [mie], hors des registres protégés, change.  Spécification : [setCSR MIE] règle [MSIE], [MTIE], [MEIE] ([r_msie], [r_mtie],
    [r_meie]) ; les champs de [InvM] ne bougent pas.  [InvM_CSR_304_reg] et [InvM_CSR_304_imm] : les deux côtés réussissent et [InvM]
    est conservé (la relation [rel] n'est pas énoncée).  [InvM_of_frame] : [InvM] se conserve quand les registres protégés de Sail ne
    changent pas et que les champs de la spécification lus par [InvM] ne changent pas.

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
  Aizelin.Sail.SailIllegalEq Aizelin.Sail.SailMretEq Aizelin.Sail.SailTrapEq
  Aizelin.Sail.SailMretBits Aizelin.Sail.SailCsrMstatus Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailInvTbl Aizelin.Sail.SailInvMisa.
Import Defs.
Local Open Scope Z_scope.

Lemma InvM_of_frame (st st': sstate) (cs cs': PrivRegs) :
  prot_same st st' -> InvM st cs ->
  (forall e, In e csr_tblN -> snd e cs' = snd e cs) ->
  r_mie cs' = r_mie cs -> r_mpie cs' = r_mpie cs -> r_mpp cs' = r_mpp cs -> r_mprv cs' = r_mprv cs -> r_tw cs' = r_tw cs ->
  r_mtvb cs' = r_mtvb cs -> InvM st' cs'.
Proof.
  intros Hs ((H1 & H2 & H3 & H4 & H5 & H6) & H7 & H8) Hn E1 E2 E3 E4 E5 E6.
  pose proof (csr_rel_frame_N st st' cs Hs H1) as C1.
  pose proof (mst_rel_frame st st' cs Hs H2) as M1.
  pose proof (mtv_rel_frame st st' cs Hs H3) as V1.
  refine (conj (conj _ (conj _ (conj _ (conj _ (conj _ _))))) (conj _ _)).
  - intros e He. rewrite (Hn e He). exact (C1 e He).
  - unfold mst_rel in *. rewrite E1, E2, E3, E4. exact M1.
  - unfold mtv_rel in *. rewrite E6. exact V1.
  - rewrite E3. exact H4.
  - unfold tb. rewrite (Hs _ prot_mstatus). exact H5.
  - rewrite (Hs _ prot_misa). exact H6.
  - rewrite (Hs _ prot_mstatus). exact H7.
  - rewrite (Hs _ prot_mstatus), E5. exact H8.
Qed.

Lemma ce_sscofpmf : currentlyEnabled Ext_Sscofpmf = returnM false. Proof. reflexivity. Qed.
Lemma ce_S : currentlyEnabled Ext_S = returnM false. Proof. reflexivity. Qed.
Lemma ce_H : currentlyEnabled Ext_H = returnM false. Proof. reflexivity. Qed.

Lemma legalize_mie_ret (o v: mword 32) : exists x, legalize_mie o v = returnM x.
Proof.
  unfold legalize_mie, supported_interrupts_mask.
  rewrite ?ce_sscofpmf, ?ce_S, ?ce_H. eexists. reflexivity.
Qed.

Definition lmie (o v: mword 32) : mword 32 :=
  match legalize_mie o v with Interface.Ret x => x | _ => o end.

Lemma legalize_mie_lmie (o v: mword 32) : legalize_mie o v = returnM (lmie o v).
Proof. destruct (legalize_mie_ret o v) as [x Hx]. unfold lmie. rewrite Hx. reflexivity. Qed.

Lemma m304_read : read_CSR (Ox"304") = read_reg mie.
Proof. unfold read_CSR. sel. reflexivity. Qed.

Lemma m304_write (v: mword 32) : write_CSR (Ox"304") v =
  (read_reg mie >>= fun w0 => legalize_mie w0 v >>= fun w1 => write_reg mie w1 >> (read_reg mie >>= fun w2 => returnM (Ok w2))).
Proof. unfold write_CSR. sel. reflexivity. Qed.

Lemma m304_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"304") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m304_ext (acc: CSRAccessType) : ext_check_CSR (Ox"304") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m304_lookup : Spec.CSR.lookupCSR 772 = Spec.CSR.MIE.
Proof. vm_compute. reflexivity. Qed.
Lemma m304_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 772 8 10)))
    (andb (Z.eqb (bitSlice 772 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 772)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m304_n344 : eq_vec (Ox"304" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m304_n144 : eq_vec (Ox"304" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m304_wcb (st: sstate) v : run (csr_id_write_callback (Ox"304") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m304_rcb (st: sstate) v : run (csr_id_read_callback (Ox"304") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Lemma m304_hRead (st: sstate) : run (read_CSR (Ox"304")) st = Some ((fun st : sstate => st mie) st, st).
Proof. rewrite m304_read. reflexivity. Qed.

Lemma m304_hWrite (st: sstate) (v: mword 32) :
  run (write_CSR (Ox"304") v) st = Some (Ok ((fun (st: sstate) (v: mword 32) => lmie (st mie) v) st v), (fun (st: sstate) (v: mword 32) => supd st mie (lmie (st mie) v)) st v).
Proof.
  rewrite m304_write, run_read_reg_bind. cbv beta iota.
  rewrite legalize_mie_lmie.
  refine (eq_trans (run_bind _ _ st) _). rewrite run_ret. cbv beta iota.
  rewrite run_write_reg_bind0, run_read_reg_bind, supd_same. cbv beta iota. rewrite run_ret. reflexivity.
Qed.

Lemma supd_mie_prot (st: sstate) (x: mword 32) (r: register) : prot r -> supd st mie x r = st r.
Proof.
  intros Hp. unfold prot in Hp.
  destruct Hp as [H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]; subst r; rewrite supd_other by discriminate; reflexivity.
Qed.

Definition mie_g (cs: PrivRegs) : Z :=
  Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor 0 (Z.shiftl 0 1)) (Z.shiftl (r_msie cs) 3)) (Z.shiftl 0 4)) (Z.shiftl 0 5))
    (Z.shiftl (r_mtie cs) 7)) (Z.shiftl 0 8)) (Z.shiftl 0 9)) (Z.shiftl (r_meie cs) 11).

Definition mie_wr (cs: PrivRegs) (v: Z) : PrivRegs :=
  set_meie (set_mtie (set_msie cs (bitSlice v 3 4)) (bitSlice v 7 8)) (bitSlice v 11 12).

Section M.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m304_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MIE) s = ONormal (mie_g (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. unfold mie_g. vm_compute. reflexivity. Qed.

  Lemma m304_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MIE v) s = ONormal tt (mkMPrivMachine s.(mpbase) (mie_wr s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. unfold mie_wr, set_meie, set_mtie, set_msie. vm_compute. reflexivity. Qed.

  Lemma mie_wr_tbl (cs: PrivRegs) (u: Z) (e: csr_entry) : In e csr_tblN -> snd e (mie_wr cs u) = snd e cs.
  Proof.
    intros He. destruct cs. cbn [csr_tblN In] in He.
    repeat (destruct He as [<-|He]); try contradiction; reflexivity.
  Qed.

  Lemma mie_res (op: csrop) (xm: W) (isz: bool) (rd: Z) (s: MPrivMachine) (st st': sstate) :
    prot_same st st' -> InvM st (mpcsrs s) ->
    InvM st' (mpcsrs (spec_res mie_g mie_wr op xm isz rd s)).
  Proof.
    intros Hps HI.
    destruct (spec_res_form mie_g mie_wr op xm isz rd s) as [E|[u E]]; rewrite E.
    - exact (invM_noncsr st st' _ Hps HI).
    - refine (InvM_of_frame st st' _ _ Hps HI _ _ _ _ _ _ _).
      + intros e He. exact (mie_wr_tbl _ u e He).
      + destruct (mpcsrs s). reflexivity.
      + destruct (mpcsrs s). reflexivity.
      + destruct (mpcsrs s). reflexivity.
      + destruct (mpcsrs s). reflexivity.
      + destruct (mpcsrs s). reflexivity.
      + destruct (mpcsrs s). reflexivity.
  Qed.

  Theorem InvM_CSR_304_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"304") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 772))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    intros HI Hp Hm.
    pose proof (run_CSRReg_gen (Ox"304") (fun st : sstate => st mie) (fun (st: sstate) (v: mword 32) => lmie (st mie) v)
      (fun (st: sstate) (v: mword 32) => supd st mie (lmie (st mie) v)) (fun (st: sstate) (_: mword 32) => True)
      m304_hRead (fun st v _ => m304_hWrite st v) m304_check m304_ext m304_wcb m304_rcb m304_n344 m304_n144 rs1 rd op st Hp (fun _ => I)) as R.
    set (st' := csr_res (fun st : sstate => st mie) (fun (st: sstate) (v: mword 32) => supd st mie (lmie (st mie) v)) op (sget st (ridx rs1)) rd (generic_eq rs1 zreg) st) in *.
    assert (Hps: prot_same st st') by exact (csr_res_ps _ _ op _ rd _ st (fun v' r Hr => supd_mie_prot st _ r Hr)).
    refine (ex_intro _ st' (ex_intro _ (spec_res mie_g mie_wr op (MinimalMMIO.getReg (sregs s) (ridx rs1)) (Z.eqb (ridx rs1) 0) (ridx rd) s) (conj R (conj _ (conj _ _))))).
    - destruct op; cbv [csr_ci_reg].
      + rewrite (gen_Csrrw 772 Spec.CSR.MIE mie_g mie_wr m304_lookup m304_hGet m304_hSet m304_perm (ridx rd) (ridx rs1) s Hm). reflexivity.
      + rewrite (gen_Csrrs 772 Spec.CSR.MIE mie_g mie_wr m304_lookup m304_hGet m304_hSet m304_perm (ridx rd) (ridx rs1) s Hm). reflexivity.
      + rewrite (gen_Csrrc 772 Spec.CSR.MIE mie_g mie_wr m304_lookup m304_hGet m304_hSet m304_perm (ridx rd) (ridx rs1) s Hm). reflexivity.
    - exact (mie_res op _ _ _ s st st' Hps HI).
    - rewrite (Hps _ prot_priv). exact Hp.
  Qed.

  Theorem InvM_CSR_304_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"304") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 772))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    intros HI Hp Hm.
    pose proof (run_CSRImm_gen (Ox"304") (fun st : sstate => st mie) (fun (st: sstate) (v: mword 32) => lmie (st mie) v)
      (fun (st: sstate) (v: mword 32) => supd st mie (lmie (st mie) v)) (fun (st: sstate) (_: mword 32) => True)
      m304_hRead (fun st v _ => m304_hWrite st v) m304_check m304_ext m304_wcb m304_rcb m304_n344 m304_n144 imm rd op st Hp (fun _ => I)) as R.
    set (st' := csr_res (fun st : sstate => st mie) (fun (st: sstate) (v: mword 32) => supd st mie (lmie (st mie) v)) op (zero_extend' 32 imm) rd (eq_vec imm (zeros' 5)) st) in *.
    assert (Hps: prot_same st st') by exact (csr_res_ps _ _ op _ rd _ st (fun v' r Hr => supd_mie_prot st _ r Hr)).
    refine (ex_intro _ st' (ex_intro _ (spec_res mie_g mie_wr op (Zmod.of_Z (2 ^ 32) (uint imm) : W) (Z.eqb (uint imm) 0) (ridx rd) s) (conj R (conj _ (conj _ _))))).
    - destruct op; cbv [csr_ci_imm].
      + rewrite (gen_Csrrwi 772 Spec.CSR.MIE mie_g mie_wr m304_lookup m304_hGet m304_hSet m304_perm (ridx rd) (uint imm) s Hm). reflexivity.
      + rewrite (gen_Csrrsi 772 Spec.CSR.MIE mie_g mie_wr m304_lookup m304_hGet m304_hSet m304_perm (ridx rd) (uint imm) s Hm). reflexivity.
      + rewrite (gen_Csrrci 772 Spec.CSR.MIE mie_g mie_wr m304_lookup m304_hGet m304_hSet m304_perm (ridx rd) (uint imm) s Hm). reflexivity.
    - exact (mie_res op _ _ _ s st st' Hps HI).
    - rewrite (Hps _ prot_priv). exact Hp.
  Qed.
End M.
