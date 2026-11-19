(** * Conservation de [InvM] par les Zicsr sur [mip]

    Sail : [mip] est le seul CSR dont la valeur rendue dans [rd] ([read_mip IncludePlatformInterrupts]) diffère de celle qui sert au calcul
    de la valeur écrite ([read_CSR] = [read_mip ExcludePlatformInterrupts]) ; [SailCsrGenMip] en tient compte.  Les extensions S, H et
    Sscofpmf étant absentes et [plat_have_sig] faux, [legalize_mip] et [read_mip] sont purs ; [write_CSR 0x344] ne change que le registre [mip].
    Spécification : les champs de [mip] sont figés à 0 ou en lecture seule ([MSIP]) : [setCSR MIP] ne change rien.  [InvM_CSR_344_reg]
    et [InvM_CSR_344_imm] : les deux côtés réussissent et [InvM] est conservé (la valeur lue n'est pas comparée : le bit [MTIP] de Sail
    vient de l'horloge du modèle, voir le §5 bis du cadrage).

    Axiomes : ceux de [SailInvMie]. *)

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
  Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailCsrGen Aizelin.Sail.SailCsrGenMip Aizelin.Sail.SailCsrSpecGen Aizelin.Sail.SailCsrBr Aizelin.Sail.SailEquivCsrGen
  Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailCsrInst Aizelin.Sail.SailDecode Aizelin.Sail.SailMret Aizelin.Sail.SailFrame Aizelin.Sail.SailInv
  Aizelin.Sail.SailIllegalEq Aizelin.Sail.SailMretEq Aizelin.Sail.SailTrapEq
  Aizelin.Sail.SailMretBits Aizelin.Sail.SailCsrMstatus Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailInvTbl Aizelin.Sail.SailInvMisa
  Aizelin.Sail.SailInvMie.
Import Defs.
Local Open Scope Z_scope.

Lemma legalize_mip_ret (o v: mword 32) : exists x, legalize_mip o v = returnM x.
Proof.
  unfold legalize_mip, supported_interrupts_mask.
  rewrite ?ce_sscofpmf, ?ce_S, ?ce_H. eexists. reflexivity.
Qed.

Definition lmip (o v: mword 32) : mword 32 :=
  match legalize_mip o v with Interface.Ret x => x | _ => o end.

Lemma legalize_mip_lmip (o v: mword 32) : legalize_mip o v = returnM (lmip o v).
Proof. destruct (legalize_mip_ret o v) as [x Hx]. unfold lmip. rewrite Hx. reflexivity. Qed.

Lemma read_mip_ret (st: sstate) : exists x, run (read_mip IncludePlatformInterrupts) st = Some (x, st).
Proof.
  unfold read_mip. cbv iota.
  unfold external_interrupts_pending, supervisor_software_interrupt_pending, supported_interrupts_mask.
  rewrite ?ce_sscofpmf, ?ce_S, ?ce_H. unfold plat_have_sig. cbv iota beta.
  repeat (first [ rewrite run_bind | rewrite run_ret | rewrite run_rd | cbv beta iota ]).
  eexists. reflexivity.
Qed.

Definition rdI (st: sstate) : mword 32 :=
  match run (read_mip IncludePlatformInterrupts) st with Some (x, _) => x | None => st mip end.

Lemma rdI_run (st: sstate) : run (read_mip IncludePlatformInterrupts) st = Some (rdI st, st).
Proof. destruct (read_mip_ret st) as [x Hx]. unfold rdI. rewrite Hx. reflexivity. Qed.

Lemma m344_read : read_CSR (Ox"344") = read_reg mip.
Proof. unfold read_CSR. sel. reflexivity. Qed.

Lemma m344_write (v: mword 32) : write_CSR (Ox"344") v =
  ((write_mip v) >> (read_mip IncludePlatformInterrupts) >>= fun w => returnM (Ok w)).
Proof. unfold write_CSR. sel. reflexivity. Qed.

Lemma m344_hRead (st: sstate) : run (read_CSR (Ox"344")) st = Some ((fun st : sstate => st mip) st, st).
Proof. rewrite m344_read. exact (run_rd mip st). Qed.

Lemma m344_hWrite (st: sstate) (v: mword 32) :
  run (write_CSR (Ox"344") v) st =
  Some (Ok ((fun (st: sstate) (v: mword 32) => rdI (supd st mip (lmip (st mip) v))) st v), (fun (st: sstate) (v: mword 32) => supd st mip (lmip (st mip) v)) st v).
Proof.
  rewrite m344_write. unfold write_mip.
  rewrite run_bind. rewrite run_bind0. rewrite (run_read_reg_bind mip). cbv beta.
  rewrite legalize_mip_lmip. rewrite run_bind. rewrite run_ret. cbv beta iota.
  assert (W: run (write_reg mip (lmip (st mip) v)) st = Some (tt, supd st mip (lmip (st mip) v))) by reflexivity.
  rewrite W. rewrite rdI_run. rewrite run_ret. reflexivity.
Qed.

Lemma m344_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"344") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m344_ext (acc: CSRAccessType) : ext_check_CSR (Ox"344") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m344_lookup : Spec.CSR.lookupCSR 836 = Spec.CSR.MIP.
Proof. vm_compute. reflexivity. Qed.
Lemma m344_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 836 8 10)))
    (andb (Z.eqb (bitSlice 836 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 836)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m344_n344 : eq_vec (Ox"344" : mword 12) (Ox"344") = true. Proof. vm_compute. reflexivity. Qed.
Lemma m344_wcb (st: sstate) v : run (csr_id_write_callback (Ox"344") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m344_rcb (st: sstate) v : run (csr_id_read_callback (Ox"344") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.


Definition mip_g (cs: PrivRegs) : Z :=
  Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor 0 (Z.shiftl 0 1)) (Z.shiftl (r_msip cs) 3)) (Z.shiftl 0 4)) (Z.shiftl 0 5))
    (Z.shiftl 0 7)) (Z.shiftl 0 8)) (Z.shiftl 0 9)) (Z.shiftl 0 11).

Lemma supd_mip_prot (st: sstate) (x: mword 32) (r: register) : prot r -> supd st mip x r = st r.
Proof.
  intros Hp. unfold prot in Hp.
  destruct Hp as [H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]; subst r; rewrite supd_other by discriminate; reflexivity.
Qed.

Lemma csr_resI_ps (rdv: sstate -> mword 32) (wst: sstate -> mword 32 -> sstate) (dv: sstate -> mword 32) (op: csrop) (v: mword 32) (rd: regidx) (isz: bool) (st: sstate) :
  (forall v' r, prot r -> wst st v' r = st r) -> prot_same st (csr_resI rdv wst dv op v rd isz st).
Proof.
  intros Hw r Hp. unfold csr_resI. destruct op.
  - rewrite (prot_same_sset _ _ _ r Hp). apply Hw; exact Hp.
  - destruct isz; rewrite (prot_same_sset _ _ _ r Hp); [reflexivity | apply Hw; exact Hp].
  - destruct isz; rewrite (prot_same_sset _ _ _ r Hp); [reflexivity | apply Hw; exact Hp].
Qed.

Section M.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m344_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MIP) s = ONormal (mip_g (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. unfold mip_g. vm_compute. reflexivity. Qed.

  Lemma m344_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MIP v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma spec_cs_same_mip (op: csrop) (xm: W) (isz: bool) (rd: Z) (s: MPrivMachine) :
    mpcsrs (spec_res mip_g (fun (cs: PrivRegs) (_: Z) => cs) op xm isz rd s) = mpcsrs s.
  Proof.
    destruct (spec_res_form mip_g (fun (cs: PrivRegs) (_: Z) => cs) op xm isz rd s) as [E|[u E]]; exact E.
  Qed.
  Theorem InvM_CSR_344_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"344") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 836))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    intros HI Hp Hm.
    pose proof (run_CSRReg_genI (Ox"344") (fun st : sstate => st mip) (fun (st: sstate) (v: mword 32) => rdI (supd st mip (lmip (st mip) v)))
      (fun (st: sstate) (v: mword 32) => supd st mip (lmip (st mip) v)) (fun (st: sstate) (_: mword 32) => True)
      m344_hRead (fun st v _ => m344_hWrite st v) m344_check m344_ext m344_wcb m344_rcb m344_n344 rdI rdI_run rs1 rd op st Hp (fun _ => I)) as R.
    set (st' := csr_resI (fun st : sstate => st mip) (fun (st: sstate) (v: mword 32) => supd st mip (lmip (st mip) v)) rdI op (sget st (ridx rs1)) rd (generic_eq rs1 zreg) st) in *.
    assert (Hps: prot_same st st') by exact (csr_resI_ps _ _ _ op _ rd _ st (fun v' r Hr => supd_mip_prot st _ r Hr)).
    refine (ex_intro _ st' (ex_intro _ (spec_res mip_g (fun (cs: PrivRegs) (_: Z) => cs) op (MinimalMMIO.getReg (sregs s) (ridx rs1)) (Z.eqb (ridx rs1) 0) (ridx rd) s) (conj R (conj _ (conj _ _))))).
    - destruct op; cbv [csr_ci_reg].
      + rewrite (gen_Csrrw 836 Spec.CSR.MIP mip_g (fun (cs: PrivRegs) (_: Z) => cs) m344_lookup m344_hGet m344_hSet m344_perm (ridx rd) (ridx rs1) s Hm). reflexivity.
      + rewrite (gen_Csrrs 836 Spec.CSR.MIP mip_g (fun (cs: PrivRegs) (_: Z) => cs) m344_lookup m344_hGet m344_hSet m344_perm (ridx rd) (ridx rs1) s Hm). reflexivity.
      + rewrite (gen_Csrrc 836 Spec.CSR.MIP mip_g (fun (cs: PrivRegs) (_: Z) => cs) m344_lookup m344_hGet m344_hSet m344_perm (ridx rd) (ridx rs1) s Hm). reflexivity.
    - rewrite spec_cs_same_mip. exact (invM_noncsr st st' _ Hps HI).
    - rewrite (Hps _ prot_priv). exact Hp.
  Qed.

  Theorem InvM_CSR_344_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"344") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 836))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    intros HI Hp Hm.
    pose proof (run_CSRImm_genI (Ox"344") (fun st : sstate => st mip) (fun (st: sstate) (v: mword 32) => rdI (supd st mip (lmip (st mip) v)))
      (fun (st: sstate) (v: mword 32) => supd st mip (lmip (st mip) v)) (fun (st: sstate) (_: mword 32) => True)
      m344_hRead (fun st v _ => m344_hWrite st v) m344_check m344_ext m344_wcb m344_rcb m344_n344 rdI rdI_run imm rd op st Hp (fun _ => I)) as R.
    set (st' := csr_resI (fun st : sstate => st mip) (fun (st: sstate) (v: mword 32) => supd st mip (lmip (st mip) v)) rdI op (zero_extend' 32 imm) rd (eq_vec imm (zeros' 5)) st) in *.
    assert (Hps: prot_same st st') by exact (csr_resI_ps _ _ _ op _ rd _ st (fun v' r Hr => supd_mip_prot st _ r Hr)).
    refine (ex_intro _ st' (ex_intro _ (spec_res mip_g (fun (cs: PrivRegs) (_: Z) => cs) op (Zmod.of_Z (2 ^ 32) (uint imm) : W) (Z.eqb (uint imm) 0) (ridx rd) s) (conj R (conj _ (conj _ _))))).
    - destruct op; cbv [csr_ci_imm].
      + rewrite (gen_Csrrwi 836 Spec.CSR.MIP mip_g (fun (cs: PrivRegs) (_: Z) => cs) m344_lookup m344_hGet m344_hSet m344_perm (ridx rd) (uint imm) s Hm). reflexivity.
      + rewrite (gen_Csrrsi 836 Spec.CSR.MIP mip_g (fun (cs: PrivRegs) (_: Z) => cs) m344_lookup m344_hGet m344_hSet m344_perm (ridx rd) (uint imm) s Hm). reflexivity.
      + rewrite (gen_Csrrci 836 Spec.CSR.MIP mip_g (fun (cs: PrivRegs) (_: Z) => cs) m344_lookup m344_hGet m344_hSet m344_perm (ridx rd) (uint imm) s Hm). reflexivity.
    - rewrite spec_cs_same_mip. exact (invM_noncsr st st' _ Hps HI).
    - rewrite (Hps _ prot_priv). exact Hp.
  Qed.
End M.
