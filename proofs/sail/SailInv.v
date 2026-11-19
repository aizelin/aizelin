(** * Invariant d'état et sa conservation par classe d'instruction

    [Inv st cs] : relation des CSR que lisent les théorèmes ([csr_tblN] : [csr_tblA] sans [mtval], que le trap d'une
    instruction illégale écrit autrement que la spécification), bits de [mstatus] ([mst_rel]), [mtvec] ([mtv_rel]),
    [MPP] légal, [MPV] nul, [misa] égal à la constante du cœur.  [pmp_csr_rel] en découle ([inv_pmp]).

    Conservation (état final de la spécification [cs'] et de Sail [st']) :
    - instructions sans CSR dont l'exécution ne touche pas les registres protégés ([inv_noncsr] : [prot_same], de
      [nw_run] ou d'un résultat explicite, et champs de la spécification inchangés) ;
    - ECALL, EBREAK ([inv_ecall], [inv_ebreak]), écriture d'un CSR en lecture seule ([inv_illegal]) ;
    Reste à relier : MRET (sa conclusion n'a pas [mtv_rel]), les instructions Zicsr sur [mtvec], [mstatus], [mie], [mip],
    le fetch et les interruptions. *)

Set Default Timeout 300.
From Stdlib Require Import ZArith Lia List Bool.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Spec.Machine.
Require Import processor.PrivPlatform.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailEquivJump Aizelin.Sail.SailDecode Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailCsrInst
  Aizelin.Sail.SailCsrPmp Aizelin.Sail.SailPmpRel2 Aizelin.Sail.SailMretBits Aizelin.Sail.SailMretEq Aizelin.Sail.SailTrapEq
  Aizelin.Sail.SailIllegalEq Aizelin.Sail.SailFrame
  Aizelin.Sail.SailTrap Aizelin.Sail.SailTrapSpec Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailMretSpec
  Aizelin.Sail.SailSpecJump.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import riscv.Utility.Utility riscv.Spec.Decode riscv.Spec.Execute riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine processor.SpecExec.
Import Defs.
Local Open Scope Z_scope.

Definition Inv (st: sstate) (cs: PrivRegs) : Prop :=
  csr_rel csr_tblN st cs /\ mst_rel st cs /\ mtv_rel st cs /\ (r_mpp cs = 0 \/ r_mpp cs = 3)
  /\ tb (st mstatus) 39 = false /\ st misa = misa_coeur.

Lemma csr_rel_P_of_N st cs : csr_rel csr_tblN st cs -> csr_rel csr_tblP st cs.
Proof.
  intros H e He. apply H. cbn [csr_tblP In] in He. cbn [csr_tblN In].
  repeat (destruct He as [<-|He]); try contradiction; tauto.
Qed.

Theorem inv_pmp st cs : Inv st cs ->
  pmp_csr_rel st (r_pmpcfg0 cs) (r_pmpaddr0 cs) (r_pmpaddr1 cs) (r_pmpaddr2 cs) (r_pmpaddr3 cs).
Proof. intros (H & _). exact (pmp_csr_rel_of_csr_rel st cs (csr_rel_P_of_N st cs H)). Qed.

(** Tout [csr_tblN] se lit sur les registres protégés (sans [mtval]) : [csr_rel_frame] vaut pour [csr_tblN]. *)
Lemma csr_rel_frame_N st st' cs : prot_same st st' -> csr_rel csr_tblN st cs -> csr_rel csr_tblN st' cs.
Proof.
  intros Hf H e He. pose proof (H e He) as Hh. cbn [csr_tblN In] in He.
  repeat (destruct He as [<-|He]); try contradiction;
    (cbn -[apc] in Hh |- *;
     repeat (first [ rewrite (Hf _ prot_pmpcfg) | rewrite (Hf _ prot_pmpaddr) | rewrite (Hf _ prot_mscratch)
                   | rewrite (Hf _ prot_mtval) | rewrite (Hf _ prot_mepc) | rewrite (Hf _ prot_mcause) ]); exact Hh).
Qed.

(** Instructions sans CSR : Sail ne touche pas les registres protégés, la spécification ne change pas [cs]. *)
Theorem inv_noncsr st st' cs : prot_same st st' -> Inv st cs -> Inv st' cs.
Proof.
  intros Hs (H1 & H2 & H3 & H4 & H5 & H6).
  refine (conj (csr_rel_frame_N st st' cs Hs H1) (conj (mst_rel_frame st st' cs Hs H2) (conj (mtv_rel_frame st st' cs Hs H3) (conj H4 (conj _ _))))).
  - unfold tb. rewrite (Hs _ prot_mstatus). exact H5.
  - rewrite (Hs _ prot_misa). exact H6.
Qed.

(** ECALL et EBREAK avec l'hypothèse sur [csr_tblN] (même preuve que [equiv_ECALL], [equiv_EBREAK], par [trap_core_N]). *)
Section Traps.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation rel := (@rel Mem Registers).
  Theorem inv_ecall (st: sstate) (s: MPrivMachine) (p: Privilege) :
    rel st s -> csr_rel csr_tblN st (mpcsrs s) -> mst_rel st (mpcsrs s) -> mtv_rel st (mpcsrs s) ->
    (p = Machine \/ p = User) -> st cur_privilege = p -> mpmode s = pmode_of p ->
    exists st1 s', run (execute_ECALL tt) st = Some (Trap (p, ctx_ecall p, st PC), st)
      /\ run (handle_exception (ctx_ecall p)) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction Ecall)) s = OEarly s'
      /\ let st2 := supd st1 PC (st1 nextPC) in
         rel st2 s' /\ csr_rel csr_tblN st2 (mpcsrs s') /\ mst_rel st2 (mpcsrs s') /\ mtv_rel st2 (mpcsrs s')
         /\ st2 cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine /\ st2 misa = st misa
         /\ tb (st2 mstatus) 39 = false /\ (r_mpp (mpcsrs s') = 0 \/ r_mpp (mpcsrs s') = 3).
  Proof.
    intros Hrel Hcsr Hmst Hmtv Hp Hcp Hmd.
    destruct (hyps_ecall p) as (Hgen & Hval & Hgva).
    destruct (run_handle_exception (ctx_ecall p) None Hgen Hval Hgva eq_refl eq_refl st p Hp Hcp (mtv_dir st _ Hmtv))
      as (st1 & R1 & M1 & C1 & V1 & E1 & P1 & T1 & F1).
    assert (Hs : (mpmode s = Spec.Machine.Machine /\ code_of p = 11) \/ (mpmode s = Spec.Machine.User /\ code_of p = 8)).
    { destruct Hp as [H|H]; subst p; [left|right]; split; try exact Hmd; reflexivity. }
    destruct (exec_Ecall s (code_of p) Hs) as (s' & E & Tr).
    assert (Hcode : code_of p = 3 \/ code_of p = 8 \/ code_of p = 11) by (destruct Hp as [H|H]; subst p; cbn [code_of]; tauto).
    assert (HC : uint (st1 mcause) = code_of p).
    { rewrite C1. destruct Hp as [H|H]; subst p; (apply trap_mcause_val; [vm_compute; reflexivity | change (2 ^ 31) with 2147483648; cbn [code_of]; lia]). }
    exists st1, s'. refine (conj _ (conj _ (conj _ _))).
    - exact (run_execute_ECALL st p Hp Hcp).
    - exact R1.
    - exact E.
    - exact (trap_core_N st st1 s s' p (code_of p) Hrel Hcsr Hmst Hmtv Hp Hcp Hmd (or_intror Hcode) Tr M1 HC E1 P1 T1 (fun r a b c d e f g h _ => F1 r a b c d e f g h)).
  Qed.

  Theorem inv_ebreak (st: sstate) (s: MPrivMachine) (p: Privilege) :
    rel st s -> csr_rel csr_tblN st (mpcsrs s) -> mst_rel st (mpcsrs s) -> mtv_rel st (mpcsrs s) ->
    (p = Machine \/ p = User) -> st cur_privilege = p -> mpmode s = pmode_of p ->
    exists st1 s', run (execute_EBREAK tt) st = Some (Trap (p, ctx_ebreak (st PC), st PC), st)
      /\ run (handle_exception (ctx_ebreak (st PC))) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction Ebreak)) s = OEarly s'
      /\ let st2 := supd st1 PC (st1 nextPC) in
         rel st2 s' /\ csr_rel csr_tblN st2 (mpcsrs s') /\ mst_rel st2 (mpcsrs s') /\ mtv_rel st2 (mpcsrs s')
         /\ st2 cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine /\ st2 misa = st misa
         /\ tb (st2 mstatus) 39 = false /\ (r_mpp (mpcsrs s') = 0 \/ r_mpp (mpcsrs s') = 3).
  Proof.
    intros Hrel Hcsr Hmst Hmtv Hp Hcp Hmd.
    destruct (hyps_ebreak (st PC)) as (Hgen & Hval & Hgva).
    destruct (run_handle_exception (ctx_ebreak (st PC)) None Hgen Hval Hgva eq_refl eq_refl st p Hp Hcp (mtv_dir st _ Hmtv))
      as (st1 & R1 & M1 & C1 & V1 & E1 & P1 & T1 & F1).
    destruct (exec_Ebreak s) as (s' & E & Tr).
    assert (HC : uint (st1 mcause) = 3).
    { rewrite C1. apply trap_mcause_val; [vm_compute; reflexivity | change (2 ^ 31) with 2147483648; lia]. }
    exists st1, s'. refine (conj _ (conj _ (conj _ _))).
    - exact (run_execute_EBREAK st p Hp Hcp).
    - exact R1.
    - exact E.
    - exact (trap_core_N st st1 s s' p 3 Hrel Hcsr Hmst Hmtv Hp Hcp Hmd ltac:(tauto) Tr M1 HC E1 P1 T1 (fun r a b c d e f g h _ => F1 r a b c d e f g h)).
  Qed.


  Theorem Inv_ecall (st: sstate) (s: MPrivMachine) (p: Privilege) :
    Inv st (mpcsrs s) -> rel st s -> (p = Machine \/ p = User) -> st cur_privilege = p -> mpmode s = pmode_of p ->
    exists st1 s', run (execute_ECALL tt) st = Some (Trap (p, ctx_ecall p, st PC), st)
      /\ run (handle_exception (ctx_ecall p)) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction Ecall)) s = OEarly s'
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ Inv (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    intros (H1 & H2 & H3 & H4 & H5 & H6) Hrel Hp Hcp Hmd.
    destruct (inv_ecall st s p Hrel H1 H2 H3 Hp Hcp Hmd) as (st1 & s' & R1 & R2 & E & Hr & Hc & Hm & Ht & Hpv & Hmd' & Hmi & H39 & Hmpp).
    exists st1, s'. refine (conj R1 (conj R2 (conj E (conj Hr (conj _ (conj Hpv Hmd')))))).
    refine (conj Hc (conj Hm (conj Ht (conj Hmpp (conj H39 _))))). rewrite Hmi. exact H6.
  Qed.

  Theorem Inv_ebreak (st: sstate) (s: MPrivMachine) (p: Privilege) :
    Inv st (mpcsrs s) -> rel st s -> (p = Machine \/ p = User) -> st cur_privilege = p -> mpmode s = pmode_of p ->
    exists st1 s', run (execute_EBREAK tt) st = Some (Trap (p, ctx_ebreak (st PC), st PC), st)
      /\ run (handle_exception (ctx_ebreak (st PC))) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction Ebreak)) s = OEarly s'
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ Inv (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    intros (H1 & H2 & H3 & H4 & H5 & H6) Hrel Hp Hcp Hmd.
    destruct (inv_ebreak st s p Hrel H1 H2 H3 Hp Hcp Hmd) as (st1 & s' & R1 & R2 & E & Hr & Hc & Hm & Ht & Hpv & Hmd' & Hmi & H39 & Hmpp).
    exists st1, s'. refine (conj R1 (conj R2 (conj E (conj Hr (conj _ (conj Hpv Hmd')))))).
    refine (conj Hc (conj Hm (conj Ht (conj Hmpp (conj H39 _))))). rewrite Hmi. exact H6.
  Qed.

  Theorem Inv_CSRRW_ro (st: sstate) (s: MPrivMachine) (csr: mword 12) (c: Z) (rs1 rd: regidx) (w: mword 32) :
    Inv st (mpcsrs s) -> rel st s -> uint csr = c -> uint (csrAccess csr) = 3 ->
    st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st1 s', run (execute_CSRReg csr rs1 rd CSRRW) st = Some (Illegal_Instruction tt, st)
      /\ run (handle_exception (ctx_illegal w)) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction (Csrrw (ridx rd) (ridx rs1) c))) s = OEarly s'
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ Inv (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    intros (H1 & H2 & H3 & H4 & H5 & H6) Hrel Hc Hacc Hcp Hmd.
    destruct (equiv_CSRRW_ro st s csr c rs1 rd w Hc Hacc Hrel H1 H2 H3 Hcp Hmd)
      as (st1 & s' & R1 & R2 & _ & E & Hr & Hcs & Hm & Ht & Hpv & Hmd' & Hmi & H39 & Hmpp).
    exists st1, s'. refine (conj R1 (conj R2 (conj E (conj Hr (conj _ (conj Hpv Hmd')))))).
    refine (conj Hcs (conj Hm (conj Ht (conj Hmpp (conj H39 _))))). rewrite Hmi. exact H6.
  Qed.
End Traps.
