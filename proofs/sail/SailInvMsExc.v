(** * Conservation de [InvM] par l'entrée dans une exception quelconque

    [InvM_exception] : pour tout contexte d'exception [ctx] de Sail (accès mémoire, fetch, désalignement…) dont le code de
    cause [code] est inférieur à 2^31, et tout état [s'] de la spécification obtenu par [pmp_fault_final] (mêmes champs que
    [trap_final] après [raised_regs], [mtval] = [tv] quelconque), l'entrée par [handle_exception ctx] conserve [InvM].
    [mtval] n'est pas dans [csr_tblN] : sa valeur côté Sail et côté spécification n'intervient pas.

    Hypothèses nommées : le contexte [ctx] est celui que la fonction [step] de Sail (absente de la sortie Rocq) passe à
    [handle_exception] ; [s'] est l'état final de la spécification pour l'instruction fautive. *)

Set Default Timeout 900.
From Stdlib Require Import ZArith Lia List Bool.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute
  riscv.Spec.ExecuteCSR riscv.Spec.CSR riscv.Spec.CSRField riscv.Spec.CSRGetSet.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailBytes Aizelin.Sail.SailBitsZ Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrSpec
  Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailMret Aizelin.Sail.SailMretBits Aizelin.Sail.SailMretEq Aizelin.Sail.SailTrap
  Aizelin.Sail.SailDecode Aizelin.Sail.SailMretSpec Aizelin.Sail.SailTrapSpec Aizelin.Sail.SailTrapEq Aizelin.Sail.SailIllegalSpec
  Aizelin.Sail.SailIllegalEq Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailCsrMstatus Aizelin.Sail.SailInvMs
  Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailJump Aizelin.Sail.SailDecodeBridge Aizelin.Sail.SailCsrPmp Aizelin.Sail.SailIllegalSail Aizelin.Sail.SailEquivJump Aizelin.Sail.SailCsrInst.
Import Defs.
Local Open Scope Z_scope.

Section Exc.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation rel := (@rel Mem Registers).
  Local Notation spc := (@spc Mem Registers).
  Local Notation snpc := (@snpc Mem Registers).
  Local Notation sregs := (@sregs Mem Registers).

  (** État final de la spécification pour une exception de code [code] et de [mtval] égal à [tv]. *)
  Definition exc_final (s s': MPrivMachine) (code tv: Z) : Prop :=
    mpcsrs s' = pmp_fault_final (mpmode s) (regToZ_unsigned (spc s)) tv code (mpcsrs s)
    /\ mpmode s' = Spec.Machine.Machine
    /\ spc s' = ZToReg (r_mtvb (mpcsrs s) * 4) /\ snpc s' = Zmod.add (ZToReg (r_mtvb (mpcsrs s) * 4)) 4 /\ sregs s' = sregs s.

  (** Les entrées de [csr_tblN] ne lisent pas [mtval]. *)
  Lemma tblN_set_mtval (st: sstate) (cs: PrivRegs) (v: Z) : csr_rel csr_tblN st cs -> csr_rel csr_tblN st (set_mtval cs v).
  Proof.
    intros H e He. specialize (H e He). cbn [csr_tblN In] in He.
    repeat (destruct He as [<-|He]); try contradiction; exact H.
  Qed.

  Lemma set_mtval_pmp_fault (md: PrivMode) (pc tv code: Z) (cs: PrivRegs) :
    pmp_fault_final md pc tv code cs = set_mtval (trap_final md (raised_regs code pc cs)) tv.
  Proof. reflexivity. Qed.

  Theorem trap_core_G (st st1: sstate) (s s': MPrivMachine) (p: Privilege) (code: Z) :
    rel st s -> csr_rel csr_tblN st (mpcsrs s) -> mst_rel st (mpcsrs s) -> mtv_rel st (mpcsrs s) ->
    (p = Machine \/ p = User) -> st cur_privilege = p -> mpmode s = pmode_of p ->
    trap_result s s' code ->
    st1 mstatus = trap_ms (st mstatus) p -> uint (st1 mcause) = code -> 
    st1 mepc = st PC -> st1 cur_privilege = Machine ->
    st1 nextPC = concat_vec (_get_Mtvec_Base (st mtvec)) (('b"00") : mword 2) ->
    frame_trap st st1 ->
    let st2 := supd st1 PC (st1 nextPC) in
    rel st2 s' /\ csr_rel csr_tblN st2 (mpcsrs s') /\ mst_rel st2 (mpcsrs s') /\ mtv_rel st2 (mpcsrs s')
    /\ st2 cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine /\ st2 misa = st misa
    /\ tb (st2 mstatus) 39 = false /\ (r_mpp (mpcsrs s') = 0 \/ r_mpp (mpcsrs s') = 3).
  Proof.
    intros Hrel Hcsr Hmst Hmtv Hp Hcp Hmd Htr M1 C1 E1 P1 T1 F1 st2.
    destruct Htr as (Hcs & Hm' & Hpc' & Hnpc' & Hreg).
    destruct (trap_fields (mpmode s) code (regToZ_unsigned (spc s)) (mpcsrs s)) as
      (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16).
    rewrite <- Hcs in G1, G2, G3, G4, G5, G6, G7, G8, G9, G10, G11, G12, G13, G14, G15, G16.
    assert (Hf2 : frame_trap st st2).
    { intros r H1 H2 H3 H4 H5 H6 H7 H8 H9. unfold st2. rewrite supd_other by (apply not_eq_sym; exact H9). apply F1; assumption. }
    assert (Hxr : forall i, 1 <= i < 32 -> st2 (R_bitvector_32 (xreg i)) = st (R_bitvector_32 (xreg i))).
    { intros i Hi. apply Hf2; try discriminate; intro E; injection E as E;
        first [ exact (xreg_ne_named i mcause Hi ltac:(tauto) E) | exact (xreg_ne_named i mtval Hi ltac:(tauto) E)
              | exact (xreg_ne_named i mtval2 Hi ltac:(tauto) E) | exact (xreg_ne_named i mtinst Hi ltac:(tauto) E)
              | exact (xreg_ne_named i mepc Hi ltac:(tauto) E) | exact (xreg_ne_named i nextPC Hi ltac:(tauto) E)
              | exact (xreg_ne_named i PC Hi ltac:(tauto) E) ]. }
    destruct Hrel as [Hr Hpcr].
    assert (HtvecU : uint (concat_vec (_get_Mtvec_Base (st mtvec)) (('b"00") : mword 2) : mword 32) = 4 * r_mtvb (mpcsrs s)).
    { destruct Hmtv as [H1 H2]. exact (tvec_val (st mtvec) _ H1 H2). }
    assert (Hst2mstatus : st2 mstatus = trap_ms (st mstatus) p).
    { unfold st2. rewrite supd_other by discriminate. exact M1. }
    destruct (trap_ms_bits (st mstatus) p Hp) as (B3 & B7 & B11 & B12 & B17 & B39).
    destruct Hmst as (Mm3 & Mm7 & Mmpp & Mm17).
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
    - (* rel *)
      split.
      + intros i Hi. rewrite (Hxr i Hi). rewrite (Hr i Hi). unfold sgetr. rewrite Hreg. reflexivity.
      + unfold st2. rewrite supd_same. rewrite T1. rewrite Hpc'. apply to_mw_ext. rewrite HtvecU.
        change (ZToReg (r_mtvb (mpcsrs s) * 4)) with (Zmod.of_Z (2 ^ 32) (r_mtvb (mpcsrs s) * 4)).
        rewrite Zmod.unsigned_of_Z. destruct Hmtv as [H1 H2]. rewrite Z.mod_small; lia.
    - (* csr_rel *)
      refine (csr_rel_trap_N st st2 (mpcsrs s) (mpcsrs s') Hf2 Hcsr G1 G11 G12 G13 G14 G15 _ _).
      + rewrite G2. unfold st2. rewrite supd_other by discriminate. rewrite E1. rewrite uint_apc. rewrite Hpcr, uint_to_mw. reflexivity.
      + rewrite G7, G6. unfold st2. rewrite supd_other by discriminate. rewrite C1. rewrite Z.shiftl_0_l, Z.lor_0_l. reflexivity.
    - (* mst_rel *)
      unfold mst_rel. rewrite Hst2mstatus.
      refine (conj _ (conj _ (conj _ _))).
      + rewrite B3, G8. reflexivity.
      + rewrite B7, G9. exact Mm3.
      + rewrite B11, B12, G10, Hmd. destruct Hp as [H|H]; subst p; vm_compute; reflexivity.
      + rewrite B17, G16. exact Mm17.
    - (* mtv_rel *)
      unfold mtv_rel. rewrite G4. destruct Hmtv as [H1 H2]. split; [|exact H2].
      rewrite (Hf2 (R_bitvector_32 mtvec)) by discriminate. exact H1.
    - unfold st2. rewrite supd_other by discriminate. exact P1.
    - exact Hm'.
    - rewrite (Hf2 (R_bitvector_32 misa)) by discriminate. reflexivity.
    - rewrite Hst2mstatus. exact B39.
    - rewrite G10, Hmd. destruct Hp as [H|H]; subst p; vm_compute; [right|left]; reflexivity.
  Qed.


  Theorem InvM_exception (st: sstate) (s s': MPrivMachine) (p: Privilege) (ctx: ExceptionContext) (code tv: Z) :
    InvM st (mpcsrs s) -> rel st s -> (p = Machine \/ p = User) -> st cur_privilege = p -> mpmode s = pmode_of p ->
    generate_trap_event (Exception ctx) = returnM tt -> xtval_is_gva ctx = false ->
    ExceptionContext_excinfo2 ctx = None -> ExceptionContext_excinst ctx = None ->
    uint (zero_extend' (32 - 1) (exceptionType_bits_forwards (ExceptionContext_trap ctx)) : mword (32 - 1)) = code ->
    0 <= code < 2 ^ 31 -> exc_final s s' code tv ->
    exists st1, run (handle_exception ctx) st = Some (tt, st1)
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    intros Hi Hrel Hp Hcp Hmd Hgen Hgva Hi2 Hinst Hcode Hc31 Hexc.
    destruct Hi as (Hinv & Hcl & Mtw). pose proof Hinv as (H1 & H2 & H3 & _).
    destruct (run_handle_exception ctx (xtval_exception_value (ExceptionContext_trap ctx) (ExceptionContext_excinfo ctx))
                Hgen eq_refl Hgva Hi2 Hinst st p Hp Hcp (mtv_dir st _ H3)) as (st1 & R1 & M1 & C1 & V1 & E1 & P1 & T1 & F1).
    assert (HC : uint (st1 mcause) = code) by (rewrite C1; apply trap_mcause_val; assumption).
    destruct Hexc as (Hcs & Hm' & Hpc' & Hnpc' & Hreg).
    set (s'' := mkMPrivMachine (mpbase s') (trap_final (mpmode s) (raised_regs code (regToZ_unsigned (spc s)) (mpcsrs s))) (mpmode s')).
    assert (Tr : trap_result s s'' code).
    { unfold trap_result, s''. cbn [mpcsrs mpmode]. refine (conj eq_refl (conj Hm' _)). exact (conj Hpc' (conj Hnpc' Hreg)). }
    assert (Hs' : mpcsrs s' = set_mtval (mpcsrs s'') tv) by (unfold s''; cbn [mpcsrs]; rewrite Hcs; reflexivity).
    destruct (trap_core_G st st1 s s'' p code Hrel H1 H2 H3 Hp Hcp Hmd Tr M1 HC E1 P1 T1
                (fun r a b c d e f g h _ => F1 r a b c d e f g h)) as (Hr & Hcn & Hm & Hmtv & Hpv & Hmd' & Hmi & H39 & Hmpp).
    exists st1. refine (conj R1 _).
    assert (Hrel' : rel (supd st1 PC (st1 nextPC)) s').
    { destruct Hr as [Hr1 Hr2]. split; [exact Hr1 | exact Hr2]. }
    refine (conj Hrel' (conj _ (conj Hpv Hm'))).
    assert (Hinv' : Inv (supd st1 PC (st1 nextPC)) (mpcsrs s')).
    { rewrite Hs'. unfold Inv. refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
      - exact (tblN_set_mtval _ _ _ Hcn).
      - exact Hm.
      - exact Hmtv.
      - cbn [mpcsrs]. exact Hmpp.
      - exact H39.
      - rewrite Hmi. destruct Hinv as (_ & _ & _ & _ & _ & H6). exact H6. }
    refine (conj Hinv' _).
    destruct (invM_trap st st1 (supd st1 PC (st1 nextPC)) s s'' p code 0 Hp Hcl Mtw M1 (supd_other st1 PC (st1 nextPC) mstatus ltac:(discriminate)) Tr) as (C & T).
    refine (conj C _). rewrite Hs'. exact T.
  Qed.

  (** Les fautes d'accès : chargement (5), rangement ou AMO (7) par [mem_exception_context], fetch (1) par
      [make_instr_exception_context]. *)
  Lemma ctx_mem_ok (e: ExceptionType) (excinfo: mword 32) (ai: AccessInfo) :
    (e = E_Load_Access_Fault tt \/ e = E_SAMO_Access_Fault tt) -> access_is_gva ai = false ->
    let ctx := mem_exception_context e excinfo ai in
    generate_trap_event (Exception ctx) = returnM tt /\ xtval_is_gva ctx = false
    /\ ExceptionContext_excinfo2 ctx = None /\ ExceptionContext_excinst ctx = None.
  Proof.
    intros He Hg ctx. unfold ctx, mem_exception_context, make_exception_context. rewrite Hg.
    destruct He as [H|H]; rewrite H; repeat split; reflexivity.
  Qed.

  Lemma ctx_fetch_ok (excinfo: mword 32) :
    let ctx := make_instr_exception_context (E_Fetch_Access_Fault tt) excinfo in
    generate_trap_event (Exception ctx) = returnM tt /\ xtval_is_gva ctx = false
    /\ ExceptionContext_excinfo2 ctx = None /\ ExceptionContext_excinst ctx = None.
  Proof. intros ctx. repeat split; reflexivity. Qed.

  Theorem InvM_load_fault (st: sstate) (s s': MPrivMachine) (p: Privilege) (excinfo: mword 32) (ai: AccessInfo) (tv: Z) :
    InvM st (mpcsrs s) -> rel st s -> (p = Machine \/ p = User) -> st cur_privilege = p -> mpmode s = pmode_of p ->
    access_is_gva ai = false -> exc_final s s' 5 tv ->
    exists st1, run (handle_exception (mem_exception_context (E_Load_Access_Fault tt) excinfo ai)) st = Some (tt, st1)
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    intros Hi Hrel Hp Hcp Hmd Hg Hex.
    destruct (ctx_mem_ok (E_Load_Access_Fault tt) excinfo ai (or_introl eq_refl) Hg) as (A & B & C & D).
    exact (InvM_exception st s s' p _ 5 tv Hi Hrel Hp Hcp Hmd A B C D ltac:(vm_compute; reflexivity) ltac:(change (2 ^ 31) with 2147483648; lia) Hex).
  Qed.

  Theorem InvM_store_fault (st: sstate) (s s': MPrivMachine) (p: Privilege) (excinfo: mword 32) (ai: AccessInfo) (tv: Z) :
    InvM st (mpcsrs s) -> rel st s -> (p = Machine \/ p = User) -> st cur_privilege = p -> mpmode s = pmode_of p ->
    access_is_gva ai = false -> exc_final s s' 7 tv ->
    exists st1, run (handle_exception (mem_exception_context (E_SAMO_Access_Fault tt) excinfo ai)) st = Some (tt, st1)
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    intros Hi Hrel Hp Hcp Hmd Hg Hex.
    destruct (ctx_mem_ok (E_SAMO_Access_Fault tt) excinfo ai (or_intror eq_refl) Hg) as (A & B & C & D).
    exact (InvM_exception st s s' p _ 7 tv Hi Hrel Hp Hcp Hmd A B C D ltac:(vm_compute; reflexivity) ltac:(change (2 ^ 31) with 2147483648; lia) Hex).
  Qed.

  Theorem InvM_fetch_fault (st: sstate) (s s': MPrivMachine) (p: Privilege) (excinfo: mword 32) (tv: Z) :
    InvM st (mpcsrs s) -> rel st s -> (p = Machine \/ p = User) -> st cur_privilege = p -> mpmode s = pmode_of p ->
    exc_final s s' 1 tv ->
    exists st1, run (handle_exception (make_instr_exception_context (E_Fetch_Access_Fault tt) excinfo)) st = Some (tt, st1)
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    intros Hi Hrel Hp Hcp Hmd Hex.
    destruct (ctx_fetch_ok excinfo) as (A & B & C & D).
    exact (InvM_exception st s s' p _ 1 tv Hi Hrel Hp Hcp Hmd A B C D ltac:(vm_compute; reflexivity) ltac:(change (2 ^ 31) with 2147483648; lia) Hex).
  Qed.
End Exc.
