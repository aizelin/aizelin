(** * Conservation de [InvM] par les Zicsr sur les CSR de la table [csr_tblA] (hors [mtval])

    [inv_CSR_reg] et [inv_CSR_imm] reprennent les hypothèses de [equiv_CSR_reg] et [equiv_CSR_imm] ([SailEquivCsrGen]) et ajoutent
    [InvM st cs] aux hypothèses : l'état final de Sail est [csr_res], celui de la spécification est [spec_res] ; ils sont en
    relation ([rel]) et [InvM] se conserve.  [InvM] n'impose rien sur [mtval] : on relie la table [csr_tblN] à [csr_tblA] en
    posant [mtval := uint (st mtval)] dans les CSR de la spécification.  Hypothèses en plus : le CSR écrit n'est ni [mstatus],
    ni [mtvec], ni [misa], ni le privilège ([hFr]), son écriture côté spécification ne touche que ses champs ([hWf]) et commute
    avec [mtval] ([hMt]) ; sa lecture n'est pas [mtval] ([hGmt]).

    Axiomes : ceux de [SailEquivCsrGen] (extensionnalité fonctionnelle et fonctions du modèle [rv32d.*] mentionnées). *)

Set Default Timeout 900.
From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailBytes Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrSpec
  Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailCsrGen Aizelin.Sail.SailCsrSpecGen Aizelin.Sail.SailCsrBr Aizelin.Sail.SailEquivCsrGen
  Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailCsrInst Aizelin.Sail.SailMret Aizelin.Sail.SailMretBits Aizelin.Sail.SailMretEq Aizelin.Sail.SailTrap
  Aizelin.Sail.SailDecode Aizelin.Sail.SailTrapSpec Aizelin.Sail.SailTrapEq Aizelin.Sail.SailIllegalEq Aizelin.Sail.SailFrame
  Aizelin.Sail.SailInv Aizelin.Sail.SailCsrMstatus Aizelin.Sail.SailInvMs.
Import Defs.
Local Open Scope Z_scope.

(** Les entrées de [csr_tblN] ne lisent pas [mtval] dans la spécification. *)
Lemma tblN_snd_mt (e: csr_entry) (cs: PrivRegs) (x: Z) : In e csr_tblN -> snd e (set_mtval cs x) = snd e cs.
Proof.
  intros He. destruct cs. cbn [csr_tblN In] in He.
  repeat (destruct He as [<-|He]); try contradiction; reflexivity.
Qed.

Lemma csr_rel_A_of_N (st: sstate) (cs: PrivRegs) : csr_rel csr_tblN st cs -> csr_rel csr_tblA st (set_mtval cs (uint (st mtval))).
Proof.
  intros H e He. cbn [csr_tblA In] in He.
  destruct He as [<-|[<-|[<-|[<-|He]]]].
  - rewrite tblN_snd_mt by (cbn [csr_tblN In]; auto). exact (H e_mscratch (or_introl eq_refl)).
  - cbn. destruct cs. reflexivity.
  - rewrite tblN_snd_mt by (cbn [csr_tblN In]; auto). exact (H e_mepc (or_intror (or_introl eq_refl))).
  - rewrite tblN_snd_mt by (cbn [csr_tblN In]; auto). exact (H e_mcause (or_intror (or_intror (or_introl eq_refl)))).
  - assert (HN : In e csr_tblN) by (cbn [csr_tblN In]; destruct He as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]; auto 20).
    rewrite tblN_snd_mt by exact HN. exact (H e HN).
Qed.

Lemma csr_rel_N_of_A_mt (st: sstate) (cs: PrivRegs) (x: Z) : csr_rel csr_tblA st (set_mtval cs x) -> csr_rel csr_tblN st cs.
Proof.
  intros H e He. rewrite <- (tblN_snd_mt e cs x He). apply H.
  cbn [csr_tblN In] in He. cbn [csr_tblA In].
  repeat (destruct He as [<-|He]; [auto 30|]); contradiction.
Qed.

Section Gen.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Variable rdv : sstate -> mword 32.
  Variable wst : sstate -> mword 32 -> sstate.
  Variable g : PrivRegs -> Z.
  Variable wr : PrivRegs -> Z -> PrivRegs.
  Variable okw : sstate -> mword 32 -> Prop.
  Hypothesis hR : forall st cs, csr_rel csr_tblA st cs -> uint (rdv st) = g cs.
  Hypothesis hW : forall st cs v, csr_rel csr_tblA st cs -> okw st v -> csr_rel csr_tblA (wst st v) (wr cs (uint v)).
  Hypothesis hWx : forall st v, (forall i, 1 <= i < 32 -> wst st v (R_bitvector_32 (xreg i)) = st (R_bitvector_32 (xreg i)))
                                /\ wst st v PC = st PC.
  Hypothesis hTbl : forall e, In e csr_tblA -> forall (st: sstate) n v, 0 <= n < 32 -> fst e (sset st n v) = fst e st.
  Hypothesis hFr : forall st v, wst st v mstatus = st mstatus /\ wst st v mtvec = st mtvec /\ wst st v misa = st misa
                                /\ wst st v cur_privilege = st cur_privilege.
  Hypothesis hWf : forall cs u, r_mie (wr cs u) = r_mie cs /\ r_mpie (wr cs u) = r_mpie cs /\ r_mpp (wr cs u) = r_mpp cs
                                /\ r_mprv (wr cs u) = r_mprv cs /\ r_tw (wr cs u) = r_tw cs /\ r_mtvb (wr cs u) = r_mtvb cs.
  Hypothesis hMt : forall cs x u, wr (set_mtval cs x) u = set_mtval (wr cs u) x.
  Hypothesis hGmt : forall cs x, g (set_mtval cs x) = g cs.

  Lemma csr_res_prot_g (op: csrop) (v: mword 32) (rd: regidx) (isz: bool) (st: sstate) (r: register) :
    prot r -> (forall st v, wst st v r = st r) -> csr_res rdv wst op v rd isz st r = st r.
  Proof.
    intros Hp Hw. unfold csr_res. destruct op.
    - rewrite (prot_same_sset _ _ _ r Hp). apply Hw.
    - destruct isz; rewrite (prot_same_sset _ _ _ r Hp); [reflexivity | apply Hw].
    - destruct isz; rewrite (prot_same_sset _ _ _ r Hp); [reflexivity | apply Hw].
  Qed.

  Lemma spec_res_form (op: csrop) (xm: W) (isz: bool) (rd: Z) (s: MPrivMachine) :
    mpcsrs (spec_res g wr op xm isz rd s) = mpcsrs s \/ exists u, mpcsrs (spec_res g wr op xm isz rd s) = wr (mpcsrs s) u.
  Proof.
    destruct s as [b cs md]. destruct op; cbv [spec_res setS upd_regs]; cbn [mpcsrs].
    - destruct (Z.eqb rd 0); right; eexists; reflexivity.
    - destruct isz; cbn [negb]; [left; reflexivity | right; eexists; reflexivity].
    - destruct isz; cbn [negb]; [left; reflexivity | right; eexists; reflexivity].
  Qed.

  Lemma spec_res_mt (op: csrop) (xm: W) (isz: bool) (rd: Z) (b: MetricRiscvMachine) (cs: PrivRegs) (md: Spec.Machine.PrivMode) (x: Z) :
    spec_res g wr op xm isz rd (mkMPrivMachine b (set_mtval cs x) md)
    = mkMPrivMachine (mpbase (spec_res g wr op xm isz rd (mkMPrivMachine b cs md)))
        (set_mtval (mpcsrs (spec_res g wr op xm isz rd (mkMPrivMachine b cs md))) x)
        (mpmode (spec_res g wr op xm isz rd (mkMPrivMachine b cs md))).
  Proof.
    destruct op; cbv [spec_res setS upd_regs sregs]; cbn [mpbase mpcsrs mpmode].
    - destruct (Z.eqb rd 0); cbn [mpbase mpcsrs mpmode]; rewrite ?hGmt, ?hMt; reflexivity.
    - destruct isz; cbn [negb mpbase mpcsrs mpmode]; rewrite ?hGmt, ?hMt; reflexivity.
    - destruct isz; cbn [negb mpbase mpcsrs mpmode]; rewrite ?hGmt, ?hMt; reflexivity.
  Qed.

  Theorem inv_core (op: csrop) (xm: W) (isz: bool) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> rel st s -> (wr_needed op isz -> okw st (csr_nv op (rdv st) (to_mw xm))) ->
    rel (csr_res rdv wst op (to_mw xm) rd isz st) (spec_res g wr op xm isz (ridx rd) s)
    /\ InvM (csr_res rdv wst op (to_mw xm) rd isz st) (mpcsrs (spec_res g wr op xm isz (ridx rd) s))
    /\ csr_res rdv wst op (to_mw xm) rd isz st cur_privilege = st cur_privilege.
  Proof.
    intros HI Hrel Hok.
    destruct HI as ((H1 & H2 & H3 & H4 & H5 & H6) & H7 & H8).
    destruct s as [b cs md]. cbn [mpcsrs] in *.
    set (x := uint (st mtval)).
    pose proof (csr_rel_A_of_N st cs H1) as Hc0.
    destruct (core csr_tblA rdv wst g wr okw hR hW hWx hTbl st (mkMPrivMachine b (set_mtval cs x) md) op xm isz rd Hrel Hc0 Hok) as [R C].
    rewrite (spec_res_mt op xm isz (ridx rd) b cs md x) in R, C.
    cbn [mpcsrs mpbase mpmode] in C.
    set (st' := csr_res rdv wst op (to_mw xm) rd isz st) in *.
    set (s' := spec_res g wr op xm isz (ridx rd) (mkMPrivMachine b cs md)) in *.
    pose proof (csr_rel_N_of_A_mt st' (mpcsrs s') x C) as CN.
    assert (Fm : st' mstatus = st mstatus) by (apply csr_res_prot_g; [exact prot_mstatus | intros st0 v; exact (proj1 (hFr st0 v))]).
    assert (Fv : st' mtvec = st mtvec) by (apply csr_res_prot_g; [exact prot_mtvec | intros st0 v; exact (proj1 (proj2 (hFr st0 v)))]).
    assert (Fi : st' misa = st misa) by (apply csr_res_prot_g; [exact prot_misa | intros st0 v; exact (proj1 (proj2 (proj2 (hFr st0 v))))]).
    assert (Fp : st' cur_privilege = st cur_privilege) by (apply csr_res_prot_g; [exact prot_priv | intros st0 v; exact (proj2 (proj2 (proj2 (hFr st0 v))))]).
    assert (Hf : r_mie (mpcsrs s') = r_mie cs /\ r_mpie (mpcsrs s') = r_mpie cs /\ r_mpp (mpcsrs s') = r_mpp cs
                 /\ r_mprv (mpcsrs s') = r_mprv cs /\ r_tw (mpcsrs s') = r_tw cs /\ r_mtvb (mpcsrs s') = r_mtvb cs).
    { destruct (spec_res_form op xm isz (ridx rd) (mkMPrivMachine b cs md)) as [E|[u E]]; cbn [mpcsrs] in E; fold s' in E.
      - rewrite E. repeat split; reflexivity.
      - rewrite E. exact (hWf cs u). }
    destruct Hf as (E1 & E2 & E3 & E4 & E5 & E6).
    refine (conj R (conj (conj (conj CN (conj _ (conj _ (conj _ (conj _ _))))) (conj _ _)) Fp)).    - unfold mst_rel in *. rewrite Fm, E1, E2, E3, E4. exact H2.
    - unfold mtv_rel in *. rewrite Fv, E6. exact H3.
    - rewrite E3. exact H4.
    - rewrite Fm. exact H5.
    - rewrite Fi. exact H6.
    - rewrite Fm. exact H7.
    - rewrite Fm, E5. exact H8.
  Qed.

  Variable c : mword 12.
  Variable wres : sstate -> mword 32 -> mword 32.
  Hypothesis hRead : forall st, run (read_CSR c) st = Some (rdv st, st).
  Hypothesis hWrite : forall st v, okw st v -> run (write_CSR c v) st = Some (Ok (wres st v), wst st v).
  Hypothesis hCheck : forall acc st, run (check_CSR_result c Machine acc) st = Some (CSR_Check_OK tt, st).
  Hypothesis hExt : forall acc, ext_check_CSR c Machine acc = true.
  Hypothesis hCbW : forall st v, run (csr_id_write_callback c v) st = Some (tt, st).
  Hypothesis hCbR : forall st v, run (csr_id_read_callback c v) st = Some (tt, st).
  Hypothesis hn344 : eq_vec c (Ox"344") = false.
  Hypothesis hn144 : eq_vec c (Ox"144") = false.
  Variable cnum : Z.
  Variable X : Spec.CSR.CSR.
  Hypothesis hX : Spec.CSR.lookupCSR cnum = X.
  Hypothesis hGet : forall s : MPrivMachine, exec_free (CSRGetSet.getCSR X) s = ONormal (g s.(mpcsrs)) s.
  Hypothesis hSet : forall (v: Z) (s : MPrivMachine),
    exec_free (CSRGetSet.setCSR X v) s = ONormal tt (mkMPrivMachine s.(mpbase) (wr s.(mpcsrs) v) s.(mpmode)).
  Hypothesis hPerm : forall b, orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice cnum 8 10)))
    (andb (Z.eqb (bitSlice cnum 10 12) 3) b)) (negb (ExecuteCSR.csr_exists cnum)) = false.

  Theorem inv_CSR_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st s.(mpcsrs) -> rel st s -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (generic_eq rs1 zreg) -> okw st (csr_nv op (rdv st) (sget st (ridx rs1)))) ->
    exists st' s', run (execute_CSRReg c rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) cnum))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' s'.(mpcsrs) /\ st' cur_privilege = Machine.
  Proof.
    intros HI Hrel Hpriv Hmode Hok.
    rewrite (run_CSRReg_gen c rdv wres wst okw hRead hWrite hCheck hExt hCbW hCbR hn344 hn144 rs1 rd op st Hpriv Hok).
    pose proof (sget_rel st s Hrel _ (ridx_range rs1)) as G1.
    change (sgetr s (ridx rs1)) with (MinimalMMIO.getReg (sregs s) (ridx rs1)) in G1.
    rewrite G1, (gz_regidx rs1).
    rewrite G1, (gz_regidx rs1) in Hok.
    destruct (inv_core op (MinimalMMIO.getReg (sregs s) (ridx rs1)) (Z.eqb (ridx rs1) 0) rd st s HI Hrel Hok) as (R & I & P).
    eexists. eexists. split; [reflexivity|]. split; [|exact (conj R (conj I (eq_trans P Hpriv)))].
    destruct op; cbv [csr_ci_reg].
    - rewrite (gen_Csrrw cnum X g wr hX hGet hSet hPerm (ridx rd) (ridx rs1) s Hmode). reflexivity.
    - rewrite (gen_Csrrs cnum X g wr hX hGet hSet hPerm (ridx rd) (ridx rs1) s Hmode). reflexivity.
    - rewrite (gen_Csrrc cnum X g wr hX hGet hSet hPerm (ridx rd) (ridx rs1) s Hmode). reflexivity.
  Qed.

  Theorem inv_CSR_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st s.(mpcsrs) -> rel st s -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (eq_vec imm (zeros' 5)) -> okw st (csr_nv op (rdv st) (zero_extend' 32 imm))) ->
    exists st' s', run (execute_CSRImm c imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) cnum))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' s'.(mpcsrs) /\ st' cur_privilege = Machine.
  Proof.
    intros HI Hrel Hpriv Hmode Hok.
    rewrite (run_CSRImm_gen c rdv wres wst okw hRead hWrite hCheck hExt hCbW hCbR hn344 hn144 imm rd op st Hpriv Hok).
    rewrite zext5, gz_imm. rewrite zext5, gz_imm in Hok.
    destruct (inv_core op (Zmod.of_Z (2 ^ 32) (uint imm) : W) (Z.eqb (uint imm) 0) rd st s HI Hrel Hok) as (R & I & P).
    eexists. eexists. split; [reflexivity|]. split; [|exact (conj R (conj I (eq_trans P Hpriv)))].
    destruct op; cbv [csr_ci_imm].
    - rewrite (gen_Csrrwi cnum X g wr hX hGet hSet hPerm (ridx rd) (uint imm) s Hmode). reflexivity.
    - rewrite (gen_Csrrsi cnum X g wr hX hGet hSet hPerm (ridx rd) (uint imm) s Hmode). reflexivity.
    - rewrite (gen_Csrrci cnum X g wr hX hGet hSet hPerm (ridx rd) (uint imm) s Hmode). reflexivity.
  Qed.

  (** Cadre pour le pas complet : le Zicsr ne touche ni [PC], ni [nextPC], ni [minstret], ni [minstret_increment] côté Sail, ni le pc, le pc suivant, le mode, la mémoire
      et les adresses exécutables côté spécification.  Hypothèse en plus : l'écriture du CSR ne touche pas [nextPC], [minstret], [minstret_increment] ([hNx]). *)
  Hypothesis hNx : forall st v, wst st v nextPC = st nextPC /\ wst st v minstret = st minstret /\ wst st v minstret_increment = st minstret_increment.

  Lemma fr_not_xreg (r: register) : (r = nextPC \/ r = minstret \/ r = minstret_increment) -> forall i, r <> R_bitvector_32 (xreg i).
  Proof.
    intros H i E. unfold xreg in E. repeat (match goal with H0: context [if ?c then _ else _] |- _ => destruct c end);
      destruct H as [H|[H|H]]; rewrite H in E; discriminate E.
  Qed.

  Lemma xreg_neq_PC (i: Z) : 1 <= i < 32 -> R_bitvector_32 (xreg i) <> PC.
  Proof.
    intros Hi. unfold xreg.
    repeat match goal with |- context [if Z.eqb i ?k then _ else _] => destruct (Z.eqb_spec i k) end;
      first [ discriminate | (exfalso; lia) | idtac ].
  Qed.

  Lemma fr_not_xreg_PC (i: Z) : 1 <= i < 32 -> R_bitvector_32 PC <> R_bitvector_32 (xreg i).
  Proof. intros Hi E. exact (xreg_neq_PC i Hi (eq_sym E)). Qed.

  Lemma sset_fr (st: sstate) (n: Z) (v: mword 32) (r: register) : 0 <= n < 32 -> (forall i, 1 <= i < 32 -> r <> R_bitvector_32 (xreg i)) -> sset st n v r = st r.
  Proof.
    intros Hn H. unfold sset. destruct (Z.eqb n 0) eqn:E0; [reflexivity|]. apply supd_other. apply not_eq_sym. apply H. apply Z.eqb_neq in E0. lia.
  Qed.

  Lemma csr_res_fr (op: csrop) (v: mword 32) (rd: regidx) (isz: bool) (st: sstate) (r: register) :
    (forall i, 1 <= i < 32 -> r <> R_bitvector_32 (xreg i)) -> (forall st v, wst st v r = st r) -> csr_res rdv wst op v rd isz st r = st r.
  Proof.
    intros Hx Hw. pose proof (ridx_range rd) as Hn. unfold csr_res. destruct op.
    - rewrite (sset_fr _ _ _ r Hn Hx). apply Hw.
    - destruct isz; rewrite (sset_fr _ _ _ r Hn Hx); [reflexivity | apply Hw].
    - destruct isz; rewrite (sset_fr _ _ _ r Hn Hx); [reflexivity | apply Hw].
  Qed.

  Lemma spec_res_fr (op: csrop) (xm: W) (isz: bool) (rd: Z) (s: MPrivMachine) :
    spc (spec_res g wr op xm isz rd s) = spc s /\ snpc (spec_res g wr op xm isz rd s) = snpc s /\ mpmode (spec_res g wr op xm isz rd s) = mpmode s
    /\ getMem (MetricRiscvMachine.getMachine (mpbase (spec_res g wr op xm isz rd s))) = getMem (MetricRiscvMachine.getMachine (mpbase s))
    /\ getXAddrs (MetricRiscvMachine.getMachine (mpbase (spec_res g wr op xm isz rd s))) = getXAddrs (MetricRiscvMachine.getMachine (mpbase s)).
  Proof.
    destruct s as [[m met] cs md]. destruct m. destruct op; cbv [spec_res setS upd_regs spc snpc sregs]; cbn [mpbase mpcsrs mpmode];
      try destruct (Z.eqb rd 0); try destruct isz; cbn [negb mpbase mpcsrs mpmode]; repeat split; reflexivity.
  Qed.

  Theorem inv_CSR_reg_fr (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st s.(mpcsrs) -> rel st s -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (generic_eq rs1 zreg) -> okw st (csr_nv op (rdv st) (sget st (ridx rs1)))) ->
    exists st' s', run (execute_CSRReg c rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) cnum))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' s'.(mpcsrs) /\ st' cur_privilege = Machine
      /\ st' PC = st PC /\ st' nextPC = st nextPC /\ st' minstret = st minstret /\ st' minstret_increment = st minstret_increment
      /\ spc s' = spc s /\ snpc s' = snpc s /\ mpmode s' = mpmode s
      /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase s))
      /\ getXAddrs (MetricRiscvMachine.getMachine (mpbase s')) = getXAddrs (MetricRiscvMachine.getMachine (mpbase s)).
  Proof.
    intros HI Hrel Hpriv Hmode Hok.
    rewrite (run_CSRReg_gen c rdv wres wst okw hRead hWrite hCheck hExt hCbW hCbR hn344 hn144 rs1 rd op st Hpriv Hok).
    pose proof (sget_rel st s Hrel _ (ridx_range rs1)) as G1.
    change (sgetr s (ridx rs1)) with (MinimalMMIO.getReg (sregs s) (ridx rs1)) in G1.
    rewrite G1, (gz_regidx rs1).
    rewrite G1, (gz_regidx rs1) in Hok.
    destruct (inv_core op (MinimalMMIO.getReg (sregs s) (ridx rs1)) (Z.eqb (ridx rs1) 0) rd st s HI Hrel Hok) as (R & I & P).
    eexists. eexists. split; [reflexivity|]. split.
    2: { refine (conj R (conj I (conj (eq_trans P Hpriv) _))).
         pose proof (spec_res_fr op (MinimalMMIO.getReg (sregs s) (ridx rs1)) (Z.eqb (ridx rs1) 0) (ridx rd) s) as SF.
         refine (conj _ (conj _ (conj _ (conj _ SF)))).
         - apply csr_res_fr; [exact fr_not_xreg_PC | intros; exact (proj2 (hWx _ _))].
         - apply csr_res_fr; [intros i _; apply fr_not_xreg; left; reflexivity | intros; exact (proj1 (hNx _ _))].
         - apply csr_res_fr; [intros i _; apply fr_not_xreg; right; left; reflexivity | intros; exact (proj1 (proj2 (hNx _ _)))].
         - apply csr_res_fr; [intros i _; apply fr_not_xreg; right; right; reflexivity | intros; exact (proj2 (proj2 (hNx _ _)))]. }
    destruct op; cbv [csr_ci_reg].
    - rewrite (gen_Csrrw cnum X g wr hX hGet hSet hPerm (ridx rd) (ridx rs1) s Hmode). reflexivity.
    - rewrite (gen_Csrrs cnum X g wr hX hGet hSet hPerm (ridx rd) (ridx rs1) s Hmode). reflexivity.
    - rewrite (gen_Csrrc cnum X g wr hX hGet hSet hPerm (ridx rd) (ridx rs1) s Hmode). reflexivity.
  Qed.

  Theorem inv_CSR_imm_fr (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st s.(mpcsrs) -> rel st s -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (eq_vec imm (zeros' 5)) -> okw st (csr_nv op (rdv st) (zero_extend' 32 imm))) ->
    exists st' s', run (execute_CSRImm c imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) cnum))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' s'.(mpcsrs) /\ st' cur_privilege = Machine
      /\ st' PC = st PC /\ st' nextPC = st nextPC /\ st' minstret = st minstret /\ st' minstret_increment = st minstret_increment
      /\ spc s' = spc s /\ snpc s' = snpc s /\ mpmode s' = mpmode s
      /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase s))
      /\ getXAddrs (MetricRiscvMachine.getMachine (mpbase s')) = getXAddrs (MetricRiscvMachine.getMachine (mpbase s)).
  Proof.
    intros HI Hrel Hpriv Hmode Hok.
    rewrite (run_CSRImm_gen c rdv wres wst okw hRead hWrite hCheck hExt hCbW hCbR hn344 hn144 imm rd op st Hpriv Hok).
    rewrite zext5, gz_imm. rewrite zext5, gz_imm in Hok.
    destruct (inv_core op (Zmod.of_Z (2 ^ 32) (uint imm) : W) (Z.eqb (uint imm) 0) rd st s HI Hrel Hok) as (R & I & P).
    eexists. eexists. split; [reflexivity|]. split.
    2: { refine (conj R (conj I (conj (eq_trans P Hpriv) _))).
         pose proof (spec_res_fr op (Zmod.of_Z (2 ^ 32) (uint imm) : W) (Z.eqb (uint imm) 0) (ridx rd) s) as SF.
         refine (conj _ (conj _ (conj _ (conj _ SF)))).
         - apply csr_res_fr; [exact fr_not_xreg_PC | intros; exact (proj2 (hWx _ _))].
         - apply csr_res_fr; [intros i _; apply fr_not_xreg; left; reflexivity | intros; exact (proj1 (hNx _ _))].
         - apply csr_res_fr; [intros i _; apply fr_not_xreg; right; left; reflexivity | intros; exact (proj1 (proj2 (hNx _ _)))].
         - apply csr_res_fr; [intros i _; apply fr_not_xreg; right; right; reflexivity | intros; exact (proj2 (proj2 (hNx _ _)))]. }
    destruct op; cbv [csr_ci_imm].
    - rewrite (gen_Csrrwi cnum X g wr hX hGet hSet hPerm (ridx rd) (uint imm) s Hmode). reflexivity.
    - rewrite (gen_Csrrsi cnum X g wr hX hGet hSet hPerm (ridx rd) (uint imm) s Hmode). reflexivity.
    - rewrite (gen_Csrrci cnum X g wr hX hGet hSet hPerm (ridx rd) (uint imm) s Hmode). reflexivity.
  Qed.
End Gen.
