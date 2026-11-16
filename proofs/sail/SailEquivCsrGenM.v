(** * CSR : variante de [SailEquivCsrGen] où la lecture de la spécification peut dépasser 32 bits ([hR] modulo 2^32, cas de [mstatus] : [MXL] en bit 34) ; noms suffixés par M

    Version d'origine : équivalence Sail / spécification des six instructions, pour un CSR quelconque

    [equiv_CSR_regM] ([CSRRW], [CSRRS], [CSRRC]) et [equiv_CSR_immM] ([CSRRWI], [CSRRSI], [CSRRCI]) : pour un CSR dont
    les hypothèses de [SailCsrGen] (côté Sail) et de [SailCsrSpecGen] (côté spécification) sont établies, et dont
    les obligations de compatibilité sont démontrées :

    - [hR] : la lecture de Sail ([rdv]) égale celle de la spécification ([g]) quand [csr_rel] tient ;
    - [hW] : écrire [v] côté Sail ([wst]) et [uint v] côté spécification ([wr]) conserve [csr_rel] ;
    - [hWx] : l'écriture de Sail ne touche ni les registres entiers ni le pc ;
    - [hTbl] : aucune entrée de la table ne dépend des registres entiers.

    Les résultats ont [rel] et [csr_rel] conservées.  Restrictions : privilège Machine des deux côtés ; CSR en
    lecture et écriture, écriture sans erreur.

    Axiomes : [functional_extensionality_dep] et les fonctions du modèle que les calculs d'instances traversent. *)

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
  Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrSpec Aizelin.Sail.SailEquivCsr
  Aizelin.Sail.SailCsrGen Aizelin.Sail.SailCsrSpecGen Aizelin.Sail.SailCsrBr.
Import Defs.
Local Open Scope Z_scope.

Definition csr_ci_regM (op: csrop) (rd rs1 c: Z) : InstructionCSR :=
  match op with CSRRW => Csrrw rd rs1 c | CSRRS => Csrrs rd rs1 c | CSRRC => Csrrc rd rs1 c end.

Definition csr_ci_immM (op: csrop) (rd z c: Z) : InstructionCSR :=
  match op with CSRRW => Csrrwi rd z c | CSRRS => Csrrsi rd z c | CSRRC => Csrrci rd z c end.

Section Core.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Variable tbl : list csr_entry.
  Variable rdv : sstate -> mword 32.
  Variable wst : sstate -> mword 32 -> sstate.
  Variable g : PrivRegs -> Z.
  Variable wr : PrivRegs -> Z -> PrivRegs.
  Variable okw : sstate -> mword 32 -> Prop.
  Hypothesis hR : forall st cs, csr_rel tbl st cs -> uint (rdv st) = g cs mod 2 ^ 32.
  Hypothesis hW : forall st cs v, csr_rel tbl st cs -> okw st v -> csr_rel tbl (wst st v) (wr cs (uint v)).
  Hypothesis hWx : forall st v, (forall i, 1 <= i < 32 -> wst st v (R_bitvector_32 (xreg i)) = st (R_bitvector_32 (xreg i)))
                                /\ wst st v PC = st PC.
  Hypothesis hTbl : forall e, In e tbl -> forall (st: sstate) n v, 0 <= n < 32 -> fst e (sset st n v) = fst e st.

  Local Notation setS := (SailCsrSpecGen.setS wr).

  Definition spec_resM (op: csrop) (xm: W) (isz: bool) (rd: Z) (s: MPrivMachine) : MPrivMachine :=
    match op with
    | CSRRW => let s1 := setS s (regToZ_unsigned xm) in
               if Z.eqb rd 0 then s1 else upd_regs s1 rd (ZToReg (g s.(mpcsrs)))
    | CSRRS => let val := ZToReg (g s.(mpcsrs)) in
               let s1 := if negb isz then setS s (regToZ_unsigned (or val xm)) else s in upd_regs s1 rd val
    | CSRRC => let val := ZToReg (g s.(mpcsrs)) in
               let s1 := if negb isz then setS s (regToZ_unsigned (and val (lnot xm))) else s in upd_regs s1 rd val
    end.

  Lemma old_mwM (st: sstate) (cs: PrivRegs) : csr_rel tbl st cs -> rdv st = to_mw (ZToReg (g cs)).
  Proof.
    intros H. apply mw_ext. rewrite uint_to_mw, (hR _ _ H).
    change (ZToReg (g cs)) with (Zmod.of_Z (2 ^ 32) (g cs)).
    rewrite Zmod.unsigned_of_Z. reflexivity.
  Qed.

  Lemma writM (st: sstate) (s: MPrivMachine) (v: mword 32) (x: W) : rel st s -> csr_rel tbl st s.(mpcsrs) -> okw st v -> uint v = Zmod.unsigned x ->
    rel (wst st v) (setS s (Zmod.unsigned x)) /\ csr_rel tbl (wst st v) (mpcsrs (setS s (Zmod.unsigned x))).
  Proof.
    intros [Hr Hp] Hc Hokv Hu. split.
    - destruct (hWx st v) as [H1 H2]. unfold rel. split.
      + intros i Hi. rewrite (H1 i Hi). apply Hr. exact Hi.
      + rewrite H2. exact Hp.
    - cbn [mpcsrs SailCsrSpecGen.setS]. rewrite <- Hu. exact (hW _ _ v Hc Hokv).
  Qed.

  Lemma finM stA sA rd (w: mword 32) (y: W) : rel stA sA -> csr_rel tbl stA sA.(mpcsrs) -> w = to_mw y ->
    rel (sset stA (ridx rd) w) (upd_regs sA (ridx rd) y) /\ csr_rel tbl (sset stA (ridx rd) w) (mpcsrs (upd_regs sA (ridx rd) y)).
  Proof.
    intros Hrel Hc Hw. split.
    - apply rel_upd; [exact Hrel | apply ridx_range | exact Hw].
    - intros e He. cbn [mpcsrs upd_regs]. rewrite (hTbl e He _ _ _ (ridx_range rd)). apply Hc. exact He.
  Qed.

  Lemma coreM (st: sstate) (s: MPrivMachine) (op: csrop) (xm: W) (isz: bool) (rd: regidx) : rel st s -> csr_rel tbl st s.(mpcsrs) ->
    (wr_needed op isz -> okw st (csr_nv op (rdv st) (to_mw xm))) ->
    rel (csr_res rdv wst op (to_mw xm) rd isz st) (spec_resM op xm isz (ridx rd) s)
    /\ csr_rel tbl (csr_res rdv wst op (to_mw xm) rd isz st) (mpcsrs (spec_resM op xm isz (ridx rd) s)).
  Proof.
    intros Hrel Hc Hok.
    pose proof (old_mwM st _ Hc) as Hold.
    destruct op; cbv [csr_res spec_resM].
    - destruct (writM st s (to_mw xm) xm Hrel Hc (Hok I) (uint_to_mw xm)) as [R1 C1].
      destruct (Z.eqb_spec (ridx rd) 0) as [E0|E0].
      + assert (Hs : sset (wst st (to_mw xm)) (ridx rd) (rdv st) = wst st (to_mw xm)) by (unfold sset; rewrite E0; reflexivity).
        rewrite Hs. cbn. split; assumption.
      + exact (finM _ _ rd _ _ R1 C1 Hold).
    - destruct isz.
      + exact (finM st s rd _ _ Hrel Hc Hold).
      + cbn [negb]. rewrite Hold.
        assert (Hn : uint (csr_nv CSRRS (to_mw (ZToReg (g s.(mpcsrs)))) (to_mw xm)) = Zmod.unsigned (or (ZToReg (g s.(mpcsrs))) xm)).
        { cbv [csr_nv]. rewrite br_or. apply uint_to_mw. }
        pose proof (Hok eq_refl) as Hok2. rewrite Hold in Hok2.
        destruct (writM st s (csr_nv CSRRS (to_mw (ZToReg (g s.(mpcsrs)))) (to_mw xm)) (or (ZToReg (g s.(mpcsrs))) xm) Hrel Hc Hok2 Hn) as [R1 C1].
        rewrite <- Hold in *. rewrite Hold in R1, C1 |- *.
        exact (finM _ _ rd _ _ R1 C1 eq_refl).
    - destruct isz.
      + exact (finM st s rd _ _ Hrel Hc Hold).
      + cbn [negb]. rewrite Hold.
        assert (Hn : uint (csr_nv CSRRC (to_mw (ZToReg (g s.(mpcsrs)))) (to_mw xm)) = Zmod.unsigned (and (ZToReg (g s.(mpcsrs))) (lnot xm))).
        { cbv [csr_nv]. rewrite br_not, br_and. apply uint_to_mw. }
        pose proof (Hok eq_refl) as Hok2. rewrite Hold in Hok2.
        destruct (writM st s (csr_nv CSRRC (to_mw (ZToReg (g s.(mpcsrs)))) (to_mw xm)) (and (ZToReg (g s.(mpcsrs))) (lnot xm)) Hrel Hc Hok2 Hn) as [R1 C1].
        exact (finM _ _ rd _ _ R1 C1 eq_refl).
  Qed.

  (** Hypothèses côté Sail ([SailCsrGen]) et côté spécification ([SailCsrSpecGen]). *)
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

  Theorem equiv_CSR_regM (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel tbl st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (generic_eq rs1 zreg) -> okw st (csr_nv op (rdv st) (sget st (ridx rs1)))) ->
    exists st' s', run (execute_CSRReg c rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_regM op (ridx rd) (ridx rs1) cnum))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel tbl st' s'.(mpcsrs).
  Proof.
    intros Hrel Hc Hpriv Hmode Hok.
    rewrite (run_CSRReg_gen c rdv wres wst okw hRead hWrite hCheck hExt hCbW hCbR hn344 hn144 rs1 rd op st Hpriv Hok).
    pose proof (sget_rel st s Hrel _ (ridx_range rs1)) as G1.
    change (sgetr s (ridx rs1)) with (MinimalMMIO.getReg (sregs s) (ridx rs1)) in G1.
    rewrite G1, (gz_regidx rs1).
    rewrite G1, (gz_regidx rs1) in Hok.
    destruct (coreM st s op (MinimalMMIO.getReg (sregs s) (ridx rs1)) (Z.eqb (ridx rs1) 0) rd Hrel Hc Hok) as [R C].
    exists (csr_res rdv wst op (to_mw (MinimalMMIO.getReg (sregs s) (ridx rs1))) rd (Z.eqb (ridx rs1) 0) st),
           (spec_resM op (MinimalMMIO.getReg (sregs s) (ridx rs1)) (Z.eqb (ridx rs1) 0) (ridx rd) s).
    split; [reflexivity|]. split; [|exact (conj R C)].
    destruct op; cbv [csr_ci_regM].
    - rewrite (gen_Csrrw cnum X g wr hX hGet hSet hPerm (ridx rd) (ridx rs1) s Hmode). reflexivity.
    - rewrite (gen_Csrrs cnum X g wr hX hGet hSet hPerm (ridx rd) (ridx rs1) s Hmode). reflexivity.
    - rewrite (gen_Csrrc cnum X g wr hX hGet hSet hPerm (ridx rd) (ridx rs1) s Hmode). reflexivity.
  Qed.

  Theorem equiv_CSR_immM (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel tbl st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (eq_vec imm (zeros' 5)) -> okw st (csr_nv op (rdv st) (zero_extend' 32 imm))) ->
    exists st' s', run (execute_CSRImm c imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_immM op (ridx rd) (uint imm) cnum))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel tbl st' s'.(mpcsrs).
  Proof.
    intros Hrel Hc Hpriv Hmode Hok.
    rewrite (run_CSRImm_gen c rdv wres wst okw hRead hWrite hCheck hExt hCbW hCbR hn344 hn144 imm rd op st Hpriv Hok).
    rewrite zext5, gz_imm. rewrite zext5, gz_imm in Hok.
    destruct (coreM st s op (Zmod.of_Z (2 ^ 32) (uint imm) : W) (Z.eqb (uint imm) 0) rd Hrel Hc Hok) as [R C].
    exists (csr_res rdv wst op (to_mw (Zmod.of_Z (2 ^ 32) (uint imm))) rd (Z.eqb (uint imm) 0) st),
           (spec_resM op (Zmod.of_Z (2 ^ 32) (uint imm) : W) (Z.eqb (uint imm) 0) (ridx rd) s).
    split; [reflexivity|]. split; [|exact (conj R C)].
    destruct op; cbv [csr_ci_immM].
    - rewrite (gen_Csrrwi cnum X g wr hX hGet hSet hPerm (ridx rd) (uint imm) s Hmode). reflexivity.
    - rewrite (gen_Csrrsi cnum X g wr hX hGet hSet hPerm (ridx rd) (uint imm) s Hmode). reflexivity.
    - rewrite (gen_Csrrci cnum X g wr hX hGet hSet hPerm (ridx rd) (uint imm) s Hmode). reflexivity.
  Qed.
End Core.
