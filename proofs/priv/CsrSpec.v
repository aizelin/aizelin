(** * Zicsr sur la plateforme privilégiée : côté spécification.

    J3b/A1.4b (voir docs/j3b-zicsr-traps.md).  Ce fichier ne dépend pas de Kami : il établit, pour
    la plateforme [MPrivMachine], les lemmes de pas des primitives utilisées par les instructions
    CSR, puis l'effet de [run1] sur chaque forme de Zicsr (en mode M, sur les cinq CSR du cœur). *)

From Coq Require Import ZArith List.
Require Import coqutil.Map.Interface.
Require Import coqutil.Z.bitblast.
Require Import coqutil.Z.Lia.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.MkMachineWidth.
Require Import riscv.Utility.Monads.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.CSR.
Require Import riscv.Spec.CSRField.
Require Import riscv.Spec.CSRFile.
Require Import riscv.Spec.CSRGetSet.
Require Import riscv.Spec.CSRSpec.
Require Import riscv.Spec.ExecuteCSR.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import processor.PrivPlatform.
Import ListNotations.

Section CsrSpec.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Local Notation M := (free action result).

  Lemma interp_action_priv_weaken_post a (post1 post2: _ -> _ -> Prop) :
    (forall r s, post1 r s -> post2 r s) ->
    forall s, interp_action_priv a s post1 -> interp_action_priv a s post2.
  Proof.
    intros H s Hi. cbv [interp_action_priv] in *.
    eapply interpret_priv_weaken_post; [| | exact Hi]; cbn; eauto.
  Qed.

  Lemma mcomp_sat_priv_bind {A B} (m: M A) (k: A -> M B) s post :
    mcomp_sat_priv (Bind m k) s post <->
    mcomp_sat_priv m s (fun a s' => mcomp_sat_priv (k a) s' post).
  Proof.
    cbv [mcomp_sat_priv].
    exact (free.interp_bind interp_action_priv interp_action_priv_weaken_post s post m k).
  Qed.

  Lemma mcomp_sat_priv_ret {A} (x: A) s post :
    mcomp_sat_priv (Return x) s post <-> post x s.
  Proof. reflexivity. Qed.

  Lemma priv_getCSRField f (s: MPrivMachine) post :
    mcomp_sat_priv (getCSRField f) s post <->
    match map.get s.(mpcsrs) f with Some v => post v s | None => False end.
  Proof.
    destruct s as [[b mc] cs md]. cbn [mpcsrs].
    cbv [mcomp_sat_priv getCSRField MetricMaterialize free.interp interp_action_priv].
    cbn. destruct (map.get cs f); reflexivity.
  Qed.

  Lemma priv_setCSRField f v (s: MPrivMachine) post :
    mcomp_sat_priv (setCSRField f v) s post <->
    match map.get s.(mpcsrs) f with
    | Some _ => post tt (mkMPrivMachine s.(mpbase) (map.put s.(mpcsrs) f v) s.(mpmode))
    | None => False end.
  Proof.
    destruct s as [[b mc] cs md]. cbn [mpcsrs mpbase mpmode].
    cbv [mcomp_sat_priv setCSRField MetricMaterialize free.interp interp_action_priv].
    cbn. destruct (map.get cs f); reflexivity.
  Qed.

  Lemma priv_getPrivMode (s: MPrivMachine) post :
    mcomp_sat_priv getPrivMode s post <-> post s.(mpmode) s.
  Proof.
    destruct s as [[b mc] cs md]. cbn [mpmode].
    cbv [mcomp_sat_priv getPrivMode MetricMaterialize free.interp interp_action_priv].
    cbn. reflexivity.
  Qed.

  (** ** Modèle des cinq CSR du cœur *)
  Local Open Scope Z_scope.
  Local Notation cMScratch := (riscv.Spec.CSR.MScratch).
  Local Notation cMTVec := (riscv.Spec.CSR.MTVec).
  Local Notation cMEPC := (riscv.Spec.CSR.MEPC).
  Local Notation cMCause := (riscv.Spec.CSR.MCause).
  Local Notation cMTVal := (riscv.Spec.CSR.MTVal).

  Record Csr5 := mkCsr5 { c_mscratch: Z; c_mtvec: Z; c_mepc: Z; c_mcause: Z; c_mtval: Z }.

  Definition u32 (x: Z) : Prop := 0 <= x < 2 ^ width.
  Definition csr5_ok (st: Csr5) : Prop :=
    u32 st.(c_mscratch) /\ u32 st.(c_mtvec) /\ u32 st.(c_mepc) /\ u32 st.(c_mcause) /\ u32 st.(c_mtval).

  (** Le fichier de CSR de la spécification contient les champs qui représentent ces cinq CSR
      (et [MXL = 1], utilisé par [getXLEN]). *)
  Definition csr_rel (st: Csr5) (cs: CSRFile) : Prop :=
    map.get cs MXL = Some 1 /\
    map.get cs MScratch = Some st.(c_mscratch) /\
    map.get cs MEPC = Some st.(c_mepc) /\
    map.get cs MTVal = Some st.(c_mtval) /\
    map.get cs MTVecBase = Some (Z.shiftl st.(c_mtvec) (-2)) /\
    map.get cs MTVecMode = Some (bitSlice st.(c_mtvec) 0 2) /\
    map.get cs MCauseCode = Some (bitSlice st.(c_mcause) 0 (32 - 1)) /\
    map.get cs MCauseInterrupt = Some (bitSlice st.(c_mcause) (32 - 1) 32).

  Definition five (c: CSR) : Prop :=
    c = cMScratch \/ c = cMTVec \/ c = cMEPC \/ c = cMCause \/ c = cMTVal.

  Definition csr_get (st: Csr5) (c: CSR) : Z :=
    match c with
    | cMScratch => st.(c_mscratch)
    | cMTVec => st.(c_mtvec)
    | cMEPC => st.(c_mepc)
    | cMCause => st.(c_mcause)
    | cMTVal => st.(c_mtval)
    | _ => 0
    end.

  Definition csr_set (st: Csr5) (c: CSR) (v: Z) : Csr5 :=
    match c with
    | cMScratch => mkCsr5 v st.(c_mtvec) st.(c_mepc) st.(c_mcause) st.(c_mtval)
    | cMTVec => mkCsr5 st.(c_mscratch) v st.(c_mepc) st.(c_mcause) st.(c_mtval)
    | cMEPC => mkCsr5 st.(c_mscratch) st.(c_mtvec) v st.(c_mcause) st.(c_mtval)
    | cMCause => mkCsr5 st.(c_mscratch) st.(c_mtvec) st.(c_mepc) v st.(c_mtval)
    | cMTVal => mkCsr5 st.(c_mscratch) st.(c_mtvec) st.(c_mepc) st.(c_mcause) v
    | _ => st
    end.

  (** Le fichier de CSR après [setCSR c v] (suite de [map.put] exactement comme dans
      [CSRGetSet.setCSR]). *)
  Definition csr_put (cs: CSRFile) (c: CSR) (v: Z) : CSRFile :=
    match c with
    | cMScratch => map.put cs MScratch v
    | cMTVec => map.put (map.put cs MTVecMode (bitSlice v 0 2)) MTVecBase (Z.shiftl v (-2))
    | cMEPC => map.put cs MEPC v
    | cMCause => map.put (map.put cs MCauseCode (bitSlice v 0 (32 - 1))) MCauseInterrupt (bitSlice v (32 - 1) 32)
    | cMTVal => map.put cs MTVal v
    | _ => cs
    end.

  Context {Hw: width = 32}.

  Lemma priv_getCSR c st (s: MPrivMachine) post :
    five c -> csr5_ok st -> csr_rel st s.(mpcsrs) ->
    mcomp_sat_priv (CSRSpec.getCSR c) s post <-> post (ZToReg (csr_get st c)) s.
  Proof.
    intros Hc Hok Hrel.
    destruct Hrel as (Hxl & Hsc & Hepc & Htval & Hbase & Hmode & Hcode & Hint).
    cbv [CSRSpec.getCSR].
    rewrite mcomp_sat_priv_bind.
    destruct Hc as [-> | [-> | [-> | [-> | ->]]]]; cbn [CSRGetSet.getCSR csr_get].
    - rewrite priv_getCSRField, Hsc. rewrite mcomp_sat_priv_ret. reflexivity.
    - rewrite mcomp_sat_priv_bind, priv_getCSRField, Hbase.
      rewrite mcomp_sat_priv_bind, priv_getCSRField, Hmode.
      rewrite mcomp_sat_priv_ret.
      replace (Z.lor (Z.shiftl (Z.shiftl st.(c_mtvec) (-2)) 2) (bitSlice st.(c_mtvec) 0 2)) with st.(c_mtvec).
      + reflexivity.
      + unfold bitSlice. Z.bitblast.
    - rewrite priv_getCSRField, Hepc. rewrite mcomp_sat_priv_ret. reflexivity.
    - rewrite mcomp_sat_priv_bind.
      cbv [Spec.Machine.getXLEN].
      rewrite mcomp_sat_priv_bind, priv_getCSRField, Hxl.
      cbn [Z.eqb Pos.eqb].
      rewrite mcomp_sat_priv_ret, mcomp_sat_priv_bind, priv_getCSRField, Hcode.
      rewrite mcomp_sat_priv_bind, priv_getCSRField, Hint.
      rewrite mcomp_sat_priv_ret.
      replace (Z.lor (Z.shiftl (bitSlice st.(c_mcause) (32 - 1) 32) (32 - 1)) (bitSlice st.(c_mcause) 0 (32 - 1)))
        with st.(c_mcause).
      + reflexivity.
      + assert (Hhi: forall l, 32 <= l -> Z.testbit (c_mcause st) l = false).
        { intros l Hl. destruct Hok as (_ & _ & _ & [Hc0 Hc1] & _). rewrite Hw in Hc1.
          destruct (Z.eq_dec (c_mcause st) 0) as [E|E]; [rewrite E; apply Z.testbit_0_l|].
          apply Z.bits_above_log2; [exact Hc0|].
          apply Z.log2_lt_pow2; [lia|].
          eapply Z.lt_le_trans; [exact Hc1|].
          apply Z.pow_le_mono_r; lia. }
        change (32 - 1) with 31. unfold bitSlice. Z.bitblast.
        rewrite Hhi by lia. reflexivity.
    - rewrite priv_getCSRField, Htval. rewrite mcomp_sat_priv_ret. reflexivity.
  Qed.

  Lemma csr_rel_put c st v cs :
    five c -> csr_rel st cs -> csr_rel (csr_set st c v) (csr_put cs c v).
  Proof.
    intros Hc (Hxl & Hsc & Hepc & Htval & Hbase & Hmode & Hcode & Hint).
    destruct Hc as [-> | [-> | [-> | [-> | ->]]]]; cbn [csr_set csr_put];
      repeat split; cbn [c_mscratch c_mtvec c_mepc c_mcause c_mtval];
      rewrite ?map.get_put_diff by (intro Hd; discriminate Hd);
      rewrite ?map.get_put_same; try assumption; try reflexivity.
  Qed.

  Lemma priv_setCSR c st w (s: MPrivMachine) post :
    five c -> csr_rel st s.(mpcsrs) ->
    mcomp_sat_priv (CSRSpec.setCSR c w) s post <->
    post tt (mkMPrivMachine s.(mpbase) (csr_put s.(mpcsrs) c (regToZ_unsigned w)) s.(mpmode)).
  Proof.
    intros Hc Hrel.
    destruct Hrel as (Hxl & Hsc & Hepc & Htval & Hbase & Hmode & Hcode & Hint).
    cbv [CSRSpec.setCSR].
    destruct Hc as [-> | [-> | [-> | [-> | ->]]]]; cbn [CSRGetSet.setCSR csr_put].
    - rewrite priv_setCSRField, Hsc. reflexivity.
    - rewrite mcomp_sat_priv_bind, priv_setCSRField, Hmode.
      rewrite priv_setCSRField. cbn [mpcsrs mpbase mpmode].
      rewrite map.get_put_diff by (intro Hd; discriminate Hd). rewrite Hbase. reflexivity.
    - rewrite priv_setCSRField, Hepc. reflexivity.
    - rewrite mcomp_sat_priv_bind.
      cbv [Spec.Machine.getXLEN].
      rewrite mcomp_sat_priv_bind, priv_getCSRField, Hxl.
      cbn [Z.eqb Pos.eqb].
      rewrite mcomp_sat_priv_ret, mcomp_sat_priv_bind, priv_setCSRField, Hcode.
      rewrite priv_setCSRField. cbn [mpcsrs mpbase mpmode].
      rewrite map.get_put_diff by (intro Hd; discriminate Hd). rewrite Hint. reflexivity.
    - rewrite priv_setCSRField, Htval. reflexivity.
  Qed.

  (** ** Pas de calcul sur la plateforme privilégiée *)

  Definition nonpriv (p: riscv_primitive) : Prop :=
    match p with
    | GetCSRField _ | SetCSRField _ _ | GetPrivMode | SetPrivMode _ | EndCycleEarly _ => False
    | _ => True
    end.

  (** Une primitive qui n'est ni CSR, ni mode, ni fin anticipée se comporte comme sur
      [MetricMinimalMMIO], le fichier de CSR et le mode restant inchangés. *)
  Lemma priv_step_nonpriv {T} f p (k: primitive_result p -> M T) b cs md post :
    nonpriv p ->
    mcomp_sat_priv (free.act (f, p) k) (mkMPrivMachine b cs md) post <->
    interp_action (f, p) b (fun r b' => mcomp_sat_priv (k r) (mkMPrivMachine b' cs md) post).
  Proof.
    intros Hn.
    destruct p; cbn in Hn; try contradiction; split; intro H; exact H.
  Qed.

  (** ** Lemmes d'élimination des primitives non privilégiées *)

  Local Notation mkM := mkMetricRiscvMachine.

  Lemma elim_getPC m mc cs md post :
    mcomp_sat_priv (getPC : M word) (mkMPrivMachine (mkM m mc) cs md) post ->
    post m.(RiscvMachine.getPc) (mkMPrivMachine (mkM m mc) cs md).
  Proof.
    intros H.
    change (getPC : M word) with (free.act (id, GetPC) (fun x => free.ret x) : M word) in H.
    rewrite priv_step_nonpriv in H by exact I.
    exact H.
  Qed.

  Lemma elim_leakEvent e m mc cs md post :
    mcomp_sat_priv (leakEvent e : M unit) (mkMPrivMachine (mkM m mc) cs md) post ->
    post tt (mkMPrivMachine (mkM (RiscvMachine.withLeakageEvent e m) mc) cs md).
  Proof.
    intros H.
    change (leakEvent e : M unit) with (free.act (id, LeakEvent e) (fun x => free.ret x) : M unit) in H.
    rewrite priv_step_nonpriv in H by exact I.
    exact H.
  Qed.

  Lemma elim_getRegister x m mc cs md post :
    mcomp_sat_priv (getRegister x : M word) (mkMPrivMachine (mkM m mc) cs md) post ->
    post (getReg m.(RiscvMachine.getRegs) x) (mkMPrivMachine (mkM m mc) cs md).
  Proof.
    intros H.
    change (getRegister x : M word) with (free.act (id, GetRegister x) (fun x => free.ret x) : M word) in H.
    rewrite priv_step_nonpriv in H by exact I.
    exact H.
  Qed.

  Lemma elim_setRegister x v m mc cs md post :
    mcomp_sat_priv (setRegister x v : M unit) (mkMPrivMachine (mkM m mc) cs md) post ->
    post tt (mkMPrivMachine (mkM (RiscvMachine.withRegs (setReg x v m.(RiscvMachine.getRegs)) m) mc) cs md).
  Proof.
    intros H.
    change (setRegister x v : M unit) with (free.act (id, SetRegister x v) (fun x => free.ret x) : M unit) in H.
    rewrite priv_step_nonpriv in H by exact I.
    exact H.
  Qed.

  Lemma elim_loadWord_fetch a z m mc cs md post :
    isXAddr4 a m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) a 4 = Some z ->
    mcomp_sat_priv (Machine.loadWord Fetch a : M _) (mkMPrivMachine (mkM m mc) cs md) post ->
    post (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z) (mkMPrivMachine (mkM m (addMetricLoads 1 mc)) cs md).
  Proof.
    intros Hx Hl H.
    change (Machine.loadWord Fetch a : M _)
      with (free.act (addMetricLoads 1, LoadWord Fetch a) (fun x => free.ret x) : M _) in H.
    rewrite priv_step_nonpriv in H by exact I.
    cbv [interp_action MinimalMMIO.interpret_action] in H. cbn in H.
    destruct H as [_ H]. cbn in H. rewrite Hl in H. exact H.
  Qed.

  Lemma elim_loadWord_fetch_pre a m mc cs md post :
    mcomp_sat_priv (Machine.loadWord Fetch a : M _) (mkMPrivMachine (mkM m mc) cs md) post ->
    isXAddr4 a m.(RiscvMachine.getXAddrs).
  Proof.
    intros H.
    change (Machine.loadWord Fetch a : M _)
      with (free.act (addMetricLoads 1, LoadWord Fetch a) (fun x => free.ret x) : M _) in H.
    rewrite priv_step_nonpriv in H by exact I.
    cbv [interp_action MinimalMMIO.interpret_action] in H. cbn in H.
    destruct H as [Hx _]. exact (Hx eq_refl).
  Qed.

  Lemma elim_endCycleNormal m mc cs md post :
    mcomp_sat_priv (endCycleNormal : M unit) (mkMPrivMachine (mkM m mc) cs md) post ->
    post tt (mkMPrivMachine (mkM (updatePc m) (addMetricInstructions 1 mc)) cs md).
  Proof.
    intros H.
    change (endCycleNormal : M unit)
      with (free.act (addMetricInstructions 1, EndCycleNormal) (fun x => free.ret x) : M unit) in H.
    rewrite priv_step_nonpriv in H by exact I.
    exact H.
  Qed.

  (** ** Instructions CSR (mode M, cinq CSR) *)

  Definition csr_addr_ok (c12: Z) : Prop :=
    c12 = 773 \/ c12 = 832 \/ c12 = 833 \/ c12 = 834 \/ c12 = 835.

  Lemma lookup_five c12 : csr_addr_ok c12 -> five (lookupCSR c12).
  Proof.
    intros [-> | [-> | [-> | [-> | ->]]]]; cbv [five lookupCSR]; cbn;
      [right; left | left | right; right; left | right; right; right; left
      | right; right; right; right]; reflexivity.
  Qed.

  Lemma elim_checkPermissions isW c12 (s: MPrivMachine) post :
    csr_addr_ok c12 -> s.(mpmode) = Machine ->
    mcomp_sat_priv (ExecuteCSR.checkPermissions isW c12 : M unit) s post -> post tt s.
  Proof.
    intros Hc Hm H. cbv [ExecuteCSR.checkPermissions] in H.
    rewrite mcomp_sat_priv_bind, priv_getPrivMode, Hm in H.
    destruct Hc as [-> | [-> | [-> | [-> | ->]]]]; cbv in H; exact H.
  Qed.

  Local Notation sP m mc cs md := (mkMPrivMachine (mkM m mc) cs md).

  Lemma elim_csrrw rd rs1 c12 m mc cs st post :
    csr_addr_ok c12 -> csr5_ok st -> csr_rel st cs ->
    mcomp_sat_priv (ExecuteCSR.execute (Csrrw rd rs1 c12) : M unit) (sP m mc cs Machine) post ->
    let c := lookupCSR c12 in
    post tt (sP (RiscvMachine.withRegs
                   (if negb (Z.eqb rd 0)
                    then setReg rd (ZToReg (csr_get st c)) m.(RiscvMachine.getRegs)
                    else m.(RiscvMachine.getRegs)) m) mc
               (csr_put cs c (regToZ_unsigned (getReg m.(RiscvMachine.getRegs) rs1))) Machine).
  Proof.
    intros Hc Hok Hrel H c. cbv [ExecuteCSR.execute] in H.
    pose proof (lookup_five c12 Hc) as Hf.
    rewrite mcomp_sat_priv_bind in H.
    apply (elim_checkPermissions _ c12 (sP m mc cs Machine) _ Hc eq_refl) in H.
    rewrite mcomp_sat_priv_bind in H.
    apply elim_getRegister in H.
    rewrite mcomp_sat_priv_bind in H.
    rewrite (priv_getCSR _ st) in H by assumption.
    rewrite mcomp_sat_priv_bind in H.
    rewrite (priv_setCSR _ st) in H by assumption.
    cbn [mpcsrs mpbase mpmode] in H.
    destruct (negb (Z.eqb rd 0)) eqn:E; cbv [when] in H.
    - apply elim_setRegister in H. exact H.
    - rewrite mcomp_sat_priv_ret in H. destruct m. exact H.
  Qed.

  Lemma elim_csrrs_c (isOr: bool) rd rs1 c12 m mc cs st post :
    csr_addr_ok c12 -> csr5_ok st -> csr_rel st cs ->
    mcomp_sat_priv
      (ExecuteCSR.execute (if isOr then Csrrs rd rs1 c12 else Csrrc rd rs1 c12) : M unit)
      (sP m mc cs Machine) post ->
    let c := lookupCSR c12 in
    let mask := getReg m.(RiscvMachine.getRegs) rs1 in
    let val : word := ZToReg (csr_get st c) in
    post tt (sP (RiscvMachine.withRegs (setReg rd val m.(RiscvMachine.getRegs)) m) mc
               (if negb (Z.eqb rs1 0)
                then csr_put cs c (regToZ_unsigned (if isOr then or val mask else and val (lnot mask)))
                else cs) Machine).
  Proof.
    intros Hc Hok Hrel H c mask val. cbv [ExecuteCSR.execute] in H.
    pose proof (lookup_five c12 Hc) as Hf.
    destruct isOr; rewrite mcomp_sat_priv_bind in H;
      apply (elim_checkPermissions _ c12 (sP m mc cs Machine) _ Hc eq_refl) in H;
      rewrite mcomp_sat_priv_bind in H; apply elim_getRegister in H;
      rewrite mcomp_sat_priv_bind in H; rewrite (priv_getCSR _ st) in H by assumption;
      rewrite mcomp_sat_priv_bind in H;
      destruct (negb (Z.eqb rs1 0)) eqn:E; cbv [when] in H.
    - rewrite (priv_setCSR _ st) in H by assumption. cbn [mpcsrs mpbase mpmode] in H.
      apply elim_setRegister in H. exact H.
    - rewrite mcomp_sat_priv_ret in H. apply elim_setRegister in H. exact H.
    - rewrite (priv_setCSR _ st) in H by assumption. cbn [mpcsrs mpbase mpmode] in H.
      apply elim_setRegister in H. exact H.
    - rewrite mcomp_sat_priv_ret in H. apply elim_setRegister in H. exact H.
  Qed.

  Lemma elim_csrrwi rd zimm c12 m mc cs st post :
    csr_addr_ok c12 -> csr5_ok st -> csr_rel st cs ->
    mcomp_sat_priv (ExecuteCSR.execute (Csrrwi rd zimm c12) : M unit) (sP m mc cs Machine) post ->
    let c := lookupCSR c12 in
    post tt (sP (RiscvMachine.withRegs
                   (if negb (Z.eqb rd 0)
                    then setReg rd (ZToReg (csr_get st c)) m.(RiscvMachine.getRegs)
                    else m.(RiscvMachine.getRegs)) m) mc
               (csr_put cs c (regToZ_unsigned (ZToReg zimm : word))) Machine).
  Proof.
    intros Hc Hok Hrel H c. cbv [ExecuteCSR.execute] in H.
    pose proof (lookup_five c12 Hc) as Hf.
    rewrite mcomp_sat_priv_bind in H.
    apply (elim_checkPermissions _ c12 (sP m mc cs Machine) _ Hc eq_refl) in H.
    rewrite mcomp_sat_priv_bind in H.
    rewrite (priv_getCSR _ st) in H by assumption.
    rewrite mcomp_sat_priv_bind in H.
    rewrite (priv_setCSR _ st) in H by assumption.
    cbn [mpcsrs mpbase mpmode] in H.
    destruct (negb (Z.eqb rd 0)) eqn:E; cbv [when] in H.
    - apply elim_setRegister in H. exact H.
    - rewrite mcomp_sat_priv_ret in H. destruct m. exact H.
  Qed.

  Lemma elim_csrrsi_c (isOr: bool) rd zimm c12 m mc cs st post :
    csr_addr_ok c12 -> csr5_ok st -> csr_rel st cs ->
    mcomp_sat_priv
      (ExecuteCSR.execute (if isOr then Csrrsi rd zimm c12 else Csrrci rd zimm c12) : M unit)
      (sP m mc cs Machine) post ->
    let c := lookupCSR c12 in
    let mask : word := ZToReg zimm in
    let val : word := ZToReg (csr_get st c) in
    post tt (sP (RiscvMachine.withRegs (setReg rd val m.(RiscvMachine.getRegs)) m) mc
               (if negb (Z.eqb zimm 0)
                then csr_put cs c (regToZ_unsigned (if isOr then or val mask else and val (lnot mask)))
                else cs) Machine).
  Proof.
    intros Hc Hok Hrel H c mask val. cbv [ExecuteCSR.execute] in H.
    pose proof (lookup_five c12 Hc) as Hf.
    destruct isOr; rewrite mcomp_sat_priv_bind in H;
      apply (elim_checkPermissions _ c12 (sP m mc cs Machine) _ Hc eq_refl) in H;
      rewrite mcomp_sat_priv_bind in H; rewrite (priv_getCSR _ st) in H by assumption;
      rewrite mcomp_sat_priv_bind in H;
      destruct (negb (Z.eqb zimm 0)) eqn:E; cbv [when] in H.
    - rewrite (priv_setCSR _ st) in H by assumption. cbn [mpcsrs mpbase mpmode] in H.
      apply elim_setRegister in H. exact H.
    - rewrite mcomp_sat_priv_ret in H. apply elim_setRegister in H. exact H.
    - rewrite (priv_setCSR _ st) in H by assumption. cbn [mpcsrs mpbase mpmode] in H.
      apply elim_setRegister in H. exact H.
    - rewrite mcomp_sat_priv_ret in H. apply elim_setRegister in H. exact H.
  Qed.

  Definition csr_form (ci: InstructionCSR) : Prop :=
    match ci with
    | Csrrw _ _ _ | Csrrs _ _ _ | Csrrc _ _ _ | Csrrwi _ _ _ | Csrrsi _ _ _ | Csrrci _ _ _ => True
    | _ => False
    end.

  Definition csr_addr_of (ci: InstructionCSR) : Z :=
    match ci with
    | Csrrw _ _ c | Csrrs _ _ c | Csrrc _ _ c | Csrrwi _ _ c | Csrrsi _ _ c | Csrrci _ _ c => c
    | _ => 0
    end.

  (** Résultat (registres, fichier de CSR) de l'exécution d'une instruction CSR en mode M. *)
  Definition csr_res (ci: InstructionCSR) (regs: Registers) (cs: CSRFile) (st: Csr5) :
    Registers * CSRFile :=
    match ci with
    | Csrrw rd rs1 c12 =>
        let c := lookupCSR c12 in
        ((if negb (Z.eqb rd 0) then setReg rd (ZToReg (csr_get st c)) regs else regs),
         csr_put cs c (regToZ_unsigned (getReg regs rs1)))
    | Csrrs rd rs1 c12 =>
        let c := lookupCSR c12 in
        let mask := getReg regs rs1 in
        let val : word := ZToReg (csr_get st c) in
        (setReg rd val regs,
         if negb (Z.eqb rs1 0) then csr_put cs c (regToZ_unsigned (or val mask)) else cs)
    | Csrrc rd rs1 c12 =>
        let c := lookupCSR c12 in
        let mask := getReg regs rs1 in
        let val : word := ZToReg (csr_get st c) in
        (setReg rd val regs,
         if negb (Z.eqb rs1 0) then csr_put cs c (regToZ_unsigned (and val (lnot mask))) else cs)
    | Csrrwi rd zimm c12 =>
        let c := lookupCSR c12 in
        ((if negb (Z.eqb rd 0) then setReg rd (ZToReg (csr_get st c)) regs else regs),
         csr_put cs c (regToZ_unsigned (ZToReg zimm : word)))
    | Csrrsi rd zimm c12 =>
        let c := lookupCSR c12 in
        let mask : word := ZToReg zimm in
        let val : word := ZToReg (csr_get st c) in
        (setReg rd val regs,
         if negb (Z.eqb zimm 0) then csr_put cs c (regToZ_unsigned (or val mask)) else cs)
    | Csrrci rd zimm c12 =>
        let c := lookupCSR c12 in
        let mask : word := ZToReg zimm in
        let val : word := ZToReg (csr_get st c) in
        (setReg rd val regs,
         if negb (Z.eqb zimm 0) then csr_put cs c (regToZ_unsigned (and val (lnot mask))) else cs)
    | _ => (regs, cs)
    end.

  Lemma elim_csr ci m mc cs st post :
    csr_form ci -> csr_addr_ok (csr_addr_of ci) -> csr5_ok st -> csr_rel st cs ->
    mcomp_sat_priv (ExecuteCSR.execute ci : M unit) (sP m mc cs Machine) post ->
    post tt (sP (RiscvMachine.withRegs (fst (csr_res ci m.(RiscvMachine.getRegs) cs st)) m) mc
                (snd (csr_res ci m.(RiscvMachine.getRegs) cs st)) Machine).
  Proof.
    intros Hf Ha Hok Hrel H.
    destruct ci; try contradiction; cbn [csr_addr_of] in Ha; cbn [csr_res fst snd].
    - eapply elim_csrrw; eauto.
    - exact (elim_csrrs_c true _ _ _ _ _ _ _ _ Ha Hok Hrel H).
    - exact (elim_csrrs_c false _ _ _ _ _ _ _ _ Ha Hok Hrel H).
    - eapply elim_csrrwi; eauto.
    - exact (elim_csrrsi_c true _ _ _ _ _ _ _ _ Ha Hok Hrel H).
    - exact (elim_csrrsi_c false _ _ _ _ _ _ _ _ Ha Hok Hrel H).
  Qed.

  (** ** Le même résultat, côté état à cinq mots *)

  (** [x] est la valeur lue dans le registre [rs1] (ignorée par les formes immédiates). *)
  Definition csr_res_stx (ci: InstructionCSR) (x: word) (st: Csr5) : Csr5 :=
    match ci with
    | Csrrw rd rs1 c12 => csr_set st (lookupCSR c12) (regToZ_unsigned x)
    | Csrrs rd rs1 c12 =>
        let c := lookupCSR c12 in
        let val : word := ZToReg (csr_get st c) in
        if negb (Z.eqb rs1 0) then csr_set st c (regToZ_unsigned (or val x)) else st
    | Csrrc rd rs1 c12 =>
        let c := lookupCSR c12 in
        let val : word := ZToReg (csr_get st c) in
        if negb (Z.eqb rs1 0) then csr_set st c (regToZ_unsigned (and val (lnot x))) else st
    | Csrrwi rd zimm c12 => csr_set st (lookupCSR c12) (regToZ_unsigned (ZToReg zimm : word))
    | Csrrsi rd zimm c12 =>
        let c := lookupCSR c12 in
        let val : word := ZToReg (csr_get st c) in
        if negb (Z.eqb zimm 0)
        then csr_set st c (regToZ_unsigned (or val (ZToReg zimm : word))) else st
    | Csrrci rd zimm c12 =>
        let c := lookupCSR c12 in
        let val : word := ZToReg (csr_get st c) in
        if negb (Z.eqb zimm 0)
        then csr_set st c (regToZ_unsigned (and val (lnot (ZToReg zimm : word)))) else st
    | _ => st
    end.

  Definition rs1_of (ci: InstructionCSR) : Z :=
    match ci with Csrrw _ r _ | Csrrs _ r _ | Csrrc _ r _ => r | _ => 0 end.

  Definition csr_res_st (ci: InstructionCSR) (regs: Registers) (st: Csr5) : Csr5 :=
    csr_res_stx ci (getReg regs (rs1_of ci)) st.

  Lemma lnot_eq (x: word) : lnot x = Zmod.not x.
  Proof.
    apply Zmod.unsigned_inj.
    rewrite bits.unsigned_not.
    cbv [lnot xor maxUnsigned MachineWidth_XLEN].
    pose proof (Z.pow_pos_nonneg 2 width ltac:(lia) ltac:(lia)) as Hp.
    assert (Hr: 0 <= Zmod.unsigned x < 2 ^ width)
      by (destruct (Zmod.unsigned_range x) as [H | [H | H]]; [exact H | lia | lia]).
    cbv [Zmod.xor]. rewrite !Zmod.unsigned_of_Z.
    rewrite (Z.mod_small (2 ^ width - 1) (2 ^ width)) by lia.
    rewrite Z.sub_1_r. rewrite <- Z.ones_equiv by lia.
    rewrite <- Z.land_ones by lia.
    destruct Hr as [Hr0 Hr1].
    Z.bitblast.
  Qed.

  (** L'instruction CSR désignée par [funct3] (champs rd, rs1 ou zimm, csr12 pris dans le mot). *)
  Definition mk_csr (f3 rd r1 c12: Z) : InstructionCSR :=
    match f3 with
    | 1 => Csrrw rd r1 c12
    | 2 => Csrrs rd r1 c12
    | 3 => Csrrc rd r1 c12
    | 5 => Csrrwi rd r1 c12
    | 6 => Csrrsi rd r1 c12
    | 7 => Csrrci rd r1 c12
    | _ => riscv.Spec.Decode.InvalidCSR
    end.

  (** Forme unifiée de l'effet sur l'état des CSR, indexée par [funct3] : c'est celle que le
      matériel calcule. *)
  Definition csr_src (f3 rs1f: Z) (x: word) : word :=
    if orb (orb (Z.eqb f3 5) (Z.eqb f3 6)) (Z.eqb f3 7) then ZToReg rs1f else x.

  Definition csr_new (f3: Z) (old src: word) : word :=
    if orb (Z.eqb f3 1) (Z.eqb f3 5) then src
    else if orb (Z.eqb f3 2) (Z.eqb f3 6) then or old src
    else and old (lnot src).

  Definition csr_wen (f3 rs1f: Z) : bool :=
    orb (orb (Z.eqb f3 1) (Z.eqb f3 5)) (negb (Z.eqb rs1f 0)).

  Lemma csr_res_stx_unified f3 rd rs1f c12 x st :
    (f3 = 1 \/ f3 = 2 \/ f3 = 3 \/ f3 = 5 \/ f3 = 6 \/ f3 = 7) ->
    csr_res_stx (mk_csr f3 rd rs1f c12) x st
    = if csr_wen f3 rs1f
      then csr_set st (lookupCSR c12)
             (regToZ_unsigned (csr_new f3 (ZToReg (csr_get st (lookupCSR c12))) (csr_src f3 rs1f x)))
      else st.
  Proof.
    intros Hf.
    destruct Hf as [-> | [-> | [-> | [-> | [-> | ->]]]]]; cbv [mk_csr csr_res_stx csr_wen csr_new csr_src];
      cbn [Z.eqb Pos.eqb orb negb andb]; destruct (Z.eqb rs1f 0); reflexivity.
  Qed.

  Definition rd_of (ci: InstructionCSR) : Z :=
    match ci with
    | Csrrw rd _ _ | Csrrs rd _ _ | Csrrc rd _ _ | Csrrwi rd _ _ | Csrrsi rd _ _ | Csrrci rd _ _ => rd
    | _ => 0
    end.

  (** Quand [rd <> 0], le banc de registres final est toujours « registre [rd] reçoit l'ancienne
      valeur de la CSR ». *)
  Lemma csr_res_fst ci regs cs st :
    csr_form ci -> rd_of ci <> 0 ->
    fst (csr_res ci regs cs st)
    = setReg (rd_of ci) (ZToReg (csr_get st (lookupCSR (csr_addr_of ci)))) regs.
  Proof.
    intros Hf Hrd. destruct ci; try contradiction; cbn [csr_res fst rd_of csr_addr_of] in *;
      try reflexivity;
      destruct (Z.eqb_spec rd 0); try contradiction; reflexivity.
  Qed.

  Lemma csr_res_fst0 ci regs cs st :
    csr_form ci -> rd_of ci = 0 -> fst (csr_res ci regs cs st) = regs.
  Proof.
    intros Hf Hrd. destruct ci; try contradiction; cbn [csr_res fst rd_of] in *; subst;
      cbn [Z.eqb negb]; try reflexivity; cbv [setReg]; cbn; reflexivity.
  Qed.

  Lemma setReg_put rd (v: word) (regs: Registers) :
    0 < rd < 32 -> setReg rd v regs = map.put regs rd v.
  Proof.
    intros H. cbv [setReg].
    destruct (Z.ltb_spec 0 rd); [|Lia.lia].
    destruct (Z.ltb_spec rd 32); [|Lia.lia].
    reflexivity.
  Qed.

  Lemma csr_res_rel ci regs cs st :
    csr_form ci -> csr_addr_ok (csr_addr_of ci) -> csr_rel st cs ->
    csr_rel (csr_res_st ci regs st) (snd (csr_res ci regs cs st)).
  Proof.
    intros Hf Ha Hrel.
    destruct ci; try contradiction; cbn [csr_addr_of] in Ha; cbn [csr_res_st csr_res_stx rs1_of csr_res snd];
      try (destruct (negb _); [| exact Hrel]);
      apply csr_rel_put; try exact Hrel; apply lookup_five; exact Ha.
  Qed.

  Lemma csr5_ok_set st c v :
    csr5_ok st -> u32 v -> csr5_ok (csr_set st c v).
  Proof.
    intros Hok Hv. destruct Hok as (H1 & H2 & H3 & H4 & H5).
    destruct c; cbn [csr_set csr5_ok c_mscratch c_mtvec c_mepc c_mcause c_mtval]; refine (conj _ (conj _ (conj _ (conj _ _)))); assumption.
  Qed.

  Lemma u32_unsigned (x: word) : u32 (regToZ_unsigned x).
  Proof.
    pose proof (Z.pow_pos_nonneg 2 width ltac:(lia) ltac:(lia)) as Hp.
    destruct (Zmod.unsigned_range x) as [H | [H | H]]; [exact H | lia | lia].
  Qed.

  (** Valeur de [rs1] lue par la spécification (sans objet pour les formes immédiates). *)
  Definition rs1_val (ci: InstructionCSR) (x: word) (regs: Registers) : Prop :=
    match ci with
    | Csrrw _ r _ | Csrrs _ r _ | Csrrc _ r _ => x = getReg regs r
    | _ => True
    end.

  Lemma csr_res_stx_rel ci x regs cs st :
    csr_form ci -> csr_addr_ok (csr_addr_of ci) -> csr_rel st cs -> rs1_val ci x regs ->
    csr_rel (csr_res_stx ci x st) (snd (csr_res ci regs cs st)).
  Proof.
    intros Hf Ha Hrel Hx.
    destruct ci; try contradiction; cbn [csr_addr_of rs1_val] in *;
      cbn [csr_res_stx csr_res snd]; try subst x;
      try (destruct (negb _); [| exact Hrel]);
      apply csr_rel_put; try exact Hrel; apply lookup_five; exact Ha.
  Qed.

  Lemma csr_get_u32 st c : csr5_ok st -> u32 (csr_get st c).
  Proof.
    intros Hok. destruct Hok as (H1 & H2 & H3 & H4 & H5).
    pose proof (Z.pow_pos_nonneg 2 width ltac:(lia) ltac:(lia)) as Hp.
    destruct c; cbn [csr_get]; try assumption; split; lia.
  Qed.

  Lemma csr_res_stx_ok ci x st :
    csr_form ci -> csr5_ok st -> csr5_ok (csr_res_stx ci x st).
  Proof.
    intros Hf Hok.
    destruct ci; try contradiction; cbn [csr_res_stx];
      try (destruct (negb _); [| exact Hok]);
      apply csr5_ok_set; try exact Hok; apply u32_unsigned.
  Qed.

  Lemma csr_res_ok ci regs st :
    csr_form ci -> csr5_ok st -> csr5_ok (csr_res_st ci regs st).
  Proof.
    intros Hf Hok.
    destruct ci; try contradiction; cbn [csr_res_st csr_res_stx rs1_of];
      try (destruct (negb _); [| exact Hok]);
      apply csr5_ok_set; try exact Hok; apply u32_unsigned.
  Qed.

  (** ** [run1] sur une instruction CSR *)
  Section Run1.
    Context (iset: InstructionSet).

    (** La précondition de recherche d'instruction : extraite de la sûreté de [run1]. *)
    Lemma run1_isXAddr4 m mc cs md post :
      mcomp_sat_priv (run1 iset : M unit) (mkMPrivMachine (mkM m mc) cs md) post ->
      isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs).
    Proof.
      intros H.
      destruct m as [regs pc npc mem xaddrs log trace].
      cbv [run1] in H.
      rewrite mcomp_sat_priv_bind in H.
      apply elim_getPC in H. cbn beta in H.
      rewrite mcomp_sat_priv_bind in H.
      apply elim_leakEvent in H.
      rewrite mcomp_sat_priv_bind in H.
      apply elim_loadWord_fetch_pre in H.
      exact H.
    Qed.

    Lemma run1_csr m mc cs st ci z post :
      csr_form ci -> csr_addr_ok (csr_addr_of ci) -> csr5_ok st -> csr_rel st cs ->
      isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
      Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
      decode iset (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = CSRInstruction ci ->
      mcomp_sat_priv (run1 iset : M unit) (sP m mc cs Machine) post ->
      post tt (sP (updatePc
                     (RiscvMachine.withRegs (fst (csr_res ci m.(RiscvMachine.getRegs) cs st))
                        (RiscvMachine.withLeakageEvent None
                           (RiscvMachine.withLeakageEvent
                              (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m))))
                  (addMetricInstructions 1 (addMetricLoads 1 mc))
                  (snd (csr_res ci m.(RiscvMachine.getRegs) cs st)) Machine).
    Proof.
      intros Hf Ha Hok Hrel Hx Hl Hd H.
      destruct m as [regs pc npc mem xaddrs log trace].
      cbv [run1] in H.
      rewrite mcomp_sat_priv_bind in H.
      apply elim_getPC in H. cbn beta in H.
      rewrite mcomp_sat_priv_bind in H.
      apply elim_leakEvent in H.
      rewrite mcomp_sat_priv_bind in H.
      eapply (elim_loadWord_fetch _ z) in H; [| exact Hx | exact Hl]. cbn beta in H.
      rewrite mcomp_sat_priv_bind in H.
      match type of H with context [decode iset ?x] =>
        assert (Hd': decode iset x = CSRInstruction ci) by exact Hd; rewrite Hd' in H end.
      change (LeakageOfInstr.leakage_of_instr getRegister (CSRInstruction ci))
        with (Return None : M (option LeakageOfInstr.LeakageEvent)) in H.
      rewrite mcomp_sat_priv_ret, mcomp_sat_priv_bind in H.
      apply elim_leakEvent in H.
      rewrite mcomp_sat_priv_bind in H.
      change (Execute.execute (CSRInstruction ci)) with (ExecuteCSR.execute ci : M unit) in H.
      eapply elim_csr in H; [| exact Hf | exact Ha | exact Hok | exact Hrel].
      apply elim_endCycleNormal in H.
      exact H.
    Qed.
  End Run1.

End CsrSpec.
