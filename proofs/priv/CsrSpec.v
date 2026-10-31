(** * Instructions privilégiées sur la plateforme privilégiée : côté spécification.

    J3b/A1.4b puis A2.1 (voir docs/j3b-zicsr-traps.md).  Ce fichier ne dépend pas de Kami : il
    établit, pour la plateforme [MPrivMachine], les lemmes de pas des primitives, puis l'effet de
    [run1] sur chaque instruction privilégiée : Zicsr (toutes adresses, deux modes), [ecall],
    [ebreak], [mret], et le mot nul (seule instruction illégale d'info nulle). *)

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
Require Import riscv.Spec.CSRGetSet.
Require Import riscv.Spec.CSRSpec.
Require Import riscv.Spec.ExecuteCSR.
Require Import riscv.Spec.Execute.
Require Import riscv.Spec.ExecuteI.
Require Import riscv.Spec.LeakageOfInstr.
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
Require Import processor.PmpSpec.
Require Import processor.DecodeValid.
Import ListNotations.

Section CsrSpec.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Local Notation M := (free action result).

  (** ** Lemmes de pas des primitives privilégiées *)

  Lemma sat_bind {A B} (m: M A) (k: A -> M B) s postF postA :
    mcomp_sat_priv (Bind m k) s postF postA <->
    mcomp_sat_priv m s (fun a s' => mcomp_sat_priv (k a) s' postF postA) postA.
  Proof.
    cbv [mcomp_sat_priv].
    exact (free.interpret_bind interp_action_priv interp_action_priv_weaken_post s postF postA m k).
  Qed.

  Lemma sat_ret {A} (x: A) s postF postA :
    mcomp_sat_priv (Return x) s postF postA <-> postF x s.
  Proof. reflexivity. Qed.

  Lemma sat_getCSRField f (s: MPrivMachine) postF postA :
    mcomp_sat_priv (getCSRField f) s postF postA <->
    match regs_get s.(mpcsrs) f with Some v => postF v s | None => False end.
  Proof.
    destruct s as [[b mc] cs md]. cbn [mpcsrs].
    cbv [mcomp_sat_priv getCSRField MetricMaterialize free.interpret interp_action_priv].
    cbn. destruct (regs_get cs f); reflexivity.
  Qed.

  Lemma sat_setCSRField f v (s: MPrivMachine) postF postA :
    mcomp_sat_priv (setCSRField f v) s postF postA <->
    match regs_set s.(mpcsrs) f v with
    | Some r => postF tt (mkMPrivMachine s.(mpbase) r s.(mpmode))
    | None => False end.
  Proof.
    destruct s as [[b mc] cs md]. cbn [mpcsrs mpbase mpmode].
    cbv [mcomp_sat_priv setCSRField MetricMaterialize free.interpret interp_action_priv].
    cbn. destruct (regs_set cs f v); reflexivity.
  Qed.

  Lemma sat_getPrivMode (s: MPrivMachine) postF postA :
    mcomp_sat_priv getPrivMode s postF postA <-> postF s.(mpmode) s.
  Proof.
    destruct s as [[b mc] cs md]. cbn [mpmode].
    cbv [mcomp_sat_priv getPrivMode MetricMaterialize free.interpret interp_action_priv].
    cbn. reflexivity.
  Qed.

  Lemma sat_setPrivMode md' (s: MPrivMachine) postF postA :
    mcomp_sat_priv (setPrivMode md') s postF postA <->
    postF tt (mkMPrivMachine s.(mpbase) s.(mpcsrs) md').
  Proof.
    destruct s as [[b mc] cs md]. cbn [mpbase mpcsrs].
    cbv [mcomp_sat_priv setPrivMode MetricMaterialize free.interpret interp_action_priv].
    cbn. reflexivity.
  Qed.

  (** Un trap : fin anticipée, valide seulement pour les causes que le matériel reflète. *)
  Lemma sat_endCycleEarly {A} (s: MPrivMachine) postF postA :
    mcomp_sat_priv (endCycleEarly A : M A) s postF postA <->
    trap_ok s.(mpcsrs) /\
    postA (mkMPrivMachine
             (mkMetricRiscvMachine (MinimalMMIO.updatePc s.(mpbase).(getMachine))
                                   (addMetricInstructions 1 s.(mpbase).(getMetrics)))
             (trap_final s.(mpmode) s.(mpcsrs)) Machine).
  Proof.
    destruct s as [[b mc] cs md]. cbn [mpcsrs mpmode getMachine getMetrics mpbase].
    cbv [mcomp_sat_priv endCycleEarly MetricMaterialize free.interpret interp_action_priv].
    cbn. reflexivity.
  Qed.

  (** ** Pas de calcul sur la plateforme privilégiée *)

  Definition nonpriv (p: riscv_primitive) : Prop :=
    match p with
    | GetCSRField _ | SetCSRField _ _ | GetPrivMode | SetPrivMode _ | EndCycleEarly _ => False
    (* A4.2 : les accès aux données passent par la PMP ; C4b : le fetch aussi. *)
    | LoadByte Execute _ | LoadHalf Execute _ | LoadWord Execute _
    | LoadByte Fetch _ | LoadHalf Fetch _ | LoadWord Fetch _
    | StoreByte Execute _ _ | StoreHalf Execute _ _ | StoreWord Execute _ _
    | StoreByte Fetch _ _ | StoreHalf Fetch _ _ | StoreWord Fetch _ _ => False
    | _ => True
    end.

  (** Une primitive qui n'est ni CSR, ni mode, ni fin anticipée se comporte comme sur
      [MetricMinimalMMIO], les registres privilégiés et le mode restant inchangés. *)
  Lemma priv_step_nonpriv {T} f p (k: primitive_result p -> M T) b cs md postF postA :
    nonpriv p ->
    mcomp_sat_priv (free.act (f, p) k) (mkMPrivMachine b cs md) postF postA <->
    interp_action (f, p) b (fun r b' => mcomp_sat_priv (k r) (mkMPrivMachine b' cs md) postF postA).
  Proof.
    intros Hn.
    destruct p; try match goal with s: SourceType |- _ => destruct s end;
      cbn in Hn; try contradiction; split; intro H; exact H.
  Qed.

  (** A4.2 : un accès aux données que la PMP permet se comporte comme sur [MetricMinimalMMIO] ; un accès
      refusé termine le pas par la faute [pmp_fault]. *)
  Definition data_gate (cs: PrivRegs) (md: PrivMode) (p: riscv_primitive) : option bool :=
    match p with
    | LoadByte src a => Some (pmp_gate src cs md (ld_access src) (regToZ_unsigned a) 1)
    | LoadHalf src a => Some (pmp_gate src cs md (ld_access src) (regToZ_unsigned a) 2)
    | LoadWord src a => Some (pmp_gate src cs md (ld_access src) (regToZ_unsigned a) 4)
    | StoreByte src a _ => Some (pmp_gate src cs md Store (regToZ_unsigned a) 1)
    | StoreHalf src a _ => Some (pmp_gate src cs md Store (regToZ_unsigned a) 2)
    | StoreWord src a _ => Some (pmp_gate src cs md Store (regToZ_unsigned a) 4)
    | _ => None
    end.

  Lemma priv_step_gate_ok {T} f p (k: primitive_result p -> M T) b cs md postF postA :
    data_gate cs md p = Some true ->
    mcomp_sat_priv (free.act (f, p) k) (mkMPrivMachine b cs md) postF postA <->
    interp_action (f, p) b (fun r b' => mcomp_sat_priv (k r) (mkMPrivMachine b' cs md) postF postA).
  Proof.
    intros Hg.
    destruct p; cbn in Hg; try discriminate Hg; injection Hg as Hg;
      cbv [mcomp_sat_priv free.interpret]; cbn [free.interpret_fix free.interpret_body];
      cbv [interp_action_priv]; cbn [interpret_priv pcsrs pmode mpcsrs mpmode]; destruct b; cbn; rewrite Hg; reflexivity.
  Qed.

  Definition data_access (p: riscv_primitive) : option (AccessType * word) :=
    match p with
    | LoadByte src a | LoadHalf src a | LoadWord src a => Some (ld_access src, a)
    | StoreByte _ a _ | StoreHalf _ a _ | StoreWord _ a _ => Some (Store, a)
    | _ => None
    end.

  (** Accès refusé : la fin anticipée porte l'état de faute (mtval = l'adresse, mepc = le pc). *)
  Lemma priv_step_gate_fault {T} f p (k: primitive_result p -> M T) b cs md postF postA :
    data_gate cs md p = Some false ->
    mcomp_sat_priv (free.act (f, p) k) (mkMPrivMachine b cs md) postF postA ->
    exists at_ a, data_access p = Some (at_, a) /\
      postA (mkMPrivMachine
               (mkMetricRiscvMachine
                  (MinimalMMIO.updatePc (RiscvMachine.withNextPc (ZToReg (cs.(r_mtvb) * 4)) b.(getMachine)))
                  (f b.(getMetrics)))
               (pmp_fault_final md (regToZ_unsigned b.(getMachine).(RiscvMachine.getPc)) (regToZ_unsigned a)
                                (pmp_cause at_) cs)
               Machine).
  Proof.
    intros Hg H.
    destruct p; cbn in Hg; try discriminate Hg; injection Hg as Hg;
      cbv [mcomp_sat_priv free.interpret] in H; cbn [free.interpret_fix free.interpret_body] in H;
      cbv [interp_action_priv] in H; cbn [interpret_priv pcsrs pmode mpcsrs mpmode] in H; destruct b;
      cbn in H; rewrite Hg in H; eexists; eexists; (split; [reflexivity | exact H]).
  Qed.

  (** ** Lemmes d'élimination des primitives non privilégiées *)

  Local Notation mkM := mkMetricRiscvMachine.

  Lemma elim_getPC m mc cs md postF postA :
    mcomp_sat_priv (getPC : M word) (mkMPrivMachine (mkM m mc) cs md) postF postA ->
    postF m.(RiscvMachine.getPc) (mkMPrivMachine (mkM m mc) cs md).
  Proof.
    intros H.
    change (getPC : M word) with (free.act (id, GetPC) (fun x => free.ret x) : M word) in H.
    rewrite priv_step_nonpriv in H by exact I.
    exact H.
  Qed.

  Lemma elim_leakEvent e m mc cs md postF postA :
    mcomp_sat_priv (leakEvent e : M unit) (mkMPrivMachine (mkM m mc) cs md) postF postA ->
    postF tt (mkMPrivMachine (mkM (RiscvMachine.withLeakageEvent e m) mc) cs md).
  Proof.
    intros H.
    change (leakEvent e : M unit) with (free.act (id, LeakEvent e) (fun x => free.ret x) : M unit) in H.
    rewrite priv_step_nonpriv in H by exact I.
    exact H.
  Qed.

  Lemma elim_getRegister x m mc cs md postF postA :
    mcomp_sat_priv (getRegister x : M word) (mkMPrivMachine (mkM m mc) cs md) postF postA ->
    postF (getReg m.(RiscvMachine.getRegs) x) (mkMPrivMachine (mkM m mc) cs md).
  Proof.
    intros H.
    change (getRegister x : M word) with (free.act (id, GetRegister x) (fun x => free.ret x) : M word) in H.
    rewrite priv_step_nonpriv in H by exact I.
    exact H.
  Qed.

  Lemma elim_setRegister x v m mc cs md postF postA :
    mcomp_sat_priv (setRegister x v : M unit) (mkMPrivMachine (mkM m mc) cs md) postF postA ->
    postF tt (mkMPrivMachine (mkM (RiscvMachine.withRegs (setReg x v m.(RiscvMachine.getRegs)) m) mc) cs md).
  Proof.
    intros H.
    change (setRegister x v : M unit) with (free.act (id, SetRegister x v) (fun x => free.ret x) : M unit) in H.
    rewrite priv_step_nonpriv in H by exact I.
    exact H.
  Qed.

  Lemma elim_setPC v m mc cs md postF postA :
    mcomp_sat_priv (setPC v : M unit) (mkMPrivMachine (mkM m mc) cs md) postF postA ->
    postF tt (mkMPrivMachine (mkM (RiscvMachine.withNextPc v m) (addMetricJumps 1 mc)) cs md).
  Proof.
    intros H.
    change (setPC v : M unit) with (free.act (addMetricJumps 1, SetPC v) (fun x => free.ret x) : M unit) in H.
    rewrite priv_step_nonpriv in H by exact I.
    exact H.
  Qed.

  (** C4b : le fetch est un accès instruction vérifié par la PMP. *)
  Lemma fetch_gate_true cs md a :
    pmp_fetchR cs md (regToZ_unsigned a) = true -> data_gate cs md (LoadWord Fetch a) = Some true.
  Proof. intros H. cbv [pmp_fetchR] in H. cbn [data_gate ld_access]. rewrite H. reflexivity. Qed.

  Lemma fetch_gate_false cs md a :
    pmp_fetchR cs md (regToZ_unsigned a) = false -> data_gate cs md (LoadWord Fetch a) = Some false.
  Proof. intros H. cbv [pmp_fetchR] in H. cbn [data_gate ld_access]. rewrite H. reflexivity. Qed.

  Lemma elim_loadWord_fetch a z m mc cs md postF postA :
    pmp_fetchR cs md (regToZ_unsigned a) = true ->
    isXAddr4 a m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) a 4 = Some z ->
    mcomp_sat_priv (Machine.loadWord Fetch a : M _) (mkMPrivMachine (mkM m mc) cs md) postF postA ->
    postF (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z) (mkMPrivMachine (mkM m (addMetricLoads 1 mc)) cs md).
  Proof.
    intros Hg Hx Hl H.
    change (Machine.loadWord Fetch a : M _)
      with (free.act (addMetricLoads 1, LoadWord Fetch a) (fun x => free.ret x) : M _) in H.
    rewrite priv_step_gate_ok in H by exact (fetch_gate_true _ _ _ Hg).
    cbv [interp_action MinimalMMIO.interpret_action] in H. cbn in H.
    destruct H as [_ H]. cbn in H. rewrite Hl in H. exact H.
  Qed.

  Lemma elim_loadWord_fetch_pre a m mc cs md postF postA :
    pmp_fetchR cs md (regToZ_unsigned a) = true ->
    mcomp_sat_priv (Machine.loadWord Fetch a : M _) (mkMPrivMachine (mkM m mc) cs md) postF postA ->
    isXAddr4 a m.(RiscvMachine.getXAddrs).
  Proof.
    intros Hg H.
    change (Machine.loadWord Fetch a : M _)
      with (free.act (addMetricLoads 1, LoadWord Fetch a) (fun x => free.ret x) : M _) in H.
    rewrite priv_step_gate_ok in H by exact (fetch_gate_true _ _ _ Hg).
    cbv [interp_action MinimalMMIO.interpret_action] in H. cbn in H.
    destruct H as [Hx _]. exact (Hx eq_refl).
  Qed.

  (** Fetch refusé : faute d'accès instruction (cause 1), [mtval] = [mepc] = le pc. *)
  Lemma elim_loadWord_fetch_fault a m mc cs md postF postA :
    pmp_fetchR cs md (regToZ_unsigned a) = false ->
    mcomp_sat_priv (Machine.loadWord Fetch a : M _) (mkMPrivMachine (mkM m mc) cs md) postF postA ->
    postA (mkMPrivMachine
             (mkM (MinimalMMIO.updatePc (RiscvMachine.withNextPc (ZToReg (cs.(r_mtvb) * 4)) m)) (addMetricLoads 1 mc))
             (pmp_fault_final md (regToZ_unsigned m.(RiscvMachine.getPc)) (regToZ_unsigned a) 1 cs) Machine).
  Proof.
    intros Hg H.
    change (Machine.loadWord Fetch a : M _)
      with (free.act (addMetricLoads 1, LoadWord Fetch a) (fun x => free.ret x) : M _) in H.
    destruct (priv_step_gate_fault _ _ _ _ _ _ _ _ (fetch_gate_false _ _ _ Hg) H) as (at_ & a' & Ha & Hp).
    cbn [data_access ld_access] in Ha. injection Ha as <- <-. exact Hp.
  Qed.

  Lemma elim_endCycleNormal m mc cs md postF postA :
    mcomp_sat_priv (endCycleNormal : M unit) (mkMPrivMachine (mkM m mc) cs md) postF postA ->
    postF tt (mkMPrivMachine (mkM (updatePc m) (addMetricInstructions 1 mc)) cs md).
  Proof.
    intros H.
    change (endCycleNormal : M unit)
      with (free.act (addMetricInstructions 1, EndCycleNormal) (fun x => free.ret x) : M unit) in H.
    rewrite priv_step_nonpriv in H by exact I.
    exact H.
  Qed.

  (** ** Équations par champ (aucune réduction dans les hypothèses monadiques : voir
      docs/j3b-zicsr-traps.md, piège « cbn dans une hypothèse monadique ») *)

  Local Open Scope Z_scope.
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  Local Ltac solve_get :=
    rewrite sat_getCSRField; cbn [mpcsrs regs_get]; reflexivity.
  Local Ltac solve_set :=
    rewrite sat_setCSRField; cbn [mpcsrs mpbase mpmode regs_set]; reflexivity.

  Lemma sat_get_mscratch m mc r md postF postA :
    mcomp_sat_priv (getCSRField MScratch) (sP m mc r md) postF postA <-> postF r.(r_mscratch) (sP m mc r md).
  Proof. solve_get. Qed.
  Lemma sat_get_mepc m mc r md postF postA :
    mcomp_sat_priv (getCSRField MEPC) (sP m mc r md) postF postA <-> postF r.(r_mepc) (sP m mc r md).
  Proof. solve_get. Qed.
  Lemma sat_get_mtval m mc r md postF postA :
    mcomp_sat_priv (getCSRField MTVal) (sP m mc r md) postF postA <-> postF r.(r_mtval) (sP m mc r md).
  Proof. solve_get. Qed.
  Lemma sat_get_mtvb m mc r md postF postA :
    mcomp_sat_priv (getCSRField MTVecBase) (sP m mc r md) postF postA <-> postF r.(r_mtvb) (sP m mc r md).
  Proof. solve_get. Qed.
  Lemma sat_get_mtvm m mc r md postF postA :
    mcomp_sat_priv (getCSRField MTVecMode) (sP m mc r md) postF postA <-> postF r.(r_mtvm) (sP m mc r md).
  Proof. solve_get. Qed.
  Lemma sat_get_mcc m mc r md postF postA :
    mcomp_sat_priv (getCSRField MCauseCode) (sP m mc r md) postF postA <-> postF r.(r_mcc) (sP m mc r md).
  Proof. solve_get. Qed.
  Lemma sat_get_mci m mc r md postF postA :
    mcomp_sat_priv (getCSRField MCauseInterrupt) (sP m mc r md) postF postA <-> postF r.(r_mci) (sP m mc r md).
  Proof. solve_get. Qed.
  Lemma sat_get_mie m mc r md postF postA :
    mcomp_sat_priv (getCSRField MIE) (sP m mc r md) postF postA <-> postF r.(r_mie) (sP m mc r md).
  Proof. solve_get. Qed.
  Lemma sat_get_mpie m mc r md postF postA :
    mcomp_sat_priv (getCSRField MPIE) (sP m mc r md) postF postA <-> postF r.(r_mpie) (sP m mc r md).
  Proof. solve_get. Qed.
  Lemma sat_get_mpp m mc r md postF postA :
    mcomp_sat_priv (getCSRField MPP) (sP m mc r md) postF postA <-> postF r.(r_mpp) (sP m mc r md).
  Proof. solve_get. Qed.
  Lemma sat_get_mxl m mc r md postF postA :
    mcomp_sat_priv (getCSRField MXL) (sP m mc r md) postF postA <-> postF 1 (sP m mc r md).
  Proof. solve_get. Qed.
  (** [Extensions] de [misa] : I (bit 8), M (bit 12) et U (bit 20). *)
  Lemma sat_get_ext m mc r md postF postA :
    mcomp_sat_priv (getCSRField Extensions) (sP m mc r md) postF postA <-> postF 1052928 (sP m mc r md).
  Proof. solve_get. Qed.
  Lemma sat_get_mtie m mc r md postF postA :
    mcomp_sat_priv (getCSRField MTIE) (sP m mc r md) postF postA <-> postF r.(r_mtie) (sP m mc r md).
  Proof. solve_get. Qed.
  Lemma sat_get_msie m mc r md postF postA :
    mcomp_sat_priv (getCSRField MSIE) (sP m mc r md) postF postA <-> postF r.(r_msie) (sP m mc r md).
  Proof. solve_get. Qed.
  Lemma sat_get_meie m mc r md postF postA :
    mcomp_sat_priv (getCSRField MEIE) (sP m mc r md) postF postA <-> postF r.(r_meie) (sP m mc r md).
  Proof. solve_get. Qed.
  Lemma sat_get_msip m mc r md postF postA :
    mcomp_sat_priv (getCSRField MSIP) (sP m mc r md) postF postA <-> postF r.(r_msip) (sP m mc r md).
  Proof. solve_get. Qed.
  Lemma sat_get_pmpcfg0 m mc r md postF postA :
    mcomp_sat_priv (getCSRField PMPCfg0) (sP m mc r md) postF postA <-> postF r.(r_pmpcfg0) (sP m mc r md).
  Proof. solve_get. Qed.
  Lemma sat_get_pmpaddr0 m mc r md postF postA :
    mcomp_sat_priv (getCSRField PMPAddr0) (sP m mc r md) postF postA <-> postF r.(r_pmpaddr0) (sP m mc r md).
  Proof. solve_get. Qed.
  Lemma sat_get_pmpaddr1 m mc r md postF postA :
    mcomp_sat_priv (getCSRField PMPAddr1) (sP m mc r md) postF postA <-> postF r.(r_pmpaddr1) (sP m mc r md).
  Proof. solve_get. Qed.
  Lemma sat_get_pmpaddr2 m mc r md postF postA :
    mcomp_sat_priv (getCSRField PMPAddr2) (sP m mc r md) postF postA <-> postF r.(r_pmpaddr2) (sP m mc r md).
  Proof. solve_get. Qed.
  Lemma sat_get_pmpaddr3 m mc r md postF postA :
    mcomp_sat_priv (getCSRField PMPAddr3) (sP m mc r md) postF postA <-> postF r.(r_pmpaddr3) (sP m mc r md).
  Proof. solve_get. Qed.

  (** Champs figés à 0 (A3.0, D7) : lecture 0, écriture sans effet. *)
  Lemma sat_get_const f v m mc r md postF postA :
    regs_get r f = Some v ->
    mcomp_sat_priv (getCSRField f) (sP m mc r md) postF postA <-> postF v (sP m mc r md).
  Proof. intros E. rewrite sat_getCSRField. cbn [mpcsrs]. rewrite E. reflexivity. Qed.

  Lemma sat_set_ign f v m mc r md postF postA :
    regs_set r f v = Some r ->
    mcomp_sat_priv (setCSRField f v) (sP m mc r md) postF postA <-> postF tt (sP m mc r md).
  Proof. intros E. rewrite sat_setCSRField. cbn [mpcsrs mpbase mpmode]. rewrite E. reflexivity. Qed.

  Lemma sat_set_mscratch v m mc r md postF postA :
    mcomp_sat_priv (setCSRField MScratch v) (sP m mc r md) postF postA <-> postF tt (sP m mc (set_mscratch r v) md).
  Proof. solve_set. Qed.
  Lemma sat_set_mepc v m mc r md postF postA :
    mcomp_sat_priv (setCSRField MEPC v) (sP m mc r md) postF postA <-> postF tt (sP m mc (set_mepc r v) md).
  Proof. solve_set. Qed.
  Lemma sat_set_mtval v m mc r md postF postA :
    mcomp_sat_priv (setCSRField MTVal v) (sP m mc r md) postF postA <-> postF tt (sP m mc (set_mtval r v) md).
  Proof. solve_set. Qed.
  Lemma sat_set_mtvb v m mc r md postF postA :
    mcomp_sat_priv (setCSRField MTVecBase v) (sP m mc r md) postF postA <-> postF tt (sP m mc (set_mtvb r v) md).
  Proof. solve_set. Qed.
  Lemma sat_set_mtvm v m mc r md postF postA :
    mcomp_sat_priv (setCSRField MTVecMode v) (sP m mc r md) postF postA <-> postF tt (sP m mc (set_mtvm r 0) md).
  Proof. solve_set. Qed.
  Lemma sat_set_mcc v m mc r md postF postA :
    mcomp_sat_priv (setCSRField MCauseCode v) (sP m mc r md) postF postA <-> postF tt (sP m mc (set_mcc r v) md).
  Proof. solve_set. Qed.
  Lemma sat_set_mci v m mc r md postF postA :
    mcomp_sat_priv (setCSRField MCauseInterrupt v) (sP m mc r md) postF postA <-> postF tt (sP m mc (set_mci r v) md).
  Proof. solve_set. Qed.
  Lemma sat_set_mie v m mc r md postF postA :
    mcomp_sat_priv (setCSRField MIE v) (sP m mc r md) postF postA <-> postF tt (sP m mc (set_mie r v) md).
  Proof. solve_set. Qed.
  Lemma sat_set_mpie v m mc r md postF postA :
    mcomp_sat_priv (setCSRField MPIE v) (sP m mc r md) postF postA <-> postF tt (sP m mc (set_mpie r v) md).
  Proof. solve_set. Qed.
  Lemma sat_set_mpp v m mc r md postF postA :
    mcomp_sat_priv (setCSRField MPP v) (sP m mc r md) postF postA <-> postF tt (sP m mc (set_mpp r v) md).
  Proof. solve_set. Qed.
  Lemma sat_set_mtie v m mc r md postF postA :
    mcomp_sat_priv (setCSRField MTIE v) (sP m mc r md) postF postA <-> postF tt (sP m mc (set_mtie r v) md).
  Proof. solve_set. Qed.
  Lemma sat_set_msie v m mc r md postF postA :
    mcomp_sat_priv (setCSRField MSIE v) (sP m mc r md) postF postA <-> postF tt (sP m mc (set_msie r v) md).
  Proof. solve_set. Qed.
  Lemma sat_set_meie v m mc r md postF postA :
    mcomp_sat_priv (setCSRField MEIE v) (sP m mc r md) postF postA <-> postF tt (sP m mc (set_meie r v) md).
  Proof. solve_set. Qed.
  Lemma sat_set_msip v m mc r md postF postA :
    mcomp_sat_priv (setCSRField MSIP v) (sP m mc r md) postF postA <-> postF tt (sP m mc r md).
  Proof. solve_set. Qed.
  Lemma sat_set_tw v m mc r md postF postA :
    mcomp_sat_priv (setCSRField TW v) (sP m mc r md) postF postA <-> postF tt (sP m mc (set_tw r v) md).
  Proof. solve_set. Qed.
  Lemma sat_set_mprv v m mc r md postF postA :
    mcomp_sat_priv (setCSRField MPRV v) (sP m mc r md) postF postA <-> postF tt (sP m mc (set_mprv r v) md).
  Proof. solve_set. Qed.
  Lemma sat_set_pmpcfg0 v m mc r md postF postA :
    mcomp_sat_priv (setCSRField PMPCfg0 v) (sP m mc r md) postF postA <-> postF tt (sP m mc (set_pmpcfg0 r v) md).
  Proof. solve_set. Qed.
  Lemma sat_set_pmpaddr0 v m mc r md postF postA :
    mcomp_sat_priv (setCSRField PMPAddr0 v) (sP m mc r md) postF postA <-> postF tt (sP m mc (set_pmpaddr0 r v) md).
  Proof. solve_set. Qed.
  Lemma sat_set_pmpaddr1 v m mc r md postF postA :
    mcomp_sat_priv (setCSRField PMPAddr1 v) (sP m mc r md) postF postA <-> postF tt (sP m mc (set_pmpaddr1 r v) md).
  Proof. solve_set. Qed.
  Lemma sat_set_pmpaddr2 v m mc r md postF postA :
    mcomp_sat_priv (setCSRField PMPAddr2 v) (sP m mc r md) postF postA <-> postF tt (sP m mc (set_pmpaddr2 r v) md).
  Proof. solve_set. Qed.
  Lemma sat_set_pmpaddr3 v m mc r md postF postA :
    mcomp_sat_priv (setCSRField PMPAddr3 v) (sP m mc r md) postF postA <-> postF tt (sP m mc (set_pmpaddr3 r v) md).
  Proof. solve_set. Qed.

  (** Réécrit les lectures et écritures de champs figés dans une hypothèse ou un but. *)
  Ltac rw_frozen_goal :=
    first [ rewrite sat_get_const by reflexivity | rewrite sat_set_ign by reflexivity ].
  Ltac rw_frozen_in H :=
    first [ rewrite sat_get_const in H by reflexivity | rewrite sat_set_ign in H by reflexivity ].

  Lemma sat_get_mode m mc r md postF postA :
    mcomp_sat_priv getPrivMode (sP m mc r md) postF postA <-> postF md (sP m mc r md).
  Proof. apply sat_getPrivMode. Qed.
  Lemma sat_set_mode md' m mc r md postF postA :
    mcomp_sat_priv (setPrivMode md') (sP m mc r md) postF postA <-> postF tt (sP m mc r md').
  Proof. apply sat_setPrivMode. Qed.

  (** Boucle de réduction dans une hypothèse monadique (lectures et écritures de champs figés ou
      mémorisés, changements de mode, [when] à condition constante). *)
  Ltac fzloop_in H :=
    repeat first
      [ rewrite sat_bind in H
      | (rewrite sat_ret in H; cbn beta in H)
      | (rewrite sat_get_const in H by reflexivity; cbn beta in H)
      | (rewrite sat_set_ign in H by reflexivity; cbn beta in H)
      | (rewrite sat_set_mode in H; cbn beta in H)
      | (progress cbv [when] in H)
      | (progress cbn [Z.eqb Pos.eqb PrivMode_eqb PrivMode_ltb andb orb] in H)
      | (progress cbn iota in H) ].

  Lemma sat_trap {A} m mc r md postF postA :
    mcomp_sat_priv (endCycleEarly A : M A) (sP m mc r md) postF postA <->
    trap_ok r /\ postA (sP (MinimalMMIO.updatePc m) (addMetricInstructions 1 mc) (trap_final md r) Machine).
  Proof. apply sat_endCycleEarly. Qed.

  (** isa-conf : écrire [mtvec] aligné sur 4 garde la base et met le mode à 0 (lemme sur Z, placé avant [Hw] pour que
      [sat_setCSR_five] n'en dépende pas). *)
  Lemma mtvec_align (v: Z) : Z.shiftl (Z.land v (-4)) (-2) = Z.shiftl v (-2) /\ bitSlice (Z.land v (-4)) 0 2 = 0.
  Proof. change (-4) with (Z.lnot (Z.ones 2)). unfold bitSlice. split; Z.bitblast. Qed.

  (** ** Un trap *)
  Context {Hw: width = 32}.

  Lemma regToZ_ZToReg_small z : 0 <= z < 2 ^ width -> regToZ_unsigned (ZToReg z : word) = z.
  Proof.
    intros H. cbv [regToZ_unsigned ZToReg MachineWidth_XLEN]. rewrite Zmod.unsigned_of_Z.
    apply Z.mod_small. exact H.
  Qed.

  (** Le fichier de registres après les cinq écritures de [raiseExceptionWithInfo]. *)
  Definition raise_regs (r: PrivRegs) (pc code info: Z) : PrivRegs :=
    set_mcc (set_mepc (set_mpie (set_mpp (set_mtval r info) 3) 0) pc) code.

  Lemma elim_raise_regs {A} (isInt code info: word) m mc (r: PrivRegs) md postF postA :
    mcomp_sat_priv (raiseExceptionWithInfo isInt code info : M A) (sP m mc r md) postF postA ->
    trap_ok (raise_regs r (regToZ_unsigned m.(RiscvMachine.getPc)) (regToZ_unsigned code) (regToZ_unsigned info)) /\
    postA (sP (updatePc (RiscvMachine.withNextPc (ZToReg (r.(r_mtvb) * 4)) m))
              (addMetricInstructions 1 (addMetricJumps 1 mc))
              (trap_final md (raise_regs r (regToZ_unsigned m.(RiscvMachine.getPc)) (regToZ_unsigned code)
                                         (regToZ_unsigned info))) Machine).
  Proof.
    intros H. cbv [raiseExceptionWithInfo] in H.
    rewrite sat_bind in H. apply elim_getPC in H. cbn beta in H.
    rewrite sat_bind, sat_get_mtvb in H.
    rewrite sat_bind, sat_set_mtval in H.
    rewrite sat_bind, sat_set_mpp in H.
    rewrite sat_bind, sat_set_mpie in H.
    rewrite sat_bind, sat_set_mepc in H.
    rewrite sat_bind, sat_set_mcc in H.
    rewrite sat_bind in H. apply elim_setPC in H.
    rewrite sat_trap in H.
    exact H.
  Qed.

  (** ** Modèle des registres privilégiés (mots de 32 bits) *)

  (** État du matériel, vu comme des mots : [mtvec] et [mcause] sont des mots entiers, que la
      spécification éclate en champs ([of_hw]). *)
  Record HW := mkHW {
    h_mscratch: Z; h_mtvec: Z; h_mepc: Z; h_mcause: Z; h_mtval: Z;
    h_mie: Z; h_mpie: Z; h_mpp: Z;
    (* A3.0, à la fin comme dans [PrivRegs] et dans la structure Kami *)
    h_mtie: Z; h_msie: Z; h_meie: Z; h_msip: Z;
    (* A4.0 *)
    h_pmpcfg0: Z; h_pmpaddr0: Z; h_pmpaddr1: Z; h_pmpaddr2: Z; h_pmpaddr3: Z;
    (* isa-conf2 : mstatus.TW (bit 21) écrivable ; mstatus.MPRV (bit 17) écrivable depuis le lot C *)
    h_tw: Z; h_mprv: Z;
  }.

  (** Mises à jour de champ (chacune ne change que son champ). *)
  Definition hs_mscratch (h: HW) (v: Z) : HW :=
    mkHW v h.(h_mtvec) h.(h_mepc) h.(h_mcause) h.(h_mtval) h.(h_mie) h.(h_mpie) h.(h_mpp)
         h.(h_mtie) h.(h_msie) h.(h_meie) h.(h_msip)
         h.(h_pmpcfg0) h.(h_pmpaddr0) h.(h_pmpaddr1) h.(h_pmpaddr2) h.(h_pmpaddr3) h.(h_tw) h.(h_mprv).
  Definition hs_mtvec (h: HW) (v: Z) : HW :=
    mkHW h.(h_mscratch) v h.(h_mepc) h.(h_mcause) h.(h_mtval) h.(h_mie) h.(h_mpie) h.(h_mpp)
         h.(h_mtie) h.(h_msie) h.(h_meie) h.(h_msip)
         h.(h_pmpcfg0) h.(h_pmpaddr0) h.(h_pmpaddr1) h.(h_pmpaddr2) h.(h_pmpaddr3) h.(h_tw) h.(h_mprv).
  Definition hs_mepc (h: HW) (v: Z) : HW :=
    mkHW h.(h_mscratch) h.(h_mtvec) v h.(h_mcause) h.(h_mtval) h.(h_mie) h.(h_mpie) h.(h_mpp)
         h.(h_mtie) h.(h_msie) h.(h_meie) h.(h_msip)
         h.(h_pmpcfg0) h.(h_pmpaddr0) h.(h_pmpaddr1) h.(h_pmpaddr2) h.(h_pmpaddr3) h.(h_tw) h.(h_mprv).
  Definition hs_mcause (h: HW) (v: Z) : HW :=
    mkHW h.(h_mscratch) h.(h_mtvec) h.(h_mepc) v h.(h_mtval) h.(h_mie) h.(h_mpie) h.(h_mpp)
         h.(h_mtie) h.(h_msie) h.(h_meie) h.(h_msip)
         h.(h_pmpcfg0) h.(h_pmpaddr0) h.(h_pmpaddr1) h.(h_pmpaddr2) h.(h_pmpaddr3) h.(h_tw) h.(h_mprv).
  Definition hs_mtval (h: HW) (v: Z) : HW :=
    mkHW h.(h_mscratch) h.(h_mtvec) h.(h_mepc) h.(h_mcause) v h.(h_mie) h.(h_mpie) h.(h_mpp)
         h.(h_mtie) h.(h_msie) h.(h_meie) h.(h_msip)
         h.(h_pmpcfg0) h.(h_pmpaddr0) h.(h_pmpaddr1) h.(h_pmpaddr2) h.(h_pmpaddr3) h.(h_tw) h.(h_mprv).
  Definition hs_mie (h: HW) (v: Z) : HW :=
    mkHW h.(h_mscratch) h.(h_mtvec) h.(h_mepc) h.(h_mcause) h.(h_mtval) v h.(h_mpie) h.(h_mpp)
         h.(h_mtie) h.(h_msie) h.(h_meie) h.(h_msip)
         h.(h_pmpcfg0) h.(h_pmpaddr0) h.(h_pmpaddr1) h.(h_pmpaddr2) h.(h_pmpaddr3) h.(h_tw) h.(h_mprv).
  Definition hs_mpie (h: HW) (v: Z) : HW :=
    mkHW h.(h_mscratch) h.(h_mtvec) h.(h_mepc) h.(h_mcause) h.(h_mtval) h.(h_mie) v h.(h_mpp)
         h.(h_mtie) h.(h_msie) h.(h_meie) h.(h_msip)
         h.(h_pmpcfg0) h.(h_pmpaddr0) h.(h_pmpaddr1) h.(h_pmpaddr2) h.(h_pmpaddr3) h.(h_tw) h.(h_mprv).
  Definition hs_mpp (h: HW) (v: Z) : HW :=
    mkHW h.(h_mscratch) h.(h_mtvec) h.(h_mepc) h.(h_mcause) h.(h_mtval) h.(h_mie) h.(h_mpie) v
         h.(h_mtie) h.(h_msie) h.(h_meie) h.(h_msip)
         h.(h_pmpcfg0) h.(h_pmpaddr0) h.(h_pmpaddr1) h.(h_pmpaddr2) h.(h_pmpaddr3) h.(h_tw) h.(h_mprv).
  Definition hs_mtie (h: HW) (v: Z) : HW :=
    mkHW h.(h_mscratch) h.(h_mtvec) h.(h_mepc) h.(h_mcause) h.(h_mtval) h.(h_mie) h.(h_mpie) h.(h_mpp)
         v h.(h_msie) h.(h_meie) h.(h_msip)
         h.(h_pmpcfg0) h.(h_pmpaddr0) h.(h_pmpaddr1) h.(h_pmpaddr2) h.(h_pmpaddr3) h.(h_tw) h.(h_mprv).
  Definition hs_msie (h: HW) (v: Z) : HW :=
    mkHW h.(h_mscratch) h.(h_mtvec) h.(h_mepc) h.(h_mcause) h.(h_mtval) h.(h_mie) h.(h_mpie) h.(h_mpp)
         h.(h_mtie) v h.(h_meie) h.(h_msip)
         h.(h_pmpcfg0) h.(h_pmpaddr0) h.(h_pmpaddr1) h.(h_pmpaddr2) h.(h_pmpaddr3) h.(h_tw) h.(h_mprv).
  Definition hs_meie (h: HW) (v: Z) : HW :=
    mkHW h.(h_mscratch) h.(h_mtvec) h.(h_mepc) h.(h_mcause) h.(h_mtval) h.(h_mie) h.(h_mpie) h.(h_mpp)
         h.(h_mtie) h.(h_msie) v h.(h_msip)
         h.(h_pmpcfg0) h.(h_pmpaddr0) h.(h_pmpaddr1) h.(h_pmpaddr2) h.(h_pmpaddr3) h.(h_tw) h.(h_mprv).
  Definition hs_msip (h: HW) (v: Z) : HW :=
    mkHW h.(h_mscratch) h.(h_mtvec) h.(h_mepc) h.(h_mcause) h.(h_mtval) h.(h_mie) h.(h_mpie) h.(h_mpp)
         h.(h_mtie) h.(h_msie) h.(h_meie) v
         h.(h_pmpcfg0) h.(h_pmpaddr0) h.(h_pmpaddr1) h.(h_pmpaddr2) h.(h_pmpaddr3) h.(h_tw) h.(h_mprv).

  Definition hs_pmpcfg0 (h: HW) (v: Z) : HW :=
    mkHW h.(h_mscratch) h.(h_mtvec) h.(h_mepc) h.(h_mcause) h.(h_mtval) h.(h_mie) h.(h_mpie) h.(h_mpp) h.(h_mtie) h.(h_msie) h.(h_meie) h.(h_msip) v h.(h_pmpaddr0) h.(h_pmpaddr1) h.(h_pmpaddr2) h.(h_pmpaddr3) h.(h_tw) h.(h_mprv).
  Definition hs_pmpaddr0 (h: HW) (v: Z) : HW :=
    mkHW h.(h_mscratch) h.(h_mtvec) h.(h_mepc) h.(h_mcause) h.(h_mtval) h.(h_mie) h.(h_mpie) h.(h_mpp) h.(h_mtie) h.(h_msie) h.(h_meie) h.(h_msip) h.(h_pmpcfg0) v h.(h_pmpaddr1) h.(h_pmpaddr2) h.(h_pmpaddr3) h.(h_tw) h.(h_mprv).
  Definition hs_pmpaddr1 (h: HW) (v: Z) : HW :=
    mkHW h.(h_mscratch) h.(h_mtvec) h.(h_mepc) h.(h_mcause) h.(h_mtval) h.(h_mie) h.(h_mpie) h.(h_mpp) h.(h_mtie) h.(h_msie) h.(h_meie) h.(h_msip) h.(h_pmpcfg0) h.(h_pmpaddr0) v h.(h_pmpaddr2) h.(h_pmpaddr3) h.(h_tw) h.(h_mprv).
  Definition hs_pmpaddr2 (h: HW) (v: Z) : HW :=
    mkHW h.(h_mscratch) h.(h_mtvec) h.(h_mepc) h.(h_mcause) h.(h_mtval) h.(h_mie) h.(h_mpie) h.(h_mpp) h.(h_mtie) h.(h_msie) h.(h_meie) h.(h_msip) h.(h_pmpcfg0) h.(h_pmpaddr0) h.(h_pmpaddr1) v h.(h_pmpaddr3) h.(h_tw) h.(h_mprv).
  Definition hs_pmpaddr3 (h: HW) (v: Z) : HW :=
    mkHW h.(h_mscratch) h.(h_mtvec) h.(h_mepc) h.(h_mcause) h.(h_mtval) h.(h_mie) h.(h_mpie) h.(h_mpp) h.(h_mtie) h.(h_msie) h.(h_meie) h.(h_msip) h.(h_pmpcfg0) h.(h_pmpaddr0) h.(h_pmpaddr1) h.(h_pmpaddr2) v h.(h_tw) h.(h_mprv).
  Definition hs_tw (h: HW) (v: Z) : HW :=
    mkHW h.(h_mscratch) h.(h_mtvec) h.(h_mepc) h.(h_mcause) h.(h_mtval) h.(h_mie) h.(h_mpie) h.(h_mpp) h.(h_mtie) h.(h_msie) h.(h_meie) h.(h_msip) h.(h_pmpcfg0) h.(h_pmpaddr0) h.(h_pmpaddr1) h.(h_pmpaddr2) h.(h_pmpaddr3) v h.(h_mprv).
  Definition hs_mprv (h: HW) (v: Z) : HW :=
    mkHW h.(h_mscratch) h.(h_mtvec) h.(h_mepc) h.(h_mcause) h.(h_mtval) h.(h_mie) h.(h_mpie) h.(h_mpp) h.(h_mtie) h.(h_msie) h.(h_meie) h.(h_msip) h.(h_pmpcfg0) h.(h_pmpaddr0) h.(h_pmpaddr1) h.(h_pmpaddr2) h.(h_pmpaddr3) h.(h_tw) v.

  Definition of_hw (h: HW) : PrivRegs :=
    mkPrivRegs h.(h_mscratch) h.(h_mepc) h.(h_mtval)
               (Z.shiftl h.(h_mtvec) (-2)) (bitSlice h.(h_mtvec) 0 2)
               (bitSlice h.(h_mcause) 0 (32 - 1)) (bitSlice h.(h_mcause) (32 - 1) 32)
               h.(h_mie) h.(h_mpie) h.(h_mpp) h.(h_mtie) h.(h_msie) h.(h_meie) h.(h_msip)
         h.(h_pmpcfg0) h.(h_pmpaddr0) h.(h_pmpaddr1) h.(h_pmpaddr2) h.(h_pmpaddr3) h.(h_tw) h.(h_mprv).

  Definition u32 (x: Z) : Prop := 0 <= x < 2 ^ width.

  (** Invariant : mots de 32 bits, [mepc] aligné, bits de [mstatus], [mie] et [mip] légaux. *)
  Definition hw_ok (h: HW) : Prop :=
    u32 h.(h_mscratch) /\ u32 h.(h_mtvec) /\ u32 h.(h_mepc) /\ Z.land h.(h_mepc) 3 = 0 /\
    u32 h.(h_mcause) /\ u32 h.(h_mtval) /\
    (h.(h_mie) = 0 \/ h.(h_mie) = 1) /\ (h.(h_mpie) = 0 \/ h.(h_mpie) = 1) /\
    (h.(h_mpp) = 0 \/ h.(h_mpp) = 3) /\
    (h.(h_mtie) = 0 \/ h.(h_mtie) = 1) /\ (h.(h_msie) = 0 \/ h.(h_msie) = 1) /\
    (h.(h_meie) = 0 \/ h.(h_meie) = 1) /\ (h.(h_msip) = 0 \/ h.(h_msip) = 1) /\
    u32 h.(h_pmpcfg0) /\ u32 h.(h_pmpaddr0) /\ u32 h.(h_pmpaddr1) /\ u32 h.(h_pmpaddr2) /\ u32 h.(h_pmpaddr3) /\
    (h.(h_tw) = 0 \/ h.(h_tw) = 1) /\ (h.(h_mprv) = 0 \/ h.(h_mprv) = 1).   (* isa-conf2 *)

  Local Notation cMScratch := (riscv.Spec.CSR.MScratch).
  Local Notation cMTVec := (riscv.Spec.CSR.MTVec).
  Local Notation cMEPC := (riscv.Spec.CSR.MEPC).
  Local Notation cMCause := (riscv.Spec.CSR.MCause).
  Local Notation cMTVal := (riscv.Spec.CSR.MTVal).
  Local Notation cCycle := (riscv.Spec.CSR.Cycle).
  Local Notation cTime := (riscv.Spec.CSR.Time).
  Local Notation cInstRet := (riscv.Spec.CSR.InstRet).
  Local Notation cMHartID := (riscv.Spec.CSR.MHartID).
  Local Notation cMISA := (riscv.Spec.CSR.MISA).
  Local Notation cUStatus := (riscv.Spec.CSR.UStatus).
  Local Notation cUIE := (riscv.Spec.CSR.UIE).
  Local Notation cUTVec := (riscv.Spec.CSR.UTVec).
  Local Notation cUScratch := (riscv.Spec.CSR.UScratch).
  Local Notation cUEPC := (riscv.Spec.CSR.UEPC).
  Local Notation cUCause := (riscv.Spec.CSR.UCause).
  Local Notation cUTVal := (riscv.Spec.CSR.UTVal).
  Local Notation cUIP := (riscv.Spec.CSR.UIP).
  Local Notation cInvalidCSR := (riscv.Spec.CSR.InvalidCSR).
  Local Notation cMStatus := (riscv.Spec.CSR.MStatus).
  Local Notation cMIE := (riscv.Spec.CSR.MIE).
  Local Notation cMIP := (riscv.Spec.CSR.MIP).
  Local Notation cPMPCfg0 := (riscv.Spec.CSR.PMPCfg0).
  Local Notation cPMPAddr0 := (riscv.Spec.CSR.PMPAddr0).
  Local Notation cPMPAddr1 := (riscv.Spec.CSR.PMPAddr1).
  Local Notation cPMPAddr2 := (riscv.Spec.CSR.PMPAddr2).
  Local Notation cPMPAddr3 := (riscv.Spec.CSR.PMPAddr3).
  Local Notation cSStatus := (riscv.Spec.CSR.SStatus).
  Local Notation cSIE := (riscv.Spec.CSR.SIE).
  Local Notation cSIP := (riscv.Spec.CSR.SIP).
  Local Notation cSEDeleg := (riscv.Spec.CSR.SEDeleg).
  Local Notation cSIDeleg := (riscv.Spec.CSR.SIDeleg).
  Local Notation cMCounterEn := (riscv.Spec.CSR.MCounterEn).
  Local Notation cMCycle := (riscv.Spec.CSR.MCycle).
  Local Notation cMInstRet := (riscv.Spec.CSR.MInstRet).
  Local Notation cMHPM3 := (riscv.Spec.CSR.MHPMCounter3).
  Local Notation cMHPM4 := (riscv.Spec.CSR.MHPMCounter4).
  Local Notation cMHPM5 := (riscv.Spec.CSR.MHPMCounter5).
  Local Notation cMHPM6 := (riscv.Spec.CSR.MHPMCounter6).
  Local Notation cMHPM7 := (riscv.Spec.CSR.MHPMCounter7).
  Local Notation cMHPM8 := (riscv.Spec.CSR.MHPMCounter8).
  Local Notation cMHPM9 := (riscv.Spec.CSR.MHPMCounter9).
  Local Notation cMHPM10 := (riscv.Spec.CSR.MHPMCounter10).
  Local Notation cMHPM11 := (riscv.Spec.CSR.MHPMCounter11).
  Local Notation cMHPM12 := (riscv.Spec.CSR.MHPMCounter12).
  Local Notation cMHPM13 := (riscv.Spec.CSR.MHPMCounter13).
  Local Notation cMHPM14 := (riscv.Spec.CSR.MHPMCounter14).
  Local Notation cMHPM15 := (riscv.Spec.CSR.MHPMCounter15).
  Local Notation cMHPM16 := (riscv.Spec.CSR.MHPMCounter16).
  Local Notation cMHPM17 := (riscv.Spec.CSR.MHPMCounter17).
  Local Notation cMHPM18 := (riscv.Spec.CSR.MHPMCounter18).
  Local Notation cMHPM19 := (riscv.Spec.CSR.MHPMCounter19).
  Local Notation cMHPM20 := (riscv.Spec.CSR.MHPMCounter20).
  Local Notation cMHPM21 := (riscv.Spec.CSR.MHPMCounter21).
  Local Notation cMHPM22 := (riscv.Spec.CSR.MHPMCounter22).
  Local Notation cMHPM23 := (riscv.Spec.CSR.MHPMCounter23).
  Local Notation cMHPM24 := (riscv.Spec.CSR.MHPMCounter24).
  Local Notation cMHPM25 := (riscv.Spec.CSR.MHPMCounter25).
  Local Notation cMHPM26 := (riscv.Spec.CSR.MHPMCounter26).
  Local Notation cMHPM27 := (riscv.Spec.CSR.MHPMCounter27).
  Local Notation cMHPM28 := (riscv.Spec.CSR.MHPMCounter28).
  Local Notation cMHPM29 := (riscv.Spec.CSR.MHPMCounter29).
  Local Notation cMHPM30 := (riscv.Spec.CSR.MHPMCounter30).
  Local Notation cMHPM31 := (riscv.Spec.CSR.MHPMCounter31).

  (** Les CSR du cœur (classe [CFive], nom historique : ils sont huit depuis A3.0). *)
  Definition five (c: CSR) : Prop :=
    c = cMScratch \/ c = cMTVec \/ c = cMEPC \/ c = cMCause \/ c = cMTVal \/
    c = cMStatus \/ c = cMIE \/ c = cMIP \/
    c = cPMPCfg0 \/ c = cPMPAddr0 \/ c = cPMPAddr1 \/ c = cPMPAddr2 \/ c = cPMPAddr3.

  (** [mstatus], [mie] et [mip] vus comme des mots de 32 bits : les champs mémorisés à leur place
      (MIE bit 3, MPIE bit 7, MPP bits 12:11 ; MSIE/MSIP bit 3, MTIE bit 7, MEIE bit 11), tout le
      reste à 0 (D7). *)
  Definition mstatus_word (h: HW) : Z :=   (* isa-conf2 : TW, bit 21 ; MPRV, bit 17 (lot C) *)
    Z.lor (Z.lor (Z.lor (Z.lor (Z.shiftl h.(h_mpp) 11) (Z.shiftl h.(h_mpie) 7)) (Z.shiftl h.(h_mie) 3)) (Z.shiftl h.(h_tw) 21))
          (Z.shiftl h.(h_mprv) 17).
  Definition mie_word (h: HW) : Z :=
    Z.lor (Z.lor (Z.shiftl h.(h_msie) 3) (Z.shiftl h.(h_mtie) 7)) (Z.shiftl h.(h_meie) 11).
  Definition mip_word (h: HW) : Z := Z.shiftl h.(h_msip) 3.

  (** Filtre WARL de [MPP] : seules les valeurs 0 (U) et 3 (M) sont acceptées, sinon le champ
      garde sa valeur (comme [set_mpp]). *)
  Definition mpp_filter (cur p: Z) : Z := if orb (Z.eqb p 0) (Z.eqb p 3) then p else cur.

  Definition csr_get (h: HW) (c: CSR) : Z :=
    match c with
    | cMScratch => h.(h_mscratch)
    | cMTVec => h.(h_mtvec)
    | cMEPC => h.(h_mepc)
    | cMCause => h.(h_mcause)
    | cMTVal => h.(h_mtval)
    | cMStatus => mstatus_word h
    | cMIE => mie_word h
    | cMIP => mip_word h
    | cPMPCfg0 => h.(h_pmpcfg0)
    | cPMPAddr0 => h.(h_pmpaddr0)
    | cPMPAddr1 => h.(h_pmpaddr1)
    | cPMPAddr2 => h.(h_pmpaddr2)
    | cPMPAddr3 => h.(h_pmpaddr3)
    | _ => 0
    end.

  Definition csr_set (h: HW) (c: CSR) (v: Z) : HW :=
    match c with
    | cMScratch => hs_mscratch h v
    | cMTVec => hs_mtvec h (Z.land v (-4))   (* isa-conf : mode direct seul, MODE relu 0 *)
    | cMEPC => hs_mepc h (Z.land v (-4))
    | cMCause => hs_mcause h v
    | cMTVal => hs_mtval h v
    | cMStatus => hs_mprv (hs_tw (hs_mie (hs_mpie (hs_mpp h (mpp_filter h.(h_mpp) (bitSlice v 11 13))) (bitSlice v 7 8)) (bitSlice v 3 4))
                                 (bitSlice v 21 22))   (* isa-conf2 : TW écrivable *)
                        (bitSlice v 17 18)             (* isa-conf2 lot C : MPRV écrivable *)
    | cMIE => hs_msie (hs_mtie (hs_meie h (bitSlice v 11 12)) (bitSlice v 7 8)) (bitSlice v 3 4)
    | cMIP => h                              (* isa-conf : MSIP en lecture seule *)
    | cPMPCfg0 => hs_pmpcfg0 h (pmp_legal v)  (* isa-conf : W sans R légalisé *)
    | cPMPAddr0 => hs_pmpaddr0 h v
    | cPMPAddr1 => hs_pmpaddr1 h v
    | cPMPAddr2 => hs_pmpaddr2 h v
    | cPMPAddr3 => hs_pmpaddr3 h v
    | _ => h
    end.

  (** Classes des CSR de la spécification, par constructeur de [lookupCSR].  [COnes] : lecture d'une constante,
      écriture sans effet ; c'est [misa] (0x40101100, [ones_val]).  [CZero] : lecture 0, écriture sans effet.
      isa-conf : une adresse que [csr_exists] (patches/riscv-coq/0004, la carte du modèle Sail) ne connaît pas lève
      une instruction illégale avant toute lecture ([perm_trap]) ; les CSR existantes sont donc de classe [CFive],
      [COnes] ou [CZero], et celles que riscv-coq lisait -1 (sans champ, [mhpmcounter3..31]) se lisent désormais 0,
      comme [mcounteren], [mcycle] et [minstret] (champs figés). *)
  Inductive ccls := CFive | CTrap | CZero | COnes | CFree.

  Definition ccls_of (c: CSR) : ccls :=
    match c with
    | cMScratch | cMTVec | cMEPC | cMCause | cMTVal | cMStatus | cMIE | cMIP
    | cPMPCfg0 | cPMPAddr0 | cPMPAddr1 | cPMPAddr2 | cPMPAddr3 => CFive
    | cCycle | cTime | cInstRet => CTrap
    | cMISA => COnes
    | cMHartID | cSStatus | cSIE | cSIP
    | cUStatus | cUIE | cUTVec | cUScratch | cUEPC | cUCause | cUTVal | cUIP | cInvalidCSR | cSEDeleg | cSIDeleg
    | cMCounterEn | cMCycle | cMInstRet
    | cMHPM3 | cMHPM4 | cMHPM5 | cMHPM6 | cMHPM7 | cMHPM8 | cMHPM9 | cMHPM10 | cMHPM11 | cMHPM12 | cMHPM13 | cMHPM14 | cMHPM15 | cMHPM16 | cMHPM17 | cMHPM18 | cMHPM19 | cMHPM20 | cMHPM21 | cMHPM22 | cMHPM23 | cMHPM24 | cMHPM25 | cMHPM26 | cMHPM27 | cMHPM28 | cMHPM29 | cMHPM30 | cMHPM31 => CZero
    | _ => CFree
    end.

  (** Constante lue d'une CSR de classe [COnes] : [misa] vaut 0x40101100 (MXL = 1, extensions I et M, mode U). *)
  Definition ones_val (c: CSR) : Z :=
    match c with
    | cMISA => 1074794752
    | _ => -1
    end.

  Definition cread (cl: ccls) (h: HW) (c: CSR) : word :=
    match cl with
    | CFive => ZToReg (csr_get h c)
    | COnes => ZToReg (ones_val c)
    | _ => ZToReg 0
    end.

  Definition cwrite (cl: ccls) (h: HW) (c: CSR) (v: Z) : HW :=
    match cl with
    | CFive => csr_set h c v
    | _ => h
    end.

  (** ** Résultat d'une instruction privilégiée *)

  (** [o_npc = Some p] : l'instruction a appelé [setPC p] (saut, trap ou [mret]). *)
  Record Out := mkOut {
    o_regs: Registers; o_h: HW; o_md: PrivMode; o_npc: option word; o_tr: bool;
  }.

  (** Le trap d'info [info] (A2.2 : cause 0, [mtval] = cible du saut) ; [trap_hw] est le cas [info = 0]. *)
  Definition trap_hw_i (h: HW) (md: PrivMode) (pc cause info: Z) : HW :=
    mkHW h.(h_mscratch) h.(h_mtvec) (Z.land pc (-4)) cause info 0 h.(h_mie) (encodePrivMode md)
         h.(h_mtie) h.(h_msie) h.(h_meie) h.(h_msip)
         h.(h_pmpcfg0) h.(h_pmpaddr0) h.(h_pmpaddr1) h.(h_pmpaddr2) h.(h_pmpaddr3) h.(h_tw) h.(h_mprv).
  Definition trap_hw (h: HW) (md: PrivMode) (pc cause: Z) : HW := trap_hw_i h md pc cause 0.

  Definition trap_target (h: HW) : word := ZToReg (Z.shiftl h.(h_mtvec) (-2) * 4).

  Definition trap_out_i (h: HW) (md: PrivMode) (pc: word) (cause info: Z) (regs: Registers) : Out :=
    mkOut regs (trap_hw_i h md (regToZ_unsigned pc) cause info) Machine (Some (trap_target h)) true.
  Definition trap_out (h: HW) (md: PrivMode) (pc: word) (cause: Z) (regs: Registers) : Out :=
    trap_out_i h md pc cause 0 regs.

  (** État final de la plateforme : [m] et [mc] sont la machine et les métriques après la
      recherche d'instruction et les événements de fuite, avant l'exécution. *)
  Definition apply_out (o: Out) (m: RiscvMachine) (mc: MetricLog) : MPrivMachine :=
    let m1 := RiscvMachine.withRegs o.(o_regs) m in
    match o.(o_npc) with
    | Some p => sP (updatePc (RiscvMachine.withNextPc p m1)) (addMetricInstructions 1 (addMetricJumps 1 mc))
                   (of_hw o.(o_h)) o.(o_md)
    | None => sP (updatePc m1) (addMetricInstructions 1 mc) (of_hw o.(o_h)) o.(o_md)
    end.

  Lemma bitSlice_small_lo x n : 0 <= x < 2 ^ n -> 0 <= n -> bitSlice x 0 n = x.
  Proof.
    intros H Hn. rewrite bitSlice_alt by lia. rewrite Z.pow_0_r, Z.div_1_r, Z.sub_0_r. apply Z.mod_small. exact H.
  Qed.

  Lemma bitSlice_small_hi x n m : 0 <= x < 2 ^ n -> n <= m -> 0 <= n -> bitSlice x n m = 0.
  Proof.
    intros H Hnm Hn. rewrite bitSlice_alt by lia. rewrite (Z.div_small x (2 ^ n)) by exact H.
    apply Z.mod_0_l. apply Z.pow_nonzero; lia.
  Qed.

  Lemma trap_final_hw_i h md pc code info :
    0 <= code < 2 ^ 31 ->
    trap_final md (raise_regs (of_hw h) pc code info) = of_hw (trap_hw_i h md pc code info).
  Proof.
    intros Hc. cbv [trap_final raise_regs of_hw trap_hw_i].
    cbn [set_mcc set_mepc set_mpie set_mpp set_mtval r_mscratch r_mepc r_mtval r_mtvb r_mtvm r_mcc r_mci r_mie
         r_mpie r_mpp r_mtie r_msie r_meie r_msip r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3 h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp
         h_mtie h_msie h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3].
    change (32 - 1) with 31.
    rewrite (bitSlice_small_lo code 31 Hc ltac:(lia)), (bitSlice_small_hi code 31 32 Hc ltac:(lia) ltac:(lia)).
    reflexivity.
  Qed.

  (** ** Interruptions (A3.1) : l'entrée est un trap de cause [2^31 + 3] et d'info nulle. *)

  Definition irq_out (h: HW) (md: PrivMode) (pc: word) (regs: Registers) : Out :=
    trap_out_i h md pc (irq_mcause (of_hw h)) 0 regs.

  Lemma irq_code_cases r : irq_code r = 3 \/ irq_code r = 7.
  Proof.
    cbv [irq_code].
    destruct (andb (Z.eqb r.(r_msie) 1) (Z.eqb r.(r_msip) 1)).
    - left. reflexivity.
    - right. reflexivity.
  Qed.

  Lemma irq_mcause_bounds r : 0 <= irq_mcause r < 4294967296.
  Proof.
    cbv [irq_mcause]. destruct (irq_code_cases r) as [E | E]; rewrite E; change (2 ^ 31) with 2147483648; lia.
  Qed.

  Lemma irq_final_hw h md pc :
    irq_final md pc (of_hw h) = of_hw (trap_hw_i h md pc (irq_mcause (of_hw h)) 0).
  Proof.
    cbv [irq_final of_hw trap_hw_i irq_mcause irq_code]. cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp
         h_mtie h_msie h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3 r_mscratch r_mepc r_mtval r_mtvb r_mtvm r_mcc r_mci r_mie r_mpie r_mpp
         r_mtie r_msie r_meie r_msip r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3].
    change (32 - 1) with 31.
    match goal with |- context [if ?c then _ else _] => destruct c end.
    - replace (bitSlice (2 ^ 31 + 3) 0 31) with 3 by (vm_compute; reflexivity).
      replace (bitSlice (2 ^ 31 + 3) 31 32) with 1 by (vm_compute; reflexivity).
      reflexivity.
    - replace (bitSlice (2 ^ 31 + 7) 0 31) with 7 by (vm_compute; reflexivity).
      replace (bitSlice (2 ^ 31 + 7) 31 32) with 1 by (vm_compute; reflexivity).
      reflexivity.
  Qed.

  Lemma irq_entry_apply (m: RiscvMachine) mc h md :
    irq_entry (sP m mc (of_hw h) md)
    = apply_out (irq_out h md m.(RiscvMachine.getPc) m.(RiscvMachine.getRegs)) m mc.
  Proof.
    destruct m as [regs pc npc mem xa log trace].
    cbv [irq_entry apply_out irq_out trap_out_i o_npc o_h o_md o_regs].
    cbn -[irq_final irq_mcause of_hw trap_hw_i].
    rewrite irq_final_hw. reflexivity.
  Qed.

  Lemma elim_raise_hw {A} (isInt code info: word) m mc h md postF postA :
    mcomp_sat_priv (raiseExceptionWithInfo isInt code info : M A) (sP m mc (of_hw h) md) postF postA ->
    (regToZ_unsigned info = 0 /\
     (regToZ_unsigned code = 2 \/ regToZ_unsigned code = 3 \/ regToZ_unsigned code = 8
      \/ regToZ_unsigned code = 11) /\
     postA (apply_out (trap_out h md m.(RiscvMachine.getPc) (regToZ_unsigned code) m.(RiscvMachine.getRegs)) m mc))
    \/
    (regToZ_unsigned code = 0 /\ regToZ_unsigned info mod 4 <> 0 /\
     postA (apply_out (trap_out_i h md m.(RiscvMachine.getPc) 0 (regToZ_unsigned info) m.(RiscvMachine.getRegs)) m mc))
    \/
    (regToZ_unsigned code = 2 /\ memop (regToZ_unsigned info) = false /\
     postA (apply_out (trap_out_i h md m.(RiscvMachine.getPc) 2 (regToZ_unsigned info) m.(RiscvMachine.getRegs)) m mc)).
  Proof.
    intros H. apply elim_raise_regs in H. destruct H as [Htrap H].
    cbv [trap_ok raise_regs set_mcc set_mepc set_mpie set_mpp set_mtval] in Htrap.
    cbn in Htrap.
    destruct Htrap as [[Hi0 Hc0] | [[Hc0 Hi0] | [Hc0 Hm]]].
    - left.
      assert (Hi: regToZ_unsigned info = 0) by exact Hi0.
      assert (Hc: regToZ_unsigned code = 2 \/ regToZ_unsigned code = 3 \/ regToZ_unsigned code = 8
                  \/ regToZ_unsigned code = 11) by exact Hc0.
      assert (Hr: 0 <= regToZ_unsigned code < 2 ^ 31) by (destruct Hc as [E|[E|[E|E]]]; rewrite E; lia).
      rewrite Hi in H.
      rewrite (trap_final_hw_i h md _ _ 0 Hr) in H.
      refine (conj Hi (conj Hc _)).
      destruct m as [regs pc npc mem xaddrs log trace].
      exact H.
    - right; left.
      assert (Hc: regToZ_unsigned code = 0) by exact Hc0.
      assert (Hi: regToZ_unsigned info mod 4 <> 0) by exact Hi0.
      assert (Hr: 0 <= regToZ_unsigned code < 2 ^ 31) by (rewrite Hc; lia).
      rewrite (trap_final_hw_i h md _ _ _ Hr) in H.
      refine (conj Hc (conj Hi _)).
      rewrite Hc in H.
      destruct m as [regs pc npc mem xaddrs log trace].
      exact H.
    - right; right.
      assert (Hc: regToZ_unsigned code = 2) by exact Hc0.
      assert (Hm': memop (regToZ_unsigned info) = false) by exact Hm.
      assert (Hr: 0 <= regToZ_unsigned code < 2 ^ 31) by (rewrite Hc; lia).
      rewrite (trap_final_hw_i h md _ _ _ Hr) in H.
      refine (conj Hc (conj Hm' _)).
      rewrite Hc in H.
      destruct m as [regs pc npc mem xaddrs log trace].
      exact H.
  Qed.

  (** Cas où l'appelant sait que la cause n'est pas 0 et que l'info est nulle ([raiseException]). *)
  Lemma elim_raise_hw_nz {A} (isInt code: word) m mc h md postF postA :
    regToZ_unsigned code <> 0 ->
    mcomp_sat_priv (raiseExceptionWithInfo isInt code (ZToReg 0) : M A) (sP m mc (of_hw h) md) postF postA ->
    regToZ_unsigned (ZToReg 0 : word) = 0 /\
    (regToZ_unsigned code = 2 \/ regToZ_unsigned code = 3 \/ regToZ_unsigned code = 8
     \/ regToZ_unsigned code = 11) /\
    postA (apply_out (trap_out h md m.(RiscvMachine.getPc) (regToZ_unsigned code) m.(RiscvMachine.getRegs)) m mc).
  Proof.
    intros Hnz H. apply elim_raise_hw in H.
    assert (Hz: regToZ_unsigned (ZToReg 0 : word) = 0) by (apply regToZ_ZToReg_small; rewrite Hw; lia).
    destruct H as [H | [[Hc _] | [Hc [Hm H]]]].
    - exact H.
    - contradiction.
    - refine (conj Hz (conj (or_introl Hc) _)). rewrite Hz in H. rewrite Hc. exact H.
  Qed.

  (** ** Accès aux CSR par classe *)

  Lemma five_of_cls c : ccls_of c = CFive -> five c.
  Proof. destruct c; cbn [ccls_of]; intro Hc; try discriminate Hc; unfold five; auto 20. Qed.

  Lemma ZToReg_mod z1 z2 : z1 mod 2 ^ width = z2 mod 2 ^ width -> (ZToReg z1 : word) = ZToReg z2.
  Proof.
    intros H. cbv [ZToReg MachineWidth_XLEN]. apply Zmod.unsigned_inj.
    rewrite !Zmod.unsigned_of_Z. exact H.
  Qed.

  (** Boucle de réduction d'une lecture de CSR : [Bind], [Return], champs mémorisés ou figés. *)
  Ltac getloop :=
    repeat first
      [ rewrite sat_bind
      | rewrite sat_ret
      | (rewrite sat_get_const by reflexivity; cbn beta)
      | (progress cbn [Z.eqb Pos.eqb Z.gtb Z.compare Pos.compare Pos.compare_cont]) ].

  (** Boucle générale : lectures et écritures de champs mémorisés ou figés. *)
  Ltac fzloop :=
    repeat first
      [ rewrite sat_bind
      | rewrite sat_ret
      | (rewrite sat_get_const by reflexivity; cbn beta)
      | (progress cbn [Z.eqb Pos.eqb Z.gtb Z.compare Pos.compare Pos.compare_cont])
      | (rewrite sat_set_ign by reflexivity; cbn beta)
      | (rewrite sat_set_mpp; cbn beta) | (rewrite sat_set_mpie; cbn beta) | (rewrite sat_set_mie; cbn beta)
      | (rewrite sat_set_mtie; cbn beta) | (rewrite sat_set_msie; cbn beta) | (rewrite sat_set_meie; cbn beta)
      | (rewrite sat_set_msip; cbn beta) | (rewrite sat_set_tw; cbn beta) | (rewrite sat_set_mprv; cbn beta) ].

  Lemma sat_getCSR_five c h m mc md postF postA :
    five c -> hw_ok h ->
    mcomp_sat_priv (CSRSpec.getCSR c) (sP m mc (of_hw h) md) postF postA <->
    postF (ZToReg (csr_get h c)) (sP m mc (of_hw h) md).
  Proof.
    intros Hc Hok. pose proof Hok as Hok0. destruct Hok as (_ & _ & _ & _ & Hmc & _).
    cbv [CSRSpec.getCSR]. rewrite sat_bind.
    destruct Hc as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]]]]; cbn [CSRGetSet.getCSR csr_get].
    - rewrite sat_get_mscratch, sat_ret. reflexivity.
    - rewrite sat_bind, sat_get_mtvb, sat_bind, sat_get_mtvm, sat_ret.
      cbv [of_hw r_mtvb r_mtvm].
      replace (Z.lor (Z.shiftl (Z.shiftl h.(h_mtvec) (-2)) 2) (bitSlice h.(h_mtvec) 0 2)) with h.(h_mtvec).
      + reflexivity.
      + unfold bitSlice. Z.bitblast.
    - rewrite sat_get_mepc, sat_ret. reflexivity.
    - cbv [Spec.Machine.getXLEN].
      rewrite sat_bind, sat_bind, sat_get_mxl. cbn [Z.eqb Pos.eqb].
      rewrite sat_ret, sat_bind, sat_get_mcc, sat_bind, sat_get_mci, sat_ret.
      cbv [of_hw r_mcc r_mci].
      replace (Z.lor (Z.shiftl (bitSlice h.(h_mcause) (32 - 1) 32) (32 - 1)) (bitSlice h.(h_mcause) 0 (32 - 1)))
        with h.(h_mcause).
      + reflexivity.
      + assert (Hhi: forall l, 32 <= l -> Z.testbit (h_mcause h) l = false).
        { intros l Hl. destruct Hmc as [Hc0 Hc1]. rewrite Hw in Hc1.
          destruct (Z.eq_dec (h_mcause h) 0) as [E|E]; [rewrite E; apply Z.testbit_0_l|].
          apply Z.bits_above_log2; [exact Hc0|].
          apply Z.log2_lt_pow2; [lia|].
          eapply Z.lt_le_trans; [exact Hc1|].
          apply Z.pow_le_mono_r; lia. }
        change (32 - 1) with 31. unfold bitSlice. Z.bitblast.
        rewrite Hhi by lia. reflexivity.
    - rewrite sat_get_mtval, sat_ret. reflexivity.
    - (* mstatus *)
      cbv [CSRGetSet.getCSR_SStatus Spec.Machine.getXLEN]. getloop.
      cbn [of_hw r_mie r_mpie r_mpp r_tw r_mprv].
      match goal with |- (?pf ?x ?s <-> ?pf ?y ?s) =>
        assert (Ex: x = y); [| rewrite Ex; reflexivity] end.
      apply ZToReg_mod. rewrite Hw.
      destruct Hok0 as (_ & _ & _ & _ & _ & _ & O7 & O8 & O9 & _ & _ & _ & _ & _ & _ & _ & _ & _ & O19 & O20).
      cbv [mstatus_word].
      destruct O7 as [E7 | E7], O8 as [E8 | E8], O9 as [E9 | E9], O19 as [E19 | E19], O20 as [E20 | E20];
        rewrite E7, E8, E9, E19, E20; vm_compute; reflexivity.
    - (* mie *)
      getloop.
      cbn [of_hw r_mtie r_msie r_meie].
      match goal with |- (?pf ?x ?s <-> ?pf ?y ?s) =>
        assert (Ex: x = y); [| rewrite Ex; reflexivity] end.
      apply ZToReg_mod. rewrite Hw.
      destruct Hok0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & O10 & O11 & O12 & _).
      cbv [mie_word].
      destruct O10 as [E10 | E10], O11 as [E11 | E11], O12 as [E12 | E12]; rewrite E10, E11, E12; vm_compute; reflexivity.
    - (* mip *)
      getloop.
      cbn [of_hw r_msip].
      match goal with |- (?pf ?x ?s <-> ?pf ?y ?s) =>
        assert (Ex: x = y); [| rewrite Ex; reflexivity] end.
      apply ZToReg_mod. rewrite Hw.
      destruct Hok0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & O13 & _).
      cbv [mip_word].
      destruct O13 as [E13 | E13]; rewrite E13; vm_compute; reflexivity.
    - rewrite sat_get_pmpcfg0, sat_ret. reflexivity.
    - rewrite sat_get_pmpaddr0, sat_ret. reflexivity.
    - rewrite sat_get_pmpaddr1, sat_ret. reflexivity.
    - rewrite sat_get_pmpaddr2, sat_ret. reflexivity.
    - rewrite sat_get_pmpaddr3, sat_ret. reflexivity.
  Qed.

  (** isa-conf2 : [set_tw] est [hs_tw] vu par [of_hw]. *)
  Lemma of_hw_set_tw h t : set_tw (of_hw h) t = of_hw (hs_tw h t).
  Proof. reflexivity. Qed.
  Lemma of_hw_set_mprv h t : set_mprv (of_hw h) t = of_hw (hs_mprv h t).
  Proof. reflexivity. Qed.

  (** [set_mpp] est le filtre WARL de [mpp_filter] appliqué au champ. *)
  Lemma of_hw_set_mpp h p : set_mpp (of_hw h) p = of_hw (hs_mpp h (mpp_filter h.(h_mpp) p)).
  Proof.
    cbv [set_mpp mpp_filter]. destruct (orb (Z.eqb p 0) (Z.eqb p 3)); reflexivity.
  Qed.

  Lemma sat_setCSR_five c w h m mc md postF postA :
    five c ->
    mcomp_sat_priv (CSRSpec.setCSR c w) (sP m mc (of_hw h) md) postF postA <->
    postF tt (sP m mc (of_hw (csr_set h c (regToZ_unsigned w))) md).
  Proof.
    intros Hc. cbv [CSRSpec.setCSR].
    destruct Hc as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]]]]; cbn [CSRGetSet.setCSR csr_set].
    - rewrite sat_set_mscratch. reflexivity.
    - rewrite sat_bind, sat_set_mtvm, sat_set_mtvb.
      (* isa-conf : MODE relu 0 ; la base est celle de l'adresse alignée *)
      match goal with |- (_ <-> postF tt (sP m mc ?y md)) =>
        replace y with (set_mtvb (set_mtvm (of_hw h) 0) (Z.shiftl (regToZ_unsigned w) (-2))); [reflexivity |] end.
      cbv [set_mtvb set_mtvm of_hw hs_mtvec]. cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp
        h_mtie h_msie h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3
        r_mscratch r_mepc r_mtval r_mtvb r_mtvm r_mcc r_mci r_mie r_mpie r_mpp r_mtie r_msie r_meie r_msip
        r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3].
      destruct (mtvec_align (regToZ_unsigned w)) as [E1 E2]. rewrite E1, E2. reflexivity.
    - rewrite sat_set_mepc. reflexivity.
    - cbv [Spec.Machine.getXLEN].
      rewrite sat_bind, sat_bind, sat_get_mxl. cbn [Z.eqb Pos.eqb].
      rewrite sat_ret, sat_bind, sat_set_mcc, sat_set_mci. reflexivity.
    - rewrite sat_set_mtval. reflexivity.
    - (* mstatus *)
      cbv [CSRGetSet.setCSR_SStatus CSRGetSet.getCSR_SStatus Spec.Machine.getXLEN].
      fzloop.
      rewrite ?of_hw_set_tw, ?of_hw_set_mprv, of_hw_set_mpp. reflexivity.
    - (* mie *)
      fzloop. reflexivity.
    - (* mip *)
      fzloop. reflexivity.
    - rewrite sat_set_pmpcfg0. reflexivity.
    - rewrite sat_set_pmpaddr0. reflexivity.
    - rewrite sat_set_pmpaddr1. reflexivity.
    - rewrite sat_set_pmpaddr2. reflexivity.
    - rewrite sat_set_pmpaddr3. reflexivity.
  Qed.

  (** Les CSR de classe [COnes] se lisent [ones_val c] : -1 pour les CSR sans champ, et pour [misa] la valeur
      de ses champs [MXL] et [Extensions] (0x40101100). *)
  Lemma sat_getCSR_ones c s postF postA :
    ccls_of c = COnes ->
    mcomp_sat_priv (CSRSpec.getCSR c) s postF postA <-> postF (ZToReg (ones_val c)) s.
  Proof.
    destruct s as [[m mc] r md].
    destruct c; cbn [ccls_of]; intro Hc; try discriminate Hc;
      cbv [CSRSpec.getCSR CSRGetSet.getCSR Spec.Machine.getXLEN ones_val];
      getloop;
      try (match goal with |- context [Z.lor ?a ?b] =>
             let v := eval vm_compute in (Z.lor a b) in change (Z.lor a b) with v end);
      reflexivity.
  Qed.

  (** Les CSR de classe [CZero] se lisent 0 : [mhartid] et les registres S absents ([sstatus],
      [sie], [sip]), dont tous les champs sont figés. *)
  Lemma sat_getCSR_zero c s postF postA :
    ccls_of c = CZero ->
    mcomp_sat_priv (CSRSpec.getCSR c) s postF postA <-> postF (ZToReg 0) s.
  Proof.
    destruct s as [[m mc] r md].
    destruct c; cbn [ccls_of]; intro Hc; try discriminate Hc;
      cbv [CSRSpec.getCSR CSRGetSet.getCSR CSRGetSet.getCSR_SStatus Spec.Machine.getXLEN];
      getloop; reflexivity.
  Qed.

  (** ... et leur écriture est sans effet. *)
  Lemma sat_setCSR_zero c w (K: M unit) s postF postA :
    ccls_of c = CZero ->
    mcomp_sat_priv (Bind (CSRSpec.setCSR c w) (fun _ => K)) s postF postA <-> mcomp_sat_priv K s postF postA.
  Proof.
    destruct s as [[m mc] r md].
    destruct c; cbn [ccls_of]; intro Hc; try discriminate Hc;
      cbv [CSRSpec.setCSR CSRGetSet.setCSR CSRGetSet.setCSR_SStatus CSRGetSet.getCSR_SStatus Spec.Machine.getXLEN];
      fzloop; reflexivity.
  Qed.

  Lemma setCSR_ones c w : ccls_of c = COnes -> (CSRSpec.setCSR c w : M unit) = Return tt.
  Proof. destruct c; cbn [ccls_of]; intro Hc; try discriminate Hc; reflexivity. Qed.

  (** Lire une CSR qui trappe ([cycle], [time], [instret]). *)
  Lemma elim_getCSR_trap c (K: word -> M unit) m mc h md postF postA :
    ccls_of c = CTrap ->
    mcomp_sat_priv (Bind (CSRSpec.getCSR c) K) (sP m mc (of_hw h) md) postF postA ->
    postA (apply_out (trap_out h md m.(RiscvMachine.getPc) 2 m.(RiscvMachine.getRegs)) m mc).
  Proof.
    intros Hc H.
    assert (Hg: (CSRSpec.getCSR c : M word) =
                Bind (raiseExceptionWithInfo (ZToReg 0) (ZToReg 2) (ZToReg 0) : M Z) (fun r => Return (ZToReg r)))
      by (destruct c; cbn [ccls_of] in Hc; try discriminate Hc; reflexivity).
    rewrite Hg in H. rewrite sat_bind, sat_bind in H.
    assert (E: regToZ_unsigned (ZToReg 2 : word) = 2) by (apply regToZ_ZToReg_small; rewrite Hw; lia).
    apply elim_raise_hw_nz in H; [| rewrite E; lia]. destruct H as (_ & _ & H).
    rewrite E in H. exact H.
  Qed.

  Lemma sat_get_none f m mc r md postF postA :
    regs_get r f = None ->
    mcomp_sat_priv (getCSRField f) (sP m mc r md) postF postA -> False.
  Proof. intros E H. rewrite sat_getCSRField in H. cbn [mpcsrs] in H. rewrite E in H. exact H. Qed.

  (** Les CSR « libres » : leur lecture touche un champ que la plateforme refuse. *)
  Lemma getCSR_free c m mc h md (postF: word -> _) postA :
    ccls_of c = CFree ->
    mcomp_sat_priv (CSRSpec.getCSR c) (sP m mc (of_hw h) md) postF postA -> False.
  Proof.
    destruct c; cbn [ccls_of]; intro Hc; try discriminate Hc;
      cbv [CSRSpec.getCSR CSRGetSet.getCSR CSRGetSet.getCSR_SStatus Spec.Machine.getXLEN]; intro H;
      rewrite sat_bind in H;
      repeat first
        [ rewrite sat_bind in H
        | rewrite sat_get_mxl in H; cbn beta in H; cbn [Z.eqb Pos.eqb] in H
        | rewrite sat_get_mode in H; cbn beta in H
        | rewrite sat_ret in H; cbn beta in H
        | (rewrite sat_get_const in H by reflexivity; cbn beta in H; cbv [when] in H; cbn [Z.eqb Pos.eqb] in H)
        | (refine (sat_get_none _ _ _ _ _ _ _ _ H); reflexivity) ].
    all: (match goal with H : mcomp_sat_priv ?m _ _ _ |- _ => idtac "HYP:" m end; fail "reste").
  Qed.

  Lemma elim_getCSR_k c (K: word -> M unit) m mc h md postF postA :
    hw_ok h ->
    mcomp_sat_priv (Bind (CSRSpec.getCSR c) K) (sP m mc (of_hw h) md) postF postA ->
    match ccls_of c with
    | CFive | COnes | CZero =>
        mcomp_sat_priv (K (cread (ccls_of c) h c)) (sP m mc (of_hw h) md) postF postA
    | CTrap => postA (apply_out (trap_out h md m.(RiscvMachine.getPc) 2 m.(RiscvMachine.getRegs)) m mc)
    | CFree => False
    end.
  Proof.
    intros Hok H.
    destruct (ccls_of c) eqn:Ec.
    - rewrite sat_bind, (sat_getCSR_five c h) in H by (try apply five_of_cls; assumption).
      exact H.
    - exact (elim_getCSR_trap c K m mc h md postF postA Ec H).
    - rewrite sat_bind, (sat_getCSR_zero c _ _ _ Ec) in H. exact H.
    - rewrite sat_bind, (sat_getCSR_ones c _ _ _ Ec) in H. exact H.
    - exfalso. rewrite sat_bind in H. exact (getCSR_free c m mc h md _ _ Ec H).
  Qed.

  (** ** Permissions et instructions CSR *)

  (** Trap d'accès d'une instruction CSR : privilège insuffisant, écriture d'une CSR en lecture seule, ou (isa-conf)
      CSR inexistante ([ExecuteCSR.csr_exists], patches/riscv-coq/0004). *)
  Definition perm_trap (md: PrivMode) (isW: bool) (c12: Z) : bool :=
    orb (orb (PrivMode_ltb md (decodePrivMode (bitSlice c12 8 10))) (andb (Z.eqb (bitSlice c12 10 12) 3) isW))
        (negb (ExecuteCSR.csr_exists c12)).

  Local Notation trapA h md m mc cause :=
    (apply_out (trap_out h md m.(RiscvMachine.getPc) cause m.(RiscvMachine.getRegs)) m mc).

  Lemma elim_perm isW c12 (K: M unit) m mc h md postF postA :
    mcomp_sat_priv (Bind (ExecuteCSR.checkPermissions isW c12) (fun _ => K)) (sP m mc (of_hw h) md) postF postA ->
    if perm_trap md isW c12 then postA (trapA h md m mc 2)
    else mcomp_sat_priv K (sP m mc (of_hw h) md) postF postA.
  Proof.
    intros H. cbv [ExecuteCSR.checkPermissions] in H.
    rewrite sat_bind, sat_bind, sat_get_mode in H. cbv zeta in H. cbn beta in H.
    unfold perm_trap.
    destruct (orb (orb (PrivMode_ltb md (decodePrivMode (bitSlice c12 8 10)))
                       (andb (Z.eqb (bitSlice c12 10 12) 3) isW))
                  (negb (ExecuteCSR.csr_exists c12))) eqn:E.
    - cbv [when] in H. try rewrite E in H.
      unfold raiseException in H.
      assert (E2: regToZ_unsigned (ZToReg 2 : word) = 2) by (apply regToZ_ZToReg_small; rewrite Hw; lia).
      apply elim_raise_hw_nz in H; [| rewrite E2; lia]. destruct H as (_ & _ & H).
      rewrite E2 in H. exact H.
    - cbv [when] in H. try rewrite E in H. rewrite sat_ret in H. exact H.
  Qed.

  Lemma elim_setCSR_k c w (K: M unit) m mc h md postF postA :
    (ccls_of c = CFive \/ ccls_of c = COnes \/ ccls_of c = CZero) ->
    mcomp_sat_priv (Bind (CSRSpec.setCSR c w) (fun _ => K)) (sP m mc (of_hw h) md) postF postA ->
    mcomp_sat_priv K (sP m mc (of_hw (cwrite (ccls_of c) h c (regToZ_unsigned w))) md) postF postA.
  Proof.
    intros Hc H.
    destruct (ccls_of c) eqn:Ec; try (destruct Hc as [E|[E|E]]; discriminate E).
    - rewrite sat_bind, (sat_setCSR_five c w h) in H by (apply five_of_cls; exact Ec). exact H.
    - rewrite (sat_setCSR_zero c w K _ _ _ Ec) in H. exact H.
    - rewrite (setCSR_ones c w Ec) in H. exact H.
  Qed.

  Lemma elim_wrrd rd y m mc cs md postF postA :
    mcomp_sat_priv (when (negb (Z.eqb rd 0)) (setRegister rd y) : M unit) (sP m mc cs md) postF postA ->
    postF tt (sP (RiscvMachine.withRegs (if negb (Z.eqb rd 0) then setReg rd y m.(RiscvMachine.getRegs)
                                         else m.(RiscvMachine.getRegs)) m) mc cs md).
  Proof.
    intros H. cbv [when] in H.
    destruct (negb (Z.eqb rd 0)).
    - apply elim_setRegister in H. exact H.
    - rewrite sat_ret in H. destruct m. exact H.
  Qed.

  (** Les six formes de Zicsr. *)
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

  Definition csr_isw (ci: InstructionCSR) : bool :=
    match ci with
    | Csrrw _ _ _ | Csrrwi _ _ _ => true
    | Csrrs _ rs1 _ | Csrrc _ rs1 _ => negb (Z.eqb rs1 0)
    | Csrrsi _ z _ | Csrrci _ z _ => negb (Z.eqb z 0)
    | _ => false
    end.

  (** Registres et CSR après une instruction CSR qui ne trappe pas. *)
  Definition csr_nontrap (ci: InstructionCSR) (cl: ccls) (regs: Registers) (h: HW) : Registers * HW :=
    let c := lookupCSR (csr_addr_of ci) in
    let y := cread cl h c in
    match ci with
    | Csrrw rd rs1 _ => ((if negb (Z.eqb rd 0) then setReg rd y regs else regs),
                         cwrite cl h c (regToZ_unsigned (getReg regs rs1)))
    | Csrrs rd rs1 _ => (setReg rd y regs,
                         if negb (Z.eqb rs1 0)
                         then cwrite cl h c (regToZ_unsigned (or y (getReg regs rs1))) else h)
    | Csrrc rd rs1 _ => (setReg rd y regs,
                         if negb (Z.eqb rs1 0)
                         then cwrite cl h c (regToZ_unsigned (and y (lnot (getReg regs rs1)))) else h)
    | Csrrwi rd z _ => ((if negb (Z.eqb rd 0) then setReg rd y regs else regs),
                        cwrite cl h c (regToZ_unsigned (ZToReg z : word)))
    | Csrrsi rd z _ => (setReg rd y regs,
                        if negb (Z.eqb z 0)
                        then cwrite cl h c (regToZ_unsigned (or y (ZToReg z : word))) else h)
    | Csrrci rd z _ => (setReg rd y regs,
                        if negb (Z.eqb z 0)
                        then cwrite cl h c (regToZ_unsigned (and y (lnot (ZToReg z : word)))) else h)
    | _ => (regs, h)
    end.

  (** Ce que dit la sûreté de [execute ci] : un trap (permission ou lecture d'un compteur), ou
      l'effet sans trap sur les registres et les CSR. *)
  Definition csr_post (ci: InstructionCSR) (m: RiscvMachine) (mc: MetricLog) (h: HW) (md: PrivMode)
             (postF: unit -> MPrivMachine -> Prop) (postA: MPrivMachine -> Prop) : Prop :=
    let c12 := csr_addr_of ci in
    if perm_trap md (csr_isw ci) c12 then postA (trapA h md m mc 2)
    else match ccls_of (lookupCSR c12) with
         | CTrap => postA (trapA h md m mc 2)
         | CFree => False
         | cl => postF tt (sP (RiscvMachine.withRegs (fst (csr_nontrap ci cl m.(RiscvMachine.getRegs) h)) m) mc
                              (of_hw (snd (csr_nontrap ci cl m.(RiscvMachine.getRegs) h))) md)
         end.

  Lemma class_ok cl c : ccls_of c = cl -> (cl = CFive \/ cl = COnes \/ cl = CZero) ->
    (ccls_of c = CFive \/ ccls_of c = COnes \/ ccls_of c = CZero).
  Proof. intros E [H|[H|H]]; subst; auto. Qed.

  (** Queue d'une forme « lecture, écriture conditionnelle, écriture de rd » (csrrs/csrrc et
      variantes immédiates) : [wen] est la condition d'écriture. *)
  Lemma elim_cond_write (wen: bool) c w (K: M unit) m mc h md postF postA :
    (ccls_of c = CFive \/ ccls_of c = COnes \/ ccls_of c = CZero) ->
    mcomp_sat_priv (Bind (when wen (CSRSpec.setCSR c w)) (fun _ => K)) (sP m mc (of_hw h) md) postF postA ->
    mcomp_sat_priv K (sP m mc (of_hw (if wen then cwrite (ccls_of c) h c (regToZ_unsigned w) else h)) md) postF postA.
  Proof.
    intros Hc H. cbv [when] in H. destruct wen.
    - exact (elim_setCSR_k c w K m mc h md postF postA Hc H).
    - rewrite sat_bind, sat_ret in H. exact H.
  Qed.

  Lemma elim_csr_exec ci m mc h md postF postA :
    csr_form ci -> hw_ok h ->
    mcomp_sat_priv (ExecuteCSR.execute ci : M unit) (sP m mc (of_hw h) md) postF postA ->
    csr_post ci m mc h md postF postA.
  Proof.
    intros Hf Hok H. cbv [csr_post].
    destruct ci; try exact (False_rect _ Hf); cbn [csr_addr_of csr_isw]; cbv [ExecuteCSR.execute] in H.
    (* Csrrw *)
    - apply elim_perm in H.
      destruct (perm_trap md true csr12) eqn:Ep; [exact H|].
      rewrite sat_bind in H. apply elim_getRegister in H. cbn beta in H.
      apply elim_getCSR_k in H; [|exact Hok].
      destruct (ccls_of (lookupCSR csr12)) eqn:Ec; try exact H.
      all: (cbn beta in H;
            apply (elim_setCSR_k _ _ _ _ _ _ _ _ _ (class_ok _ _ Ec ltac:(auto))) in H;
            apply elim_wrrd in H; try rewrite Ec in H; cbv [csr_nontrap]; cbn [fst snd csr_addr_of]; exact H).
    (* Csrrs *)
    - apply elim_perm in H.
      destruct (perm_trap md (negb (Z.eqb rs1 0)) csr12) eqn:Ep; [exact H|].
      rewrite sat_bind in H. apply elim_getRegister in H. cbn beta in H.
      apply elim_getCSR_k in H; [|exact Hok].
      destruct (ccls_of (lookupCSR csr12)) eqn:Ec; try exact H.
      all: (cbn beta in H;
            apply (elim_cond_write _ _ _ _ _ _ _ _ _ _ (class_ok _ _ Ec ltac:(auto))) in H;
            apply elim_setRegister in H; try rewrite Ec in H; cbv [csr_nontrap]; cbn [fst snd csr_addr_of]; exact H).
    (* Csrrc *)
    - apply elim_perm in H.
      destruct (perm_trap md (negb (Z.eqb rs1 0)) csr12) eqn:Ep; [exact H|].
      rewrite sat_bind in H. apply elim_getRegister in H. cbn beta in H.
      apply elim_getCSR_k in H; [|exact Hok].
      destruct (ccls_of (lookupCSR csr12)) eqn:Ec; try exact H.
      all: (cbn beta in H;
            apply (elim_cond_write _ _ _ _ _ _ _ _ _ _ (class_ok _ _ Ec ltac:(auto))) in H;
            apply elim_setRegister in H; try rewrite Ec in H; cbv [csr_nontrap]; cbn [fst snd csr_addr_of]; exact H).
    (* Csrrwi *)
    - apply elim_perm in H.
      destruct (perm_trap md true csr12) eqn:Ep; [exact H|].
      apply elim_getCSR_k in H; [|exact Hok].
      destruct (ccls_of (lookupCSR csr12)) eqn:Ec; try exact H.
      all: (cbn beta in H;
            apply (elim_setCSR_k _ _ _ _ _ _ _ _ _ (class_ok _ _ Ec ltac:(auto))) in H;
            apply elim_wrrd in H; try rewrite Ec in H; cbv [csr_nontrap]; cbn [fst snd csr_addr_of]; exact H).
    (* Csrrsi *)
    - apply elim_perm in H.
      destruct (perm_trap md (negb (Z.eqb zimm 0)) csr12) eqn:Ep; [exact H|].
      apply elim_getCSR_k in H; [|exact Hok].
      destruct (ccls_of (lookupCSR csr12)) eqn:Ec; try exact H.
      all: (cbn beta in H;
            apply (elim_cond_write _ _ _ _ _ _ _ _ _ _ (class_ok _ _ Ec ltac:(auto))) in H;
            apply elim_setRegister in H; try rewrite Ec in H; cbv [csr_nontrap]; cbn [fst snd csr_addr_of]; exact H).
    (* Csrrci *)
    - apply elim_perm in H.
      destruct (perm_trap md (negb (Z.eqb zimm 0)) csr12) eqn:Ep; [exact H|].
      apply elim_getCSR_k in H; [|exact Hok].
      destruct (ccls_of (lookupCSR csr12)) eqn:Ec; try exact H.
      all: (cbn beta in H;
            apply (elim_cond_write _ _ _ _ _ _ _ _ _ _ (class_ok _ _ Ec ltac:(auto))) in H;
            apply elim_setRegister in H; try rewrite Ec in H; cbv [csr_nontrap]; cbn [fst snd csr_addr_of]; exact H).
  Qed.

  (** ** [ecall], [ebreak], [mret], [sret], [uret], et le mot nul *)

  (** isa-conf2 lot C : [mret] qui ne retourne pas en mode M ([MPP] ≠ 3) remet [MPRV] à 0 (patches/riscv-coq/0006). *)
  Definition mret_mprv (h: HW) : Z := if Z.eqb h.(h_mpp) 3 then h.(h_mprv) else 0.
  Definition mret_hw (h: HW) : HW :=
    mkHW h.(h_mscratch) h.(h_mtvec) h.(h_mepc) h.(h_mcause) h.(h_mtval) h.(h_mpie) 1 0
         h.(h_mtie) h.(h_msie) h.(h_meie) h.(h_msip)
         h.(h_pmpcfg0) h.(h_pmpaddr0) h.(h_pmpaddr1) h.(h_pmpaddr2) h.(h_pmpaddr3) h.(h_tw) (mret_mprv h).

  Definition sys_post (ci: InstructionCSR) (m: RiscvMachine) (mc: MetricLog) (h: HW) (md: PrivMode)
             (postF: unit -> MPrivMachine -> Prop) (postA: MPrivMachine -> Prop) : Prop :=
    match ci with
    | Ecall => match md with
               | User => postA (trapA h md m mc 8)
               | Machine => postA (trapA h md m mc 11)
               | Supervisor => False
               end
    | Ebreak => postA (trapA h md m mc 3)
    | Mret => if PrivMode_ltb md Machine then postA (trapA h md m mc 2)
              else postF tt (sP (RiscvMachine.withNextPc (ZToReg h.(h_mepc)) m) (addMetricJumps 1 mc)
                               (of_hw (mret_hw h)) (decodePrivMode h.(h_mpp)))
    (* isa-conf2 (patches/riscv-coq/0005) : ni mode S ni extension N, sret et uret sont illégales partout *)
    | Sret => postA (trapA h md m mc 2)
    | Uret => postA (trapA h md m mc 2)
    | _ => False
    end.

  Lemma regToZ_small_ZToReg z : 0 <= z < 2 ^ width -> regToZ_unsigned (ZToReg z : word) = z.
  Proof. apply regToZ_ZToReg_small. Qed.

  Lemma elim_raiseException {A} (code: Z) (K: A -> M unit) m mc h md postF postA :
    0 < code < 2 ^ width ->
    mcomp_sat_priv (raiseException (ZToReg 0) (ZToReg code) : M A) (sP m mc (of_hw h) md) postF postA ->
    (code = 2 \/ code = 3 \/ code = 8 \/ code = 11) /\ postA (trapA h md m mc code).
  Proof.
    intros Hr H. unfold raiseException in H.
    assert (Hr': 0 <= code < 2 ^ width) by lia.
    apply elim_raise_hw_nz in H; [| rewrite (regToZ_small_ZToReg code Hr'); lia].
    destruct H as (_ & Hc & H). rewrite (regToZ_small_ZToReg code Hr') in Hc, H. exact (conj Hc H).
  Qed.

  Lemma elim_sys_exec ci m mc h md postF postA :
    (ci = Ecall \/ ci = Ebreak \/ ci = Mret \/ ci = Sret \/ ci = Uret) -> hw_ok h ->
    mcomp_sat_priv (ExecuteCSR.execute ci : M unit) (sP m mc (of_hw h) md) postF postA ->
    sys_post ci m mc h md postF postA.
  Proof.
    intros Hci Hok H.
    assert (Hw0: forall c, 0 < c < 32 -> 0 < c < 2 ^ width) by (intros c Hc; rewrite Hw; lia).
    destruct Hci as [-> | [-> | [-> | [-> | ->]]]]; cbv [ExecuteCSR.execute] in H; cbv [sys_post].
    - (* ecall *)
      rewrite sat_bind, sat_get_mode in H. cbn beta in H.
      destruct md.
      + exact (proj2 (elim_raiseException 8 (fun _ => Return tt) m mc h User _ _ (Hw0 8 ltac:(lia)) H)).
      + exfalso. destruct (elim_raiseException 9 (fun _ => Return tt) m mc h Supervisor _ _ (Hw0 9 ltac:(lia)) H) as [Hc _].
        lia.
      + exact (proj2 (elim_raiseException 11 (fun _ => Return tt) m mc h Machine _ _ (Hw0 11 ltac:(lia)) H)).
    - (* ebreak *)
      exact (proj2 (elim_raiseException 3 (fun _ => Return tt) m mc h md _ _ (Hw0 3 ltac:(lia)) H)).
    - (* mret *)
      rewrite sat_bind, sat_get_mode in H. cbn beta in H. rewrite sat_bind in H.
      destruct (PrivMode_ltb md Machine) eqn:El.
      + cbv [when] in H. try rewrite El in H.
        exact (proj2 (elim_raiseException 2 (fun _ => Return tt) m mc h md _ _ (Hw0 2 ltac:(lia)) H)).
      + cbv [when] in H. try rewrite El in H. rewrite sat_ret in H.
        rewrite sat_bind, sat_get_mpp in H. cbn beta in H.
        (* isa-conf2 lot C : MPRV remis à 0 si MPP ≠ M *)
        rewrite sat_bind in H. cbv [when] in H. change (r_mpp (of_hw h)) with (h_mpp h) in H.
        cbv [mret_hw mret_mprv].
        destruct (Z.eqb h.(h_mpp) 3) eqn:E3; cbn [negb] in H;
          [rewrite sat_ret in H | rewrite sat_set_mprv in H]; cbn beta in H.
        all: rewrite sat_bind, sat_set_mpp in H; rewrite sat_bind, sat_set_mode in H.
        all: rewrite sat_bind, sat_get_mpie in H; rewrite sat_bind, sat_set_mpie in H.
        all: rewrite sat_bind, sat_set_mie in H; rewrite sat_bind, sat_get_mepc in H.
        all: apply elim_setPC in H; exact H.
    - (* sret : instruction illégale dans tous les modes (isa-conf2) *)
      exact (proj2 (elim_raiseException 2 (fun _ => Return tt) m mc h md _ _ (Hw0 2 ltac:(lia)) H)).
    - (* uret : instruction illégale (isa-conf2) *)
      exact (proj2 (elim_raiseException 2 (fun _ => Return tt) m mc h md _ _ (Hw0 2 ltac:(lia)) H)).
  Qed.

  (** [wfi] : sans effet (A3.0), sauf en mode S avec [TW] = 1, où riscv-coq lève l'instruction illégale ; [TW] est
      écrivable depuis isa-conf2, le cœur n'a pas de mode S.  [sfence.vma] lève l'instruction illégale depuis
      isa-conf2 (patches/riscv-coq/0005). *)
  Lemma sat_wfi m mc h md postF postA :
    mcomp_sat_priv (ExecuteCSR.execute Wfi : M unit) (sP m mc (of_hw h) md) postF postA ->
    if andb (PrivMode_eqb md Supervisor) (Z.eqb h.(h_tw) 1) then postA (trapA h md m mc 2)
    else postF tt (sP m mc (of_hw h) md).
  Proof.
    intros H. cbv [ExecuteCSR.execute] in H.
    rewrite sat_bind, sat_get_mode in H. cbn beta in H.
    rewrite sat_bind in H. rewrite sat_get_const in H by reflexivity. cbn beta in H.
    cbv [when] in H. cbn [of_hw r_tw] in H.
    destruct (andb (PrivMode_eqb md Supervisor) (Z.eqb h.(h_tw) 1)).
    - exact (proj2 (elim_raiseException 2 (fun _ => Return tt) m mc h md _ _ ltac:(rewrite Hw; lia) H)).
    - rewrite sat_ret in H. exact H.
  Qed.


  (** ** Sémantique de référence d'une instruction privilégiée *)

  Definition csr_out (ci: InstructionCSR) (regs: Registers) (h: HW) (md: PrivMode) (pc: word) : option Out :=
    let c12 := csr_addr_of ci in
    if perm_trap md (csr_isw ci) c12 then Some (trap_out h md pc 2 regs)
    else match ccls_of (lookupCSR c12) with
         | CTrap => Some (trap_out h md pc 2 regs)
         | CFree => None
         | cl => Some (mkOut (fst (csr_nontrap ci cl regs h)) (snd (csr_nontrap ci cl regs h)) md None false)
         end.

  Definition psem_ci (ci: InstructionCSR) (regs: Registers) (h: HW) (md: PrivMode) (pc: word) : option Out :=
    match ci with
    | Csrrw _ _ _ | Csrrs _ _ _ | Csrrc _ _ _ | Csrrwi _ _ _ | Csrrsi _ _ _ | Csrrci _ _ _ =>
        csr_out ci regs h md pc
    | Ecall => match md with
               | User => Some (trap_out h md pc 8 regs)
               | Machine => Some (trap_out h md pc 11 regs)
               | Supervisor => None
               end
    | Ebreak => Some (trap_out h md pc 3 regs)
    | Mret => if PrivMode_ltb md Machine then Some (trap_out h md pc 2 regs)
              else Some (mkOut regs (mret_hw h) (decodePrivMode h.(h_mpp)) (Some (ZToReg h.(h_mepc))) false)
    | Sret | Uret | Sfence_vma _ _ => Some (trap_out h md pc 2 regs)   (* isa-conf2 *)
    | Wfi => if andb (PrivMode_eqb md Supervisor) (Z.eqb h.(h_tw) 1) then Some (trap_out h md pc 2 regs)
             else Some (mkOut regs h md None false)                     (* isa-conf2 : TW écrivable *)
    | _ => Some (mkOut regs h md None false)
    end.

  (** ** Sauts et branches à cible désalignée (A2.2) *)

  (** Le test d'alignement de la cible, exactement celui de [ExecuteI.execute]. *)
  Definition misal (t: word) : bool := negb (reg_eqb (remu t (ZToReg 4)) (ZToReg 0)).

  (** Le saut ne lève pas d'exception pour l'état [(regs, pc)] : cible alignée si le saut est pris. *)
  Definition jump_ok (ins: Instruction) (regs: Registers) (pc: word) : Prop :=
    match ins with
    | IInstruction (Jal _ imm) => misal (add pc (ZToReg imm)) = false
    | IInstruction (Jalr _ rs1 imm) =>
        misal (and (add (getReg regs rs1) (ZToReg imm)) (lnot (ZToReg 1))) = false
    | IInstruction (Beq rs1 rs2 imm) =>
        reg_eqb (getReg regs rs1) (getReg regs rs2) = true -> misal (add pc (ZToReg imm)) = false
    | IInstruction (Bne rs1 rs2 imm) =>
        negb (reg_eqb (getReg regs rs1) (getReg regs rs2)) = true -> misal (add pc (ZToReg imm)) = false
    | IInstruction (Blt rs1 rs2 imm) =>
        signed_less_than (getReg regs rs1) (getReg regs rs2) = true -> misal (add pc (ZToReg imm)) = false
    | IInstruction (Bge rs1 rs2 imm) =>
        negb (signed_less_than (getReg regs rs1) (getReg regs rs2)) = true ->
        misal (add pc (ZToReg imm)) = false
    | IInstruction (Bltu rs1 rs2 imm) =>
        ltu (getReg regs rs1) (getReg regs rs2) = true -> misal (add pc (ZToReg imm)) = false
    | IInstruction (Bgeu rs1 rs2 imm) =>
        negb (ltu (getReg regs rs1) (getReg regs rs2)) = true -> misal (add pc (ZToReg imm)) = false
    | _ => True
    end.

  Definition isjump (ins: Instruction) : Prop :=
    match ins with
    | IInstruction (Jal _ _) | IInstruction (Jalr _ _ _) | IInstruction (Beq _ _ _) | IInstruction (Bne _ _ _)
    | IInstruction (Blt _ _ _) | IInstruction (Bge _ _ _) | IInstruction (Bltu _ _ _)
    | IInstruction (Bgeu _ _ _) => True
    | _ => False
    end.

  (** Le trap d'un saut désaligné : cause 0, [mtval] = la cible. *)
  Definition jtrap (h: HW) (md: PrivMode) (pc t: word) (regs: Registers) : Out :=
    trap_out_i h md pc 0 (regToZ_unsigned t) regs.

  Definition isjumpb (ins: Instruction) : bool :=
    match ins with
    | IInstruction (Jal _ _) | IInstruction (Jalr _ _ _) | IInstruction (Beq _ _ _) | IInstruction (Bne _ _ _)
    | IInstruction (Blt _ _ _) | IInstruction (Bge _ _ _) | IInstruction (Bltu _ _ _)
    | IInstruction (Bgeu _ _ _) => true
    | _ => false
    end.

  (** La condition de prise du saut, la cible, et « le saut lève une exception ». *)
  Definition jcond (ins: Instruction) (regs: Registers) : bool :=
    let x := fun r => getReg regs r in
    match ins with
    | IInstruction (Jal _ _) | IInstruction (Jalr _ _ _) => true
    | IInstruction (Beq rs1 rs2 _) => reg_eqb (x rs1) (x rs2)
    | IInstruction (Bne rs1 rs2 _) => negb (reg_eqb (x rs1) (x rs2))
    | IInstruction (Blt rs1 rs2 _) => signed_less_than (x rs1) (x rs2)
    | IInstruction (Bge rs1 rs2 _) => negb (signed_less_than (x rs1) (x rs2))
    | IInstruction (Bltu rs1 rs2 _) => ltu (x rs1) (x rs2)
    | IInstruction (Bgeu rs1 rs2 _) => negb (ltu (x rs1) (x rs2))
    | _ => false
    end.

  Definition jtgt (ins: Instruction) (regs: Registers) (pc: word) : word :=
    match ins with
    | IInstruction (Jal _ imm) => add pc (ZToReg imm)
    | IInstruction (Jalr _ rs1 imm) => and (add (getReg regs rs1) (ZToReg imm)) (lnot (ZToReg 1))
    | IInstruction (Beq _ _ imm) | IInstruction (Bne _ _ imm) | IInstruction (Blt _ _ imm)
    | IInstruction (Bge _ _ imm) | IInstruction (Bltu _ _ imm) | IInstruction (Bgeu _ _ imm) =>
        add pc (ZToReg imm)
    | _ => pc
    end.

  Definition jmisb (ins: Instruction) (regs: Registers) (pc: word) : bool :=
    andb (isjumpb ins) (andb (jcond ins regs) (misal (jtgt ins regs pc))).

  (** Sémantique du trap d'un saut : [Some] exactement quand une exception est levée. *)
  Definition jump_trap (ins: Instruction) (regs: Registers) (h: HW) (md: PrivMode) (pc: word) : option Out :=
    if jmisb ins regs pc then Some (jtrap h md pc (jtgt ins regs pc) regs) else None.

  Lemma jump_ok_jmisb ins regs pc :
    isjump ins -> (jump_ok ins regs pc <-> jmisb ins regs pc = false).
  Proof.
    intros Hj. destruct ins as [i | | | | | | | | | ]; try contradiction Hj.
    destruct i; try contradiction Hj; cbv [jump_ok jmisb isjumpb jcond jtgt]; cbn [andb];
      first [ tauto
            | (match goal with |- context [misal ?t] => generalize (misal t) end;
               match goal with |- context [(?c = true -> _)] => generalize c end;
               intros cc m; destruct cc, m; cbn; intuition discriminate) ].
  Qed.


  Definition psem_ins (ins: Instruction) (regs: Registers) (h: HW) (md: PrivMode) (pc: word) : option Out :=
    match ins with
    | CSRInstruction ci => psem_ci ci regs h md pc
    | InvalidInstruction i => if memop i then None else Some (trap_out_i h md pc 2 (ill_tval i) regs)
    | IInstruction _ => jump_trap ins regs h md pc
    | _ => None
    end.

  Lemma csr_to_out ci m mc h md (PF: unit -> MPrivMachine -> Prop) post :
    csr_form ci ->
    (forall regs' h', PF tt (sP (RiscvMachine.withRegs regs' m) mc (of_hw h') md) ->
                      post (apply_out (mkOut regs' h' md None false) m mc)) ->
    csr_post ci m mc h md PF post ->
    exists out, csr_out ci m.(RiscvMachine.getRegs) h md m.(RiscvMachine.getPc) = Some out /\
                post (apply_out out m mc).
  Proof.
    intros Hf Hend Hc. cbv [csr_post] in Hc. cbv [csr_out].
    destruct (perm_trap md (csr_isw ci) (csr_addr_of ci)).
    - eexists; split; [reflexivity | exact Hc].
    - destruct (ccls_of (lookupCSR (csr_addr_of ci))).
      + eexists; split; [reflexivity | apply Hend; exact Hc].
      + eexists; split; [reflexivity | exact Hc].
      + eexists; split; [reflexivity | apply Hend; exact Hc].
      + eexists; split; [reflexivity | apply Hend; exact Hc].
      + contradiction.
  Qed.

  Lemma sys_to_out ci m mc h md (PF: unit -> MPrivMachine -> Prop) post :
    (ci = Ecall \/ ci = Ebreak \/ ci = Mret \/ ci = Sret \/ ci = Uret) ->
    (forall regs' h' md' np,
        PF tt (sP (match np with Some p => RiscvMachine.withNextPc p (RiscvMachine.withRegs regs' m)
                   | None => RiscvMachine.withRegs regs' m end)
                  (match np with Some _ => addMetricJumps 1 mc | None => mc end) (of_hw h') md') ->
        post (apply_out (mkOut regs' h' md' np false) m mc)) ->
    sys_post ci m mc h md PF post ->
    exists out, psem_ci ci m.(RiscvMachine.getRegs) h md m.(RiscvMachine.getPc) = Some out /\
                post (apply_out out m mc).
  Proof.
    intros Hci Hend Hs.
    destruct Hci as [-> | [-> | [-> | [-> | ->]]]]; cbv [sys_post psem_ci] in *.
    - destruct md; [ | contradiction | ]; (eexists; split; [reflexivity | exact Hs]).
    - eexists; split; [reflexivity | exact Hs].
    - destruct (PrivMode_ltb md Machine).
      + eexists; split; [reflexivity | exact Hs].
      + eexists; split; [reflexivity | ].
        exact (Hend m.(RiscvMachine.getRegs) (mret_hw h) (decodePrivMode h.(h_mpp)) (Some (ZToReg h.(h_mepc)))
                    ltac:(destruct m; exact Hs)).
    - eexists; split; [reflexivity | exact Hs].
    - eexists; split; [reflexivity | exact Hs].
  Qed.

  Ltac csr_case ci m mc h md post Hok H Hend :=
    apply (csr_to_out ci m mc h md (fun _ s => mcomp_sat_priv (endCycleNormal : M unit) s (fun _ => post) post));
    [ exact I
    | intros regs' h' E; exact (Hend regs' h' md None E)
    | exact (elim_csr_exec ci m mc h md (fun (_: unit) (s: MPrivMachine) => mcomp_sat_priv (endCycleNormal : M unit) s (fun _ => post) post) post I Hok H) ].

  Ltac sys_case ci m mc h md post Hok H Hend :=
    apply (sys_to_out ci m mc h md (fun _ s => mcomp_sat_priv (endCycleNormal : M unit) s (fun _ => post) post));
    [ clear H Hend; auto 10
    | intros regs' h' md' np E; exact (Hend regs' h' md' np E)
    | exact (elim_sys_exec ci m mc h md (fun (_: unit) (s: MPrivMachine) => mcomp_sat_priv (endCycleNormal : M unit) s (fun _ => post) post) post ltac:(clear H Hend; auto 10) Hok H) ].

  (** Le lemme central côté spécification : la sûreté de « exécuter puis terminer le cycle »
      détermine l'effet de l'instruction privilégiée. *)
  Lemma exec_priv ins m mc h md post :
    hw_ok h ->
    (match ins with CSRInstruction _ => True | InvalidInstruction i => 0 <= i < 2 ^ width | _ => False end) ->
    mcomp_sat_priv (Bind (Execute.execute ins) (fun _ => endCycleNormal) : M unit) (sP m mc (of_hw h) md)
                   (fun _ => post) post ->
    exists out, psem_ins ins m.(RiscvMachine.getRegs) h md m.(RiscvMachine.getPc) = Some out /\
                post (apply_out out m mc).
  Proof.
    intros Hok Hi H.
    destruct ins as [i|i|i|i|i|i|i|i|ci|i].
    1-8: exfalso; exact Hi.
    - (* CSRInstruction *)
      change (Execute.execute (CSRInstruction ci)) with (ExecuteCSR.execute ci : M unit) in H.
      rewrite sat_bind in H. cbv [psem_ins].
      assert (Hend: forall regs' h' md' np,
                 mcomp_sat_priv (endCycleNormal : M unit)
                   (sP (match np with Some p => RiscvMachine.withNextPc p (RiscvMachine.withRegs regs' m)
                        | None => RiscvMachine.withRegs regs' m end)
                       (match np with Some _ => addMetricJumps 1 mc | None => mc end) (of_hw h') md')
                   (fun _ => post) post ->
                 post (apply_out (mkOut regs' h' md' np false) m mc)).
      { intros regs' h' md' np E. apply elim_endCycleNormal in E.
        destruct m as [r0 p0 n0 me0 x0 l0 t0]. destruct np; exact E. }
      destruct ci as [ | | | | | | r1 r2 | rd rs1 c | rd rs1 c | rd rs1 c | rd z c | rd z c | rd z c | ].
      + sys_case Ecall m mc h md post Hok H Hend.
      + sys_case Ebreak m mc h md post Hok H Hend.
      + sys_case Uret m mc h md post Hok H Hend.
      + sys_case Sret m mc h md post Hok H Hend.
      + sys_case Mret m mc h md post Hok H Hend.
      + (* Wfi : sans effet, sauf en mode S avec TW = 1 (isa-conf2) *)
        pose proof (sat_wfi _ _ _ _ _ _ H) as H1. cbv [psem_ci].
        destruct (andb (PrivMode_eqb md Supervisor) (Z.eqb h.(h_tw) 1)).
        * eexists; split; [reflexivity | exact H1].
        * eexists; split; [reflexivity | ].
          exact (Hend m.(RiscvMachine.getRegs) h md None ltac:(destruct m; exact H1)).
      + (* Sfence_vma : instruction illégale (isa-conf2, patches/riscv-coq/0005) *)
        cbv [psem_ci]. eexists; split; [reflexivity | ].
        cbv [ExecuteCSR.execute] in H.
        exact (proj2 (elim_raiseException 2 (fun _ => Return tt) m mc h md _ _ ltac:(rewrite Hw; lia) H)).
      + csr_case (Csrrw rd rs1 c) m mc h md post Hok H Hend.
      + csr_case (Csrrs rd rs1 c) m mc h md post Hok H Hend.
      + csr_case (Csrrc rd rs1 c) m mc h md post Hok H Hend.
      + csr_case (Csrrwi rd z c) m mc h md post Hok H Hend.
      + csr_case (Csrrsi rd z c) m mc h md post Hok H Hend.
      + csr_case (Csrrci rd z c) m mc h md post Hok H Hend.
      + (* InvalidCSR : Return tt *)
        cbv [psem_ci]. eexists; split; [reflexivity | ].
        cbn [ExecuteCSR.execute] in H.
        exact (Hend m.(RiscvMachine.getRegs) h md None ltac:(destruct m; exact H)).
    - (* InvalidInstruction i : mtval = ill_tval i (isa-conf) *)
      change (Execute.execute (InvalidInstruction i))
        with (raiseExceptionWithInfo (ZToReg 0) (ZToReg 2) (ZToReg (ill_tval i)) : M unit) in H.
      rewrite sat_bind in H.
      assert (E2: regToZ_unsigned (ZToReg 2 : word) = 2) by (apply regToZ_ZToReg_small; rewrite Hw; lia).
      assert (Hti: 0 <= ill_tval i < 2 ^ width) by (apply ill_tval_range; [rewrite Hw; lia | exact Hi]).
      assert (Ei: regToZ_unsigned (ZToReg (ill_tval i) : word) = ill_tval i) by (apply regToZ_ZToReg_small; exact Hti).
      apply elim_raise_hw in H.
      destruct H as [(Hi0 & _ & H) | [(Hc & _) | (_ & Hm & H)]].
      + (* info = 0 *)
        rewrite Ei in Hi0. rewrite E2 in H.
        assert (Hm: memop i = false) by (rewrite <- memop_ill_tval, Hi0; vm_compute; reflexivity).
        cbv [psem_ins]. rewrite Hm, Hi0.
        eexists; split; [reflexivity | exact H].
      + exfalso. rewrite E2 in Hc. lia.
      + rewrite Ei in H. rewrite Ei, memop_ill_tval in Hm.
        cbv [psem_ins]. rewrite Hm.
        eexists; split; [reflexivity | exact H].
  Qed.

  (** ** Pas de calcul sur la plateforme privilégiée, forme « Bind » (élimination) *)

  Lemma pb_assoc {A B C} (m: M A) (f: A -> M B) (g: B -> M C) s pf pa :
    mcomp_sat_priv (Bind (Bind m f) g) s pf pa -> mcomp_sat_priv (Bind m (fun x => Bind (f x) g)) s pf pa.
  Proof.
    intros H. replace (Bind m (fun x => Bind (f x) g)) with (Bind (Bind m f) g)
      by exact (free.bind_assoc m f g).
    exact H.
  Qed.

  Lemma pb_ret {A B} (x: A) (k: A -> M B) s pf pa :
    mcomp_sat_priv (Bind (Return x) k) s pf pa -> mcomp_sat_priv (k x) s pf pa.
  Proof. intros H. exact H. Qed.

  Lemma pb_getPC {A} (k: word -> M A) m mc cs md pf pa :
    mcomp_sat_priv (Bind getPC k) (sP m mc cs md) pf pa ->
    mcomp_sat_priv (k m.(RiscvMachine.getPc)) (sP m mc cs md) pf pa.
  Proof. intros H. rewrite sat_bind in H. exact (elim_getPC _ _ _ _ _ _ H). Qed.

  Lemma pb_getRegister {A} x (k: word -> M A) m mc cs md pf pa :
    mcomp_sat_priv (Bind (getRegister x) k) (sP m mc cs md) pf pa ->
    mcomp_sat_priv (k (getReg m.(RiscvMachine.getRegs) x)) (sP m mc cs md) pf pa.
  Proof. intros H. rewrite sat_bind in H. exact (elim_getRegister _ _ _ _ _ _ _ H). Qed.

  Lemma pb_leak {A} e (k: unit -> M A) m mc cs md pf pa :
    mcomp_sat_priv (Bind (leakEvent e) k) (sP m mc cs md) pf pa ->
    mcomp_sat_priv (k tt) (sP (RiscvMachine.withLeakageEvent e m) mc cs md) pf pa.
  Proof. intros H. rewrite sat_bind in H. exact (elim_leakEvent _ _ _ _ _ _ _ H). Qed.

  Ltac pe1 H :=
    lazymatch type of H with
    | mcomp_sat_priv (Bind (Bind _ _) _) _ _ _ => apply pb_assoc in H
    | mcomp_sat_priv (Bind (Return _) _) _ _ _ => apply pb_ret in H
    | mcomp_sat_priv (Bind getPC _) _ _ _ => apply pb_getPC in H
    | mcomp_sat_priv (Bind (getRegister _) _) _ _ _ => apply pb_getRegister in H
    | mcomp_sat_priv (Bind (leakEvent _) _) _ _ _ => apply pb_leak in H
    end.
  Ltac pnorm H :=
    cbv beta iota delta [RiscvMachine.withLeakageEvent RiscvMachine.getPc RiscvMachine.getRegs] in H.
  Ltac pe H := repeat (pe1 H; pnorm H).

  (** Queue de [run1] après le décodage : fuite, événement de fuite, exécution, fin de cycle. *)
  Definition tail_of (ins: Instruction) : M unit :=
    Bind (LeakageOfInstr.leakage_of_instr getRegister ins) (fun le =>
      Bind (leakEvent le) (fun _ =>
        Bind (Execute.execute ins) (fun _ => endCycleNormal))).

  Ltac jraise H :=
    rewrite sat_bind in H; apply elim_raise_hw in H;
    destruct H as [(_ & Hc & _) | [(_ & _ & H) | (Hc & _ & _)]];
    [ exfalso;
      assert (Z0: regToZ_unsigned (ZToReg 0 : word) = 0) by (apply regToZ_ZToReg_small; rewrite Hw; lia);
      rewrite Z0 in Hc; lia
    | eexists; eexists; split;
      [ cbv [jump_trap jtrap jmisb isjumpb jcond jtgt]; cbv zeta;
        match goal with |- context [if ?g then _ else _] =>
          let Eg := fresh "Eg" in
          destruct g eqn:Eg;
          [ reflexivity
          | exfalso; unfold misal in Eg;
            repeat match goal with Ex: _ = true |- _ => rewrite Ex in Eg end;
            cbn [andb negb] in Eg; first [discriminate Eg | (match goal with Ex: ?T |- _ => idtac "HYP" T end; fail)] ]
        end
      | exact H ]
    | exfalso;
      assert (Z0: regToZ_unsigned (ZToReg 0 : word) = 0) by (apply regToZ_ZToReg_small; rewrite Hw; lia);
      rewrite Z0 in Hc; lia ].

  Ltac jstep :=
    lazymatch goal with
    | H: mcomp_sat_priv (Bind (raiseExceptionWithInfo _ _ _) _) _ _ _ |- _ => jraise H
    | H: mcomp_sat_priv (Bind (if ?c then _ else _) _) _ _ _ |- _ =>
        let E := fresh "E" in
        destruct c eqn:E; cbv iota in H;
        [ jstep
        | exfalso; match goal with Hb: ~ jump_ok _ _ _ |- _ =>
            apply Hb; cbv [jump_ok]; first [ exact E | (intros Hc; congruence) | (intros _; exact E) ] end ]
    end.

  (** Un saut ou une branche à cible désalignée lève une exception de cause 0 : l'effet de la
      queue de [run1] est [jump_trap]. *)
  Lemma tail_jump_priv ins m mc h md post :
    isjump ins -> ~ jump_ok ins m.(RiscvMachine.getRegs) m.(RiscvMachine.getPc) ->
    mcomp_sat_priv (tail_of ins) (sP m mc (of_hw h) md) (fun _ => post) post ->
    exists out le, jump_trap ins m.(RiscvMachine.getRegs) h md m.(RiscvMachine.getPc) = Some out /\
                   post (apply_out out (RiscvMachine.withLeakageEvent le m) mc).
  Proof.
    destruct m as [regs pc npc mem xa log trace]. cbn [RiscvMachine.getRegs RiscvMachine.getPc].
    intros Hj Hbad H. unfold tail_of in H.
    destruct ins as [i | | | | | | | | | ]; try contradiction Hj.
    destruct i; try contradiction Hj;
      cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_I
           Execute.execute ExecuteI.execute when] in H;
      pe H; jstep.
  Qed.

  (** ** [run1] sur une instruction privilégiée *)
  Section Run1.
    Context (iset: InstructionSet).

    (** La précondition de recherche d'instruction : extraite de la sûreté de [run1]. *)
    Lemma run1_isXAddr4 m mc cs md postF postA :
      pmp_fetchR cs md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
      mcomp_sat_priv (run1 iset : M unit) (sP m mc cs md) postF postA ->
      isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs).
    Proof.
      intros Hf H.
      destruct m as [regs pc npc mem xaddrs log trace].
      cbv [run1] in H.
      rewrite sat_bind in H.
      apply elim_getPC in H. cbn beta in H.
      rewrite sat_bind in H.
      apply elim_leakEvent in H.
      rewrite sat_bind in H.
      apply (elim_loadWord_fetch_pre _ _ _ _ _ _ _ Hf) in H.
      exact H.
    Qed.

    Local Notation m1 m := (RiscvMachine.withLeakageEvent None
                              (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m)).

    Lemma run1_priv m mc h md z ins post :
      hw_ok h ->
      (match ins with
       | CSRInstruction _ => True
       | InvalidInstruction i => 0 <= i < 2 ^ width
       | IInstruction _ => isjump ins /\ ~ jump_ok ins m.(RiscvMachine.getRegs) m.(RiscvMachine.getPc)
       | _ => False end) ->
      pmp_fetchR (of_hw h) md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
      isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
      Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
      decode iset (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = ins ->
      mcomp_sat_priv (run1 iset : M unit) (sP m mc (of_hw h) md) (fun _ => post) post ->
      exists out le, psem_ins ins m.(RiscvMachine.getRegs) h md m.(RiscvMachine.getPc) = Some out /\
                     post (apply_out out
                             (RiscvMachine.withLeakageEvent le
                                (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m))
                             (addMetricLoads 1 mc)).
    Proof.
      intros Hok Hi Hf Hx Hl Hd H.
      destruct m as [regs pc npc mem xaddrs log trace].
      cbv [run1] in H.
      rewrite sat_bind in H.
      apply elim_getPC in H. cbn beta in H.
      rewrite sat_bind in H.
      apply elim_leakEvent in H.
      rewrite sat_bind in H.
      eapply (elim_loadWord_fetch _ z) in H; [| exact Hf | exact Hx | exact Hl]. cbn beta in H.
      match type of H with context [decode iset ?x] =>
        assert (Hd': decode iset x = ins) by exact Hd; rewrite Hd' in H end.
      destruct ins as [i|i|i|i|i|i|i|i|ci|i].
      - (* saut ou branche à cible désalignée *)
        destruct Hi as [Hj Hbad].
        match type of H with
        | mcomp_sat_priv _ (mkMPrivMachine (mkMetricRiscvMachine ?m1 ?mc1) _ _) _ _ =>
            destruct (tail_jump_priv (IInstruction i) m1 mc1 h md post Hj Hbad H) as (out & le & Hp & Hpost)
        end.
        exists out, le. exact (conj Hp Hpost).
      - exfalso; exact Hi.
      - exfalso; exact Hi.
      - exfalso; exact Hi.
      - exfalso; exact Hi.
      - exfalso; exact Hi.
      - exfalso; exact Hi.
      - exfalso; exact Hi.
      - rewrite sat_bind in H.
        match type of H with context [LeakageOfInstr.leakage_of_instr ?g ?i0] =>
          assert (Hleak: LeakageOfInstr.leakage_of_instr g i0 = (Return None : M (option LeakageOfInstr.LeakageEvent)))
            by reflexivity;
          rewrite Hleak in H
        end.
        rewrite sat_ret, sat_bind in H.
        apply elim_leakEvent in H.
        destruct (exec_priv (CSRInstruction ci) _ _ h md post Hok Hi H) as (out & Hp & Hpost).
        exists out, None. exact (conj Hp Hpost).
      - rewrite sat_bind in H.
        match type of H with context [LeakageOfInstr.leakage_of_instr ?g ?i0] =>
          assert (Hleak: LeakageOfInstr.leakage_of_instr g i0 = (Return None : M (option LeakageOfInstr.LeakageEvent)))
            by reflexivity;
          rewrite Hleak in H
        end.
        rewrite sat_ret, sat_bind in H.
        apply elim_leakEvent in H.
        destruct (exec_priv (InvalidInstruction i) _ _ h md post Hok Hi H) as (out & Hp & Hpost).
        exists out, None. exact (conj Hp Hpost).
    Qed.
  End Run1.

  (** ** Forme unifiée des instructions Zicsr, indexée par [funct3] (c'est celle que calcule le matériel) *)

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

  Definition csr_src (f3 rs1f: Z) (x: word) : word :=
    if orb (orb (Z.eqb f3 5) (Z.eqb f3 6)) (Z.eqb f3 7) then ZToReg rs1f else x.

  Definition csr_new (f3: Z) (old src: word) : word :=
    if orb (Z.eqb f3 1) (Z.eqb f3 5) then src
    else if orb (Z.eqb f3 2) (Z.eqb f3 6) then or old src
    else and old (lnot src).

  Definition csr_wen (f3 rs1f: Z) : bool :=
    orb (orb (Z.eqb f3 1) (Z.eqb f3 5)) (negb (Z.eqb rs1f 0)).

  Lemma setReg_zero (v: word) (regs: Registers) : setReg 0 v regs = regs.
  Proof. reflexivity. Qed.

  Lemma csr_isw_unified f3 rd r1 c12 :
    (f3 = 1 \/ f3 = 2 \/ f3 = 3 \/ f3 = 5 \/ f3 = 6 \/ f3 = 7) ->
    csr_isw (mk_csr f3 rd r1 c12) = csr_wen f3 r1.
  Proof.
    intros Hf. destruct Hf as [-> | [-> | [-> | [-> | [-> | ->]]]]];
      cbv [mk_csr csr_isw csr_wen]; cbn [Z.eqb Pos.eqb orb]; reflexivity.
  Qed.

  Lemma csr_nontrap_unified f3 rd r1 c12 cl regs h :
    (f3 = 1 \/ f3 = 2 \/ f3 = 3 \/ f3 = 5 \/ f3 = 6 \/ f3 = 7) ->
    let c := lookupCSR c12 in
    let y := cread cl h c in
    csr_nontrap (mk_csr f3 rd r1 c12) cl regs h
    = (setReg rd y regs,
       if csr_wen f3 r1
       then cwrite cl h c (regToZ_unsigned (csr_new f3 y (csr_src f3 r1 (getReg regs r1)))) else h).
  Proof.
    intros Hf c y. destruct Hf as [-> | [-> | [-> | [-> | [-> | ->]]]]];
      cbv [mk_csr csr_nontrap csr_addr_of csr_wen csr_new csr_src]; cbn [Z.eqb Pos.eqb orb andb negb];
      fold c y.
    - destruct (Z.eqb rd 0) eqn:E; cbn [negb]; [apply Z.eqb_eq in E; subst; reflexivity | reflexivity].
    - destruct (Z.eqb r1 0); reflexivity.
    - destruct (Z.eqb r1 0); reflexivity.
    - destruct (Z.eqb rd 0) eqn:E; cbn [negb]; [apply Z.eqb_eq in E; subst; reflexivity | reflexivity].
    - destruct (Z.eqb r1 0); reflexivity.
    - destruct (Z.eqb r1 0); reflexivity.
  Qed.

End CsrSpec.
