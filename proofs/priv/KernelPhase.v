(** * J6 : confinement du mode utilisateur (troisième partie : un pas utilisateur, par classes).

    [TrapState s t] : [t] est l'état d'arrivée d'un trap depuis l'état utilisateur [s] : mode M, pc =
    base de [mtvec], registres, mémoire et adresses exécutables inchangés, CSR = [trap_hw_i h User pc
    cause info].  C'est la forme que [KChain2.trap_cycle] attend.

    [user_step_cases] classe un pas de [run1] depuis un état utilisateur sûr :
    - pas ordinaire (arithmétique, chargement ou rangement permis, saut aligné) : l'état suivant est
      obtenu sans toucher à [K] ([PC K]) ;
    - trap (instruction illégale, saut désaligné, [ecall], [ebreak], CSR interdit, faute PMP) : un état
      d'arrivée [TrapState] vérifie la postcondition ;
    - autre : instruction CSR de niveau utilisateur qui se termine normalement. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import coqutil.Map.Properties.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.Monads.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Utility.runsToNonDet.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.CSR.
Require Import riscv.Spec.CSRSpec.
Require Import riscv.Spec.LeakageOfInstr.
Require Import riscv.Spec.Primitives.
Require Import riscv.Utility.Encode.
Require Import riscv.Proofs.VerifyDecode.
Require Import coqutil.Datatypes.PropSet.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import processor.DecodeValid.
Require Import processor.PrivPlatform.
Require Import processor.CsrSpec.
Require Import processor.KernelConf.
Require Import processor.Transfer.
Require Import processor.KernelConf2.
Import ListNotations.

Local Open Scope Z_scope.

Section KernelPhase.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).
  Local Notation mkM := mkMetricRiscvMachine.

  Definition TrapState (h: HW) (s t: MPrivMachine) : Prop :=
    exists cause info mach' mc',
      @hw_ok width h /\ s.(mpcsrs) = of_hw h /\ s.(mpmode) = User /\
      0 <= cause < 2 ^ 31 /\ 0 <= info < 2 ^ width /\
      t = mkMPrivMachine (mkM mach' mc')
            (of_hw (trap_hw_i h User (regToZ_unsigned s.(mpbase).(getMachine).(RiscvMachine.getPc)) cause info))
            Machine /\
      mach'.(RiscvMachine.getPc) = trap_target h /\
      mach'.(RiscvMachine.getNextPc) = Zmod.add (trap_target h) 4 /\
      mach'.(RiscvMachine.getRegs) = s.(mpbase).(getMachine).(RiscvMachine.getRegs) /\
      mach'.(RiscvMachine.getMem) = s.(mpbase).(getMachine).(RiscvMachine.getMem) /\
      mach'.(RiscvMachine.getXAddrs) = s.(mpbase).(getMachine).(RiscvMachine.getXAddrs) /\
      mach'.(RiscvMachine.getLog) = s.(mpbase).(getMachine).(RiscvMachine.getLog).

  (** La sortie d'une instruction privilégiée depuis le mode U : un trap, ou une fin normale. *)
  Lemma psem_cases ins regs h pc out :
    (match ins with InvalidInstruction i => 0 <= i < 2 ^ width | _ => True end) ->
    psem_ins ins regs h User pc = Some out ->
    (exists cause info, 0 <= cause < 2 ^ 31 /\ 0 <= info < 2 ^ width /\
       out = trap_out_i h User pc cause info regs) \/ out.(o_tr) = false.
  Proof.
    intros Hi H. assert (Hpos: 0 <= width) by (rewrite Hw; lia).
    destruct ins as [i|i|i|i|i|i|i|i|ci|i]; cbn [psem_ins] in H.
    - (* saut désaligné *)
      unfold jump_trap in H. destruct (jmisb (IInstruction i) regs pc) eqn:E; [|discriminate].
      injection H as <-. left. exists 0, (regToZ_unsigned (jtgt (IInstruction i) regs pc)).
      refine (conj _ (conj _ _)); [lia | | reflexivity].
      exact (bits.unsigned_range _ Hpos).
    - discriminate H.
    - discriminate H.
    - discriminate H.
    - discriminate H.
    - discriminate H.
    - discriminate H.
    - discriminate H.
    - (* CSR *)
      cbv [psem_ci] in H.
      destruct ci; first
        [ (* trap_out directement *)
          (injection H as <-; left; eexists _, _; refine (conj _ (conj _ _)); [| |reflexivity]; lia)
        | (injection H as <-; right; reflexivity)
        | idtac ].
      all: cbv [csr_out] in H; destruct (perm_trap User _ _);
        [ injection H as <-; left; eexists _, _; refine (conj _ (conj _ _)); [ | | reflexivity]; lia
        | destruct (ccls_of (lookupCSR _)); first
            [ discriminate H
            | (injection H as <-; left; eexists _, _; refine (conj _ (conj _ _)); [ | | reflexivity]; lia)
            | (injection H as <-; right; reflexivity) ] ].
    - (* instruction illégale *)
      destruct (memop i); [discriminate H|]. injection H as <-. left. exists 2, (ill_tval i).
      refine (conj _ (conj _ eq_refl)); [lia | apply ill_tval_range; [rewrite Hw; lia | exact Hi]].
  Qed.

  (** ** Les instructions CSR de niveau utilisateur qui ne trappent pas

      En mode U, une instruction Zicsr dont l'adresse passe le test de privilège (bits 9:8 = 00) et qui ne
      lit pas un compteur est de classe « tous des 1 » ou « zéro » : la lecture rend une constante, l'écriture
      est ignorée.  Les CSR du cœur (classe [CFive] : [mtvec], [mscratch], PMP, ...) ont tous des adresses de
      niveau M, donc trappent : un programme utilisateur ne peut pas les écrire.  Les autres instructions
      « privilégiées » sans trap sont des NOP ([uret], [wfi], [sfence.vma], mot CSR invalide). *)
  Definition is_five (c: Z) : bool := match ccls_of (lookupCSR c) with CFive => true | _ => false end.

  Lemma cfive_machine_b :
    forallb (fun c => implb (is_five c) (Z.eqb (bitSlice c 8 10) 3)) (map Z.of_nat (seq 0 4096)) = true.
  Proof. vm_compute. reflexivity. Qed.

  Lemma cfive_machine c : 0 <= c < 4096 -> ccls_of (lookupCSR c) = CFive -> bitSlice c 8 10 = 3.
  Proof.
    intros Hr Hc. pose proof cfive_machine_b as H. rewrite forallb_forall in H.
    assert (Hin : In c (map Z.of_nat (seq 0 4096))).
    { apply in_map_iff. exists (Z.to_nat c). split; [apply Z2Nat.id; lia|]. apply in_seq. lia. }
    specialize (H c Hin). cbv [is_five] in H. rewrite Hc in H. cbn in H. apply Z.eqb_eq in H. exact H.
  Qed.

  Lemma jump_trap_tr ins regs h md pc out : jump_trap ins regs h md pc = Some out -> out.(o_tr) = true.
  Proof.
    cbv [jump_trap]. destruct (jmisb ins regs pc); [|discriminate]. intros H. injection H as <-. reflexivity.
  Qed.

  Lemma psem_ci_user_notrap ci regs h pc out :
    0 <= csr_addr_of ci < 4096 ->
    psem_ci ci regs h User pc = Some out -> out.(o_tr) = false ->
    out.(o_h) = h /\ out.(o_md) = User /\ out.(o_npc) = None /\
    (out.(o_regs) = regs \/ exists rd y, out.(o_regs) = setReg rd y regs).
  Proof.
    intros Hr H Ht.
    destruct ci; cbv [psem_ci] in H;
      first
        [ (injection H as <-; cbn in Ht; discriminate Ht)
        | (injection H as <-; cbn; repeat split; left; reflexivity)
        | idtac ].
    all: cbv [csr_out] in H; cbn [csr_addr_of] in Hr;
      destruct (perm_trap User _ _) eqn:Ep;
        [ injection H as <-; cbn in Ht; discriminate Ht | ].
    all: destruct (ccls_of (lookupCSR _)) eqn:Ec;
      [ (* CFive : impossible, l'adresse est de niveau M *)
        exfalso; pose proof (cfive_machine _ Hr Ec) as B; cbv [perm_trap] in Ep; cbn [csr_addr_of] in Ep; rewrite B in Ep; cbv in Ep; discriminate Ep
      | (* CTrap *) (injection H as <-; cbn in Ht; discriminate Ht)
      | (* CZero *) idtac | (* COnes *) idtac | (* CFree *) discriminate H ].
    all: injection H as <-; cbn [o_h o_md o_npc o_regs]; cbv [csr_nontrap]; cbn [cwrite cread fst snd];
      repeat split;
      first [ reflexivity
            | (destruct (negb (Z.eqb _ 0)); reflexivity)
            | (right; eexists _, _; reflexivity)
            | (destruct (negb (Z.eqb _ 0)); [right; eexists _, _; reflexivity | left; reflexivity]) ].
  Qed.

  (** ** Les conditions de fetch d'un pas sûr *)
  Definition ValidB (m: RiscvMachine) : Prop :=
    map.undef_on m.(RiscvMachine.getMem) isMMIOAddr /\
    PropSet.disjoint (PropSet.of_list m.(RiscvMachine.getXAddrs)) isMMIOAddr.

  Lemma fetch_facts iset m mc cs md PF PA :
    ValidB m ->
    pmp_fetchR cs md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    mcomp_sat_priv (run1 iset : M unit) (mkMPrivMachine (mkM m mc) cs md) PF PA ->
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) /\
    exists z, Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z.
  Proof.
    intros [Hund Hdisj] Hf H.
    destruct m as [regs pc npc mem xa lg tr].
    cbv [run1] in H.
    rewrite sat_bind in H. apply elim_getPC in H. cbn beta in H.
    rewrite sat_bind in H. apply elim_leakEvent in H. cbn beta in H.
    rewrite sat_bind in H.
    pose proof (elim_loadWord_fetch_pre _ _ _ _ _ _ _ Hf H) as Hx.
    split; [exact Hx|]. cbn [RiscvMachine.getPc] in H.
    change (Machine.loadWord Fetch pc : M _)
      with (free.act (addMetricLoads 1, LoadWord Fetch pc) (fun x => free.ret x) : M _) in H.
    rewrite priv_step_gate_ok in H by exact (fetch_gate_true _ _ _ Hf).
    cbv [interp_action MinimalMMIO.interpret_action] in H. cbn in H.
    destruct H as [_ H]. cbn in H.
    destruct (Memory.load_Z mem pc 4) as [z|] eqn:E; [exists z; exact E|].
    exfalso. destruct H as (Hmmio & _).
    destruct Hx as (Hin & _). cbn in Hin.
    destruct (Hdisj pc) as [N|N]; apply N; [exact Hin | exact Hmmio].
  Qed.

  Lemma ctor_RV32IM ins : verify ins RV32IM ->
    match ins with IInstruction _ | MInstruction _ | CSRInstruction _ => True | _ => False end.
  Proof.
    intros [_ H]. destruct ins; cbv [verify_iset] in H;
      first [ exact I | contradiction
            | (exfalso; repeat (match goal with H0: _ \/ _ |- _ => destruct H0 end); discriminate) ].
  Qed.

  (** ** Classement d'un pas utilisateur *)
  Lemma TrapState_of_out m mc h cause info le :
    @hw_ok width h -> 0 <= cause < 2 ^ 31 -> 0 <= info < 2 ^ width ->
    TrapState h (mkMPrivMachine (mkM m mc) (of_hw h) User)
      (apply_out (trap_out_i h User m.(RiscvMachine.getPc) cause info m.(RiscvMachine.getRegs))
         (RiscvMachine.withLeakageEvent le
            (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m))
         (addMetricLoads 1 mc)).
  Proof.
    intros Hok Hc Hi. destruct m as [regs pc npc mem xa lg tr].
    exists cause, info. eexists. eexists.
    refine (conj Hok (conj eq_refl (conj eq_refl (conj Hc (conj Hi (conj _ _)))))).
    - reflexivity.
    - repeat split; reflexivity.
  Qed.

  Lemma pmp_fault_final_hw h md pc addr cause :
    0 <= cause < 2 ^ 31 ->
    pmp_fault_final md pc addr cause (of_hw h) = of_hw (trap_hw_i h md pc cause addr).
  Proof.
    intros Hc. cbv [pmp_fault_final of_hw trap_hw_i].
    cbn [r_mscratch r_mepc r_mtval r_mtvb r_mtvm r_mcc r_mci r_mie r_mpie r_mpp r_mtie r_msie r_meie r_msip
         r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3 h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie
         h_mpie h_mpp h_mtie h_msie h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3].
    change (32 - 1) with 31.
    rewrite (@bitSlice_small_lo width cause 31 Hc ltac:(lia)), (@bitSlice_small_hi width cause 31 32 Hc ltac:(lia) ltac:(lia)).
    reflexivity.
  Qed.


  Lemma pmp_cause_range at_ : 0 <= pmp_cause at_ < 2 ^ 31.
  Proof. destruct at_; cbv [pmp_cause]; lia. Qed.

  Lemma TrapState_of_fault m mc h cause addr mach' mc' :
    @hw_ok width h -> 0 <= cause < 2 ^ 31 -> 0 <= addr < 2 ^ width -> same_but_trace mach' m ->
    TrapState h (mkMPrivMachine (mkM m mc) (of_hw h) User)
      (mkMPrivMachine (mkM (MinimalMMIO.updatePc (RiscvMachine.withNextPc (ZToReg ((of_hw h).(r_mtvb) * 4)) mach')) mc')
         (pmp_fault_final User (regToZ_unsigned m.(RiscvMachine.getPc)) addr cause (of_hw h)) Machine).
  Proof.
    intros Hok Hc Ha (H1 & H2 & H3 & H4 & H5 & H6).
    destruct mach' as [r1 p1 n1 m1 x1 l1 t1]. cbn in H1, H2, H3, H4, H5.
    exists cause, addr, (MinimalMMIO.updatePc (RiscvMachine.withNextPc (ZToReg ((of_hw h).(r_mtvb) * 4))
                              (mkRiscvMachine r1 p1 n1 m1 x1 l1 t1))), mc'.
    refine (conj Hok (conj eq_refl (conj eq_refl (conj Hc (conj Ha (conj _ _)))))).
    - rewrite (pmp_fault_final_hw h User _ addr cause Hc). reflexivity.
    - repeat split; first [ reflexivity | assumption ].
  Qed.

  Lemma isjump_dec i : isjump (IInstruction i) \/ nonjump i.
  Proof. destruct i; first [ (left; exact I) | (right; exact I) ]. Qed.
  Lemma nonjump_not_isjump i : nonjump i -> ~ isjump (IInstruction i).
  Proof. destruct i; cbn; intros H HH; first [ exact HH | exact H ]. Qed.
  Lemma nonmem_dec i : nonmem i \/ ~ nonmem i.
  Proof. destruct i; first [ (left; exact I) | (right; intro H; exact H) ]. Qed.

  Definition OtherPriv (m: RiscvMachine) (h: HW) : Prop :=
    exists ins out, psem_ins ins m.(RiscvMachine.getRegs) h User m.(RiscvMachine.getPc) = Some out /\ out.(o_tr) = false.

  Lemma from_priv m mc h ins mid (S0 := mkMPrivMachine (mkM m mc) (of_hw h) User) :
    (match ins with InvalidInstruction i => 0 <= i < 2 ^ width | _ => True end) ->
    @hw_ok width h ->
    (exists out le, psem_ins ins m.(RiscvMachine.getRegs) h User m.(RiscvMachine.getPc) = Some out /\
       mid (apply_out out
              (RiscvMachine.withLeakageEvent le
                 (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m))
              (addMetricLoads 1 mc))) ->
    (exists t, TrapState h S0 t /\ mid t) \/ OtherPriv m h.
  Proof.
    intros Hi Hok (out & le & Hp & Hpost).
    destruct (psem_cases _ _ _ _ _ Hi Hp) as [(c & inf & Hc & Hinf & ->) | Hnt].
    - left. eexists. split; [exact (TrapState_of_out m mc h c inf le Hok Hc Hinf) | exact Hpost].
    - right. exists ins, out. exact (conj Hp Hnt).
  Qed.

  (** Un pas depuis un état utilisateur sûr : pas ordinaire, trap, ou instruction privilégiée sans trap. *)
  Lemma user_step_cases K h m mc mid :
    @hw_ok width h -> ValidB m ->
    (forall p, datap p -> data_gate (of_hw h) User p = Some true -> okp K p) ->
    mcomp_sat_priv (run1 RV32IM : M unit) (mkMPrivMachine (mkM m mc) (of_hw h) User)
      (fun _ => mid) mid ->
    mcomp_sat_priv (run1 RV32IM : M unit) (mkMPrivMachine (mkM m mc) (of_hw h) User)
      (fun _ s' => mid s' /\ PC K (mkMPrivMachine (mkM m mc) (of_hw h) User) s')
      (fun s' => mid s' /\ PC K (mkMPrivMachine (mkM m mc) (of_hw h) User) s')
    \/ (exists t, TrapState h (mkMPrivMachine (mkM m mc) (of_hw h) User) t /\ mid t)
    \/ OtherPriv m h.
  Proof.
    intros Hok Hvalid Hprot H.
    assert (Hpos: 0 <= width) by (rewrite Hw; lia).
    destruct (pmp_fetchR (of_hw h) User (regToZ_unsigned m.(RiscvMachine.getPc))) eqn:Hfg.
    2: { (* C4b : fetch refusé par la PMP : faute d'accès instruction (cause 1, mtval = pc) *)
      right; left.
      pose proof (run1_fetch_fault RV32IM m mc (of_hw h) User _ _ Hfg H) as Hpost.
      refine (ex_intro _ _ (conj (TrapState_of_fault m mc h (pmp_cause Instr) (regToZ_unsigned m.(RiscvMachine.getPc))
                (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m)
                (addMetricLoads 1 mc) Hok (pmp_cause_range _) (bits.unsigned_range _ Hpos) _) Hpost)).
      cbv [same_but_trace]. destruct m; cbn; repeat split; reflexivity. }
    destruct (fetch_facts RV32IM m mc (of_hw h) User _ _ Hvalid Hfg H) as (Hx & z & Hl).
    assert (Hw1: 0 <= Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z) < 2 ^ width).
    { pose proof (bits.unsigned_range (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z) ltac:(lia)) as R.
      rewrite Hw. exact R. }
    pose proof (verify_decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) eq_refl) as Hvd.
    remember (decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z))) as ins eqn:Hd0.
    symmetry in Hd0.
    destruct Hvd as [Hv | Hinvalid].
    2: { (* instruction illégale *)
      right.
      subst ins.
      destruct (run1_priv (Hw := Hw) RV32IM m mc h User z (InvalidInstruction (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z))) mid Hok Hw1 Hfg Hx Hl Hinvalid H) as (out & le & Hp & Hpost).
      destruct (from_priv m mc h (InvalidInstruction (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z))) mid Hw1 Hok (ex_intro _ out (ex_intro _ le (conj Hp Hpost)))) as [T | O];
        [left; exact T | right; exact O]. }
    pose proof (ctor_RV32IM ins Hv) as Hctor.
    destruct ins as [i | i | i | i | i | i | i | i | ci | i]; cbn in Hctor; try contradiction Hctor.
    - (* IInstruction *)
      destruct (isjump_dec i) as [Hj | Hnj].
      + destruct (jmisb (IInstruction i) m.(RiscvMachine.getRegs) m.(RiscvMachine.getPc)) eqn:Ejm.
        * (* saut désaligné *)
          right.
          assert (Hbad: ~ jump_ok (IInstruction i) m.(RiscvMachine.getRegs) m.(RiscvMachine.getPc)).
          { intros Hjo. apply (proj1 (jump_ok_jmisb _ _ _ Hj)) in Hjo. rewrite Hjo in Ejm. discriminate Ejm. }
          destruct (run1_priv (Hw := Hw) RV32IM m mc h User z (IInstruction i) mid Hok (conj Hj Hbad) Hfg Hx Hl Hd0 H)
            as (out & le & Hp & Hpost).
          destruct (from_priv m mc h (IInstruction i) mid I Hok (ex_intro _ out (ex_intro _ le (conj Hp Hpost)))) as [T | O];
            [left; exact T | right; exact O].
        * left.
          assert (Hjo: jump_ok (IInstruction i) m.(RiscvMachine.getRegs) m.(RiscvMachine.getPc))
            by (apply (proj2 (jump_ok_jmisb _ _ _ Hj)); exact Ejm).
          exact (step_conf_nds (Hw := Hw) RV32IM m mc (of_hw h) User z (IInstruction i) K (fun _ => mid) mid _
                   Hj Hjo Hfg Hx Hl Hd0 H).
      + destruct (nonmem_dec i) as [Hnm | Hm].
        * left. exact (step_conf_naps (Hw := Hw) RV32IM m mc (of_hw h) User z (IInstruction i) K (fun _ => mid) mid _
                         (NAPS_tail_I i Hnj Hnm) Hfg Hx Hl Hd0 H).
        * destruct (mem_gate (of_hw h) User m.(RiscvMachine.getRegs) i) eqn:Eg.
          -- left. exact (step_conf_naprs (Hw := Hw) RV32IM m mc (of_hw h) User z i K (fun _ => mid) mid _
                            Hm Eg Hprot Hfg Hx Hl Hd0 H).
          -- (* accès refusé par la PMP *)
             right; left.
             destruct (run1_mem_fault RV32IM m mc (of_hw h) User z i (fun _ => mid) mid Hm Eg Hl Hd0 Hfg H)
               as (mach' & mc' & Hs & Hpost).
             exact (ex_intro _ _ (conj (TrapState_of_fault m mc h (pmp_cause (mem_at i))
                      (regToZ_unsigned (mem_addr m.(RiscvMachine.getRegs) i)) mach' mc' Hok
                      (pmp_cause_range _) (bits.unsigned_range _ Hpos) Hs) Hpost)).
    - (* MInstruction *)
      left. exact (step_conf_naps (Hw := Hw) RV32IM m mc (of_hw h) User z (MInstruction i) K (fun _ => mid) mid _
                     (NAPS_tail_M i) Hfg Hx Hl Hd0 H).
    - (* CSRInstruction *)
      right.
      destruct (run1_priv (Hw := Hw) RV32IM m mc h User z (CSRInstruction ci) mid Hok I Hfg Hx Hl Hd0 H) as (out & le & Hp & Hpost).
      destruct (from_priv m mc h (CSRInstruction ci) mid I Hok (ex_intro _ out (ex_intro _ le (conj Hp Hpost)))) as [T | O];
        [left; exact T | right; exact O].
  Qed.

  Lemma csr_range_of_verify ci : verify (CSRInstruction ci) RV32IM -> 0 <= csr_addr_of ci < 4096.
  Proof.
    intros [Hb _]. destruct ci; cbn [csr_addr_of]; try (split; lia);
      cbv [respects_bounds apply_InstructionMapper Verifier verify_I_system] in Hb; cbn in Hb; lia.
  Qed.

  (** Le successeur exact d'une instruction privilégiée de niveau utilisateur qui ne trappe pas :
      l'instruction est celle que décode le mot lu à [pc], [psem_ins] donne un résultat sans trap. *)
  Definition OtherNext (h: HW) (m: RiscvMachine) (mc: MetricLog) (s': MPrivMachine) : Prop :=
    exists z ins out le,
      Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z /\
      decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = ins /\
      psem_ins ins m.(RiscvMachine.getRegs) h User m.(RiscvMachine.getPc) = Some out /\ out.(o_tr) = false /\
      s' = apply_out out
             (RiscvMachine.withLeakageEvent le
                (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m))
             (addMetricLoads 1 mc).

  (** Un tel pas conserve [PC K] : mêmes CSR, même mode, mémoire et adresses exécutables inchangées, registres
      définis conservés. *)
  Lemma PC_OtherNext K h m mc s' :
    OtherNext h m mc s' -> PC K (mkMPrivMachine (mkM m mc) (of_hw h) User) s'.
  Proof.
    intros (z & ins & out & le & Hl & Hd & Hp & Ht & ->).
    pose proof (verify_decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) eq_refl) as Hvd.
    destruct Hvd as [Hv | Hinvalid].
    2: { exfalso. rewrite Hinvalid in Hd. subst ins. cbn [psem_ins] in Hp.
         destruct (memop _); [discriminate Hp|]. injection Hp as <-. cbn in Ht. discriminate Ht. }
    rewrite Hd in Hv.
    pose proof (ctor_RV32IM ins Hv) as Hctor. subst ins.
    destruct (decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z))) as [i | i | i | i | i | i | i | i | ci | i]
      eqn:Ed; cbn in Hctor; try contradiction Hctor.
    - (* IInstruction : saut désaligné, donc trap *)
      exfalso. cbn [psem_ins] in Hp. rewrite (jump_trap_tr _ _ _ _ _ _ Hp) in Ht. discriminate Ht.
    - (* MInstruction : pas d'effet privilégié *) cbn [psem_ins] in Hp. discriminate Hp.
    - (* CSRInstruction *)
      cbn [psem_ins] in Hp.
      destruct (psem_ci_user_notrap ci _ _ _ out (csr_range_of_verify ci Hv) Hp Ht) as (Hh & Hmd & Hnp & Hrg).
      destruct out as [regs' h' md' np tr]. cbn [o_h o_md o_npc o_regs] in Hh, Hmd, Hnp, Hrg.
      subst h' md' np.
      destruct m as [regs pc npc mem xa lg trc].
      unfold apply_out. cbn [o_regs o_npc o_h o_md].
      refine (conj _ (conj eq_refl eq_refl)).
      refine (conj (map.same_domain_refl _) (conj (fun x _ => eq_refl) (conj (fun x H => H) (conj (fun x _ H => H) _)))).
      intros r Hr. destruct Hrg as [-> | (rd & y & ->)]; [exact Hr | exact (setReg_defined regs rd y r Hr)].
  Qed.

  (** ** La phase utilisateur : de l'état initial jusqu'au trap *)
  Definition UStep (s: MPrivMachine) (mid: MPrivMachine -> Prop) : Prop :=
    s.(mpmode) = User /\
    mcomp_sat_priv (run1 RV32IM : M unit) s (fun _ => mid) mid.

  (** Toute exécution depuis [s] est sûre en mode utilisateur et atteint [P] ; aucun pas n'est fait
      en mode M (les états de [P] sont des états d'arrivée de trap). *)
  Definition UT (s: MPrivMachine) (P: MPrivMachine -> Prop) : Prop :=
    runsToNonDet.runsTo UStep s P.

  Lemma UT_machine t P : t.(mpmode) = Machine -> UT t P -> P t.
  Proof.
    intros Hm H. destruct H as [HP | mid Hs Hmid]; [exact HP|].
    destruct Hs as [Hu _]. rewrite Hm in Hu. discriminate Hu.
  Qed.


  (** Le successeur d'un état [s] (CSR [of_hw h]) par une instruction privilégiée sans trap. *)
  Definition OtherNextS (h: HW) (s s': MPrivMachine) : Prop :=
    OtherNext h s.(mpbase).(getMachine) s.(mpbase).(getMetrics) s'.

  (** [Phase K h0 s0 s Q] : toutes les exécutions depuis [s] (atteint à partir de [s0] sans toucher à [K],
      CSR [h0]) finissent par un état utilisateur [s'] dont le trap d'arrivée [t] vérifie [Q s' t], ou par
      une instruction privilégiée sans trap (cas non traité). *)
  Inductive Phase (K: word -> Prop) (h0: HW) (s0: MPrivMachine) :
    MPrivMachine -> (MPrivMachine -> MPrivMachine -> Prop) -> Prop :=
  | Ph_step s Q (mid: MPrivMachine -> Prop) :
      PC K s0 s -> UStep s mid ->
      (forall s', mid s' -> PC K s0 s' -> Phase K h0 s0 s' Q) -> Phase K h0 s0 s Q
  | Ph_trap s t Q : PC K s0 s -> TrapState h0 s t -> Q s t -> Phase K h0 s0 s Q
  | Ph_oth s Q (mid: MPrivMachine -> Prop) :
      PC K s0 s -> UStep s mid ->
      (forall s', mid s' -> OtherNextS h0 s s' -> Phase K h0 s0 s' Q) -> Phase K h0 s0 s Q.

  Lemma Phase_mono K h0 s0 s (Q Q': MPrivMachine -> MPrivMachine -> Prop) :
    (forall sl t, PC K s0 sl -> TrapState h0 sl t -> Q sl t -> Q' sl t) ->
    Phase K h0 s0 s Q -> Phase K h0 s0 s Q'.
  Proof.
    intros HQ H. induction H as [s Q1 mid Hpc Hstep Hmid IH | s t Q1 Hpc Ht Hq | s Q1 mid Hpc Hstep Hmid IH].
    - exact (Ph_step K h0 s0 s Q' mid Hpc Hstep (fun s' Hs Hp => IH s' Hs Hp HQ)).
    - exact (Ph_trap K h0 s0 s t Q' Hpc Ht (HQ s t Hpc Ht Hq)).
    - exact (Ph_oth K h0 s0 s Q' mid Hpc Hstep (fun s' Hs Ho => IH s' Hs Ho HQ)).
  Qed.

  Lemma ValidB_BC K m m' : ValidB m -> BC K m m' -> ValidB m'.
  Proof.
    intros [U D] (B1 & B2 & B3 & B4 & B5). split.
    - exact (map.same_domain_preserves_undef_on _ _ _ U B1).
    - intros x. destruct (D x) as [N|N]; [left; intro Hin; apply N; exact (B3 x Hin) | right; exact N].
  Qed.

  Theorem phase_of_UT K s0 h0 (P: MPrivMachine -> Prop) :
    @hw_ok width h0 -> s0.(mpcsrs) = of_hw h0 -> s0.(mpmode) = User ->
    (forall p, datap p -> data_gate (of_hw h0) User p = Some true -> okp K p) ->
    (forall t, P t -> t.(mpmode) = Machine) ->
    forall s, UT s P -> PC K s0 s -> ValidB s.(mpbase).(getMachine) ->
      Phase K h0 s0 s (fun _ t => P t).
  Proof.
    intros Hok0 Hcs0 Hmd0 Hprot HP s HUT.
    induction HUT as [s P0 HPs | s P0 midset Hstep Hmid IH]; intros HPC Hvalid.
    - exfalso. destruct HPC as (_ & _ & Hmd). pose proof (HP _ HPs) as Hm.
      rewrite Hmd, Hmd0 in Hm. discriminate Hm.
    - pose proof HPC as HPC0.
      destruct HPC as (Hbc & Hcs & Hmd).
      destruct Hstep as [Hu Hsat].
      destruct s as [[m mc] cs md]. cbn [mpbase mpcsrs mpmode getMachine getMetrics] in Hbc, Hcs, Hmd, Hu, Hvalid.
      rewrite Hcs0 in Hcs. subst cs. subst md.
      destruct (user_step_cases K h0 m mc midset Hok0 Hvalid Hprot Hsat)
        as [Hgood | [(t & Ht & Hmt) | Hoth]].
      + refine (Ph_step K h0 s0 _ _
                  (fun s' => midset s' /\ PC K (mkMPrivMachine (mkM m mc) (of_hw h0) User) s') HPC0
                  (conj eq_refl Hgood) _).
        intros s' (Hs' & Hpcs) _.
        pose proof (PC_trans K _ _ _ HPC0 Hpcs) as HPC'.
        refine (IH s' Hs' HP HPC' _).
        exact (ValidB_BC K _ _ Hvalid (proj1 Hpcs)).
      + pose proof Ht as Ht0.
        destruct Ht as (c & i & mach' & mc' & _ & _ & _ & _ & _ & Heq & _).
        assert (Hmode: t.(mpmode) = Machine) by (rewrite Heq; reflexivity).
        exact (Ph_trap K h0 s0 _ t _ HPC0 Ht0 (UT_machine t P0 Hmode (Hmid t Hmt))).
      + refine (Ph_oth K h0 s0 _ _ midset HPC0 (conj eq_refl Hsat) _).
        intros s' Hs' Hon.
        pose proof (PC_trans K _ _ _ HPC0 (PC_OtherNext K h0 _ _ s' Hon)) as HPC'.
        refine (IH s' Hs' HP HPC' _).
        exact (ValidB_BC K _ _ Hvalid (proj1 (PC_OtherNext K h0 _ _ s' Hon))).
  Qed.
End KernelPhase.
