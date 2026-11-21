(** * Témoins d'état des accès mémoire en mode User : toutes les hypothèses de [InvM_decexec_<I>_U] vraies ensemble (engendré par scripts/sail-gen-decexec-wit.py)

    [st_x] (l'état de mode U [st_u] de [SailResetWit], avec [x1] = 0x4000) et [s_mem N] (une machine de la spécification : [x1] = 0x4000, [pc] = 0, mémoire de [N] octets nuls
    à 0x4000, [mpcsrs] = [cs_u], mode User) avec la mémoire de Sail [mem0] (octets nuls) vérifient ensemble [InvM], [rel], [mrel], le privilège et le mode User, [MPRV] = 0, l'alignement,
    la région PMA qui apparie (lisible pour un chargement, inscriptible pour un rangement), [is_aligned_paddr], [htif_tohost_base = None], [pmp_gate] et [load_Z] ou [store_bytes].
    [wit_decexec_<I>_U] instancie [InvM_decexec_<I>_U] sur un mot concret ([lw x0, 0(x1)], [sw x0, 0(x1)], etc.) : ses hypothèses sont satisfaites, la conclusion en découle.

    Le mode Machine n'a pas de témoin ici (lacune nommée).

    Axiomes : ceux de [SailDecExecD] et [SailResetWit]. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Memory coqutil.Map.OfListWord coqutil.Word.Bitwidth coqutil.Word.Bitwidth32 coqutil.Word.LittleEndianList.
Require Import riscv.Utility.Utility riscv.Utility.BitSlice riscv.Spec.Decode riscv.Spec.Execute.
Require Import riscv.Spec.Machine.
Require processor.PmpSpec.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailExec
  Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailDecode Aizelin.Sail.SailRegs
  Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel
  Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailReset Aizelin.Sail.SailResetWit
  Aizelin.Sail.SailDecExecD.
Import Defs.
Local Open Scope Z_scope.

Definition st_x : sstate := sset st_u 1 (to_mw (ZToReg 16384 : W)).

Lemma st_x_prot : prot_same st_u st_x.
Proof. exact (prot_same_sset st_u 1 _). Qed.

Lemma st_x_InvM : InvM st_x cs_u.
Proof. exact (invM_noncsr st_u st_x cs_u st_x_prot u_InvM). Qed.

Lemma st_x_other (r: register) : r <> xreg 1 -> st_x r = st_u r.
Proof. intros H. unfold st_x, sset. cbn. apply supd_other. exact (not_eq_sym H). Qed.

Definition mem0 : pmem := fun _ => 0.

Lemma le_comb_zero (n: nat) : LittleEndianList.le_combine (List.repeat Byte.x00 n) = 0.
Proof. induction n as [|n IH]; [reflexivity | cbn [List.repeat]; unfold LittleEndianList.le_combine; fold LittleEndianList.le_combine; rewrite IH; reflexivity]. Qed.

Section Wit2.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Definition a_wit : W := ZToReg 16384.
  Definition m_n (n: nat) : Mem := map.of_list_word_at a_wit (List.repeat Byte.x00 n).
  Definition r_wit : Registers := map.put map.empty 1 (ZToReg 16384).
  Definition s_mem (n: nat) : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 0) (ZToReg 4) (m_n n) nil nil None) EmptyMetricLog) cs_u Spec.Machine.User.

  Lemma s_mem_mem (n: nat) : getMem (MetricRiscvMachine.getMachine (mpbase (s_mem n))) = m_n n.
  Proof. reflexivity. Qed.

  Lemma s_mem_csrs (n: nat) : mpcsrs (s_mem n) = cs_u.
  Proof. reflexivity. Qed.

  Lemma sgetr_1 (n: nat) : sgetr (s_mem n) 1 = ZToReg 16384.
  Proof.
    unfold sgetr, s_mem, sregs. cbn [mpbase MetricRiscvMachine.getMachine RiscvMachine.getRegs]. unfold MinimalMMIO.getReg, r_wit.
    vm_compute (((0 <? 1) && (1 <? 32))%bool). rewrite map.get_put_same. reflexivity.
  Qed.

  Lemma sgetr_0 (n: nat) : sgetr (s_mem n) 0 = ZToReg 0.
  Proof.
    unfold sgetr, s_mem, sregs. cbn [mpbase MetricRiscvMachine.getMachine RiscvMachine.getRegs]. unfold MinimalMMIO.getReg, r_wit.
    vm_compute (((0 <? 0) && (0 <? 32))%bool). reflexivity.
  Qed.

  Lemma sgetr_other (n: nat) (i: Z) : 1 <= i < 32 -> i <> 1 -> sgetr (s_mem n) i = ZToReg 0.
  Proof.
    intros Hi Hn. unfold sgetr, s_mem, sregs. cbn [mpbase MetricRiscvMachine.getMachine RiscvMachine.getRegs]. unfold MinimalMMIO.getReg, r_wit.
    assert (E: ((0 <? i) && (i <? 32))%bool = true) by (rewrite Bool.andb_true_iff, !Z.ltb_lt; lia). rewrite E.
    rewrite map.get_put_diff by lia. rewrite map.get_empty. reflexivity.
  Qed.

  Lemma mrel0 (n: nat) : @mrel Mem mem0 (m_n n).
  Proof.
    intros a b Ha H. unfold mem0. unfold m_n in H.
    rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)) in H.
    apply nth_error_In in H. apply List.repeat_spec in H. subst b. reflexivity.
  Qed.

  Lemma load0 (n: nat) : (n <= 4)%nat -> Memory.load_Z (width := 32) (m_n n) a_wit n = Some 0.
  Proof.
    intros Hn. unfold Memory.load_Z, m_n.
    rewrite (Memory.load_bytes_bytes_at (ltac:(lia) : 0 < 32) (List.repeat Byte.x00 n) a_wit n (List.repeat_length _ _)).
    - rewrite le_comb_zero. reflexivity.
    - lia.
  Qed.

  Lemma store_ex (n: nat) (v: ZmodDef.bits (8 * Z.of_nat n)) : (n <= 4)%nat -> exists m2, Memory.store_bytes n (m_n n) a_wit v = Some m2.
  Proof.
    intros Hn. unfold Memory.store_bytes. unfold coqutil.Map.Memory.store_Z, coqutil.Map.Memory.store_bytes.
    rewrite LittleEndianList.length_le_split.
    unfold m_n. rewrite (Memory.load_bytes_bytes_at (ltac:(lia) : 0 < 32) (List.repeat Byte.x00 n) a_wit n (List.repeat_length _ _)) by lia.
    eexists. reflexivity.
  Qed.

  Lemma st0_x_zero (k: Z) : 1 <= k < 32 -> uint (st_reset (xreg k)) = 0.
  Proof.
    intros Hi.
    assert (H: k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/ k = 9 \/ k = 10 \/ k = 11 \/ k = 12 \/ k = 13 \/ k = 14 \/ k = 15 \/ k = 16
      \/ k = 17 \/ k = 18 \/ k = 19 \/ k = 20 \/ k = 21 \/ k = 22 \/ k = 23 \/ k = 24 \/ k = 25 \/ k = 26 \/ k = 27 \/ k = 28 \/ k = 29 \/ k = 30 \/ k = 31) by lia.
    unfold st_reset. repeat (destruct H as [->|H]).
    all: try subst k.
    all: (rewrite supd_other by discriminate; rewrite supd_other by discriminate; vm_compute; reflexivity).
  Qed.

  Lemma rel_wit (n: nat) : rel st_x (s_mem n).
  Proof.
    split.
    - intros i Hi. apply mw_ext_gen. rewrite uint_to_mw.
      destruct (Z.eq_dec i 1) as [->|Hne].
      + rewrite sgetr_1. unfold st_x, sset. cbn. rewrite supd_same. rewrite uint_to_mw. reflexivity.
      + rewrite (sgetr_other n i Hi Hne).
        assert (H: i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/ i = 10 \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15 \/ i = 16
          \/ i = 17 \/ i = 18 \/ i = 19 \/ i = 20 \/ i = 21 \/ i = 22 \/ i = 23 \/ i = 24 \/ i = 25 \/ i = 26 \/ i = 27 \/ i = 28 \/ i = 29 \/ i = 30 \/ i = 31) by lia.
        repeat (destruct H as [->|H]).
        all: try subst i.
        all: try (exfalso; apply Hne; reflexivity).
        all: (rewrite st_x_other;
              [ rewrite !st_u_other by discriminate; rewrite st0_x_zero; [vm_compute; reflexivity | lia]
              | intro E; cbv [xreg] in E; cbn in E; first [discriminate E | congruence | (injection E as E1; discriminate E1)] ]).
    - apply mw_ext_gen. rewrite uint_to_mw. unfold st_x, sset. cbn. rewrite supd_other by discriminate.
      unfold spc, s_mem. cbn [mpbase MetricRiscvMachine.getMachine RiscvMachine.getPc]. vm_compute. reflexivity.
  Qed.

  (** LW : mot 0x0000A003 *)
  Lemma addr_eq_LW : (sgetr (s_mem 4) (ridx (Regidx (subrange_vec_dec (Ox"0000A003" : mword 32) 19 15))) + Zmod.of_Z (2 ^ 32) (sint (subrange_vec_dec (Ox"0000A003" : mword 32) 31 20)))%Zmod = a_wit.
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"0000A003" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    assert (E2: sint (subrange_vec_dec (Ox"0000A003" : mword 32) 31 20) = 0) by (vm_compute; reflexivity).
    rewrite E1, E2, sgetr_1. unfold a_wit. vm_compute. reflexivity.
  Qed.

  Lemma va_eq_LW : add_vec (sget st_x (ridx (Regidx (subrange_vec_dec (Ox"0000A003" : mword 32) 19 15)))) (sign_extend' 32 (subrange_vec_dec (Ox"0000A003" : mword 32) 31 20)) = (to_bits 32 16384 : mword 32).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"0000A003" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    rewrite E1. unfold sget. cbn [Z.eqb]. unfold st_x, sset. cbn. rewrite supd_same.
    apply mw_ext_gen. vm_compute. reflexivity.
  Qed.

  Lemma wit_decexec_LW_U :
    exists st' s', runm (encdec_backwards (Ox"0000A003" : mword 32) >>= fun i => execute i) (st_x, mem0) = Some (RETIRE_SUCCESS, (st', mem0))
      /\ exec_free (Execute.execute (decode RV32IM (uint (Ox"0000A003" : mword 32)))) (s_mem 4) = ONormal tt s'
      /\ rel st' s' /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase (s_mem 4))) /\ InvM st' (mpcsrs s').
  Proof.
    pose proof (InvM_decexec_LW_U (Ox"0000A003" : mword 32) st_x mem0 (s_mem 4) ram_region 0) as H. cbv zeta in H.
    refine (H _ (rel_wit 4) _ _ _ _ _ _ _ _ _ _ _ _).
    - unfold known. vm_compute. reflexivity.
    - rewrite s_mem_mem. exact (mrel0 4).
    - rewrite st_x_other by discriminate. exact u_priv.
    - reflexivity.
    - rewrite st_x_other by discriminate. rewrite !st_u_other by discriminate. vm_compute. reflexivity.
    - rewrite va_eq_LW. vm_compute. reflexivity.
    - rewrite va_eq_LW. rewrite st_x_other by discriminate. rewrite u_regions. vm_compute. reflexivity.
    - reflexivity.
    - rewrite va_eq_LW. vm_compute. reflexivity.
    - rewrite st_x_other by discriminate. rewrite !st_u_other by discriminate. vm_compute. reflexivity.
    - rewrite addr_eq_LW. rewrite s_mem_csrs. change (mpmode (s_mem 4)) with Spec.Machine.User. unfold a_wit. vm_compute. reflexivity.
    - rewrite s_mem_mem, addr_eq_LW. exact (load0 4 ltac:(lia)).
    - rewrite s_mem_csrs. exact st_x_InvM.
  Qed.

  (** LB : mot 0x00008003 *)
  Lemma addr_eq_LB : (sgetr (s_mem 1) (ridx (Regidx (subrange_vec_dec (Ox"00008003" : mword 32) 19 15))) + Zmod.of_Z (2 ^ 32) (sint (subrange_vec_dec (Ox"00008003" : mword 32) 31 20)))%Zmod = a_wit.
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"00008003" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    assert (E2: sint (subrange_vec_dec (Ox"00008003" : mword 32) 31 20) = 0) by (vm_compute; reflexivity).
    rewrite E1, E2, sgetr_1. unfold a_wit. vm_compute. reflexivity.
  Qed.

  Lemma va_eq_LB : add_vec (sget st_x (ridx (Regidx (subrange_vec_dec (Ox"00008003" : mword 32) 19 15)))) (sign_extend' 32 (subrange_vec_dec (Ox"00008003" : mword 32) 31 20)) = (to_bits 32 16384 : mword 32).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"00008003" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    rewrite E1. unfold sget. cbn [Z.eqb]. unfold st_x, sset. cbn. rewrite supd_same.
    apply mw_ext_gen. vm_compute. reflexivity.
  Qed.

  Lemma wit_decexec_LB_U :
    exists st' s', runm (encdec_backwards (Ox"00008003" : mword 32) >>= fun i => execute i) (st_x, mem0) = Some (RETIRE_SUCCESS, (st', mem0))
      /\ exec_free (Execute.execute (decode RV32IM (uint (Ox"00008003" : mword 32)))) (s_mem 1) = ONormal tt s'
      /\ rel st' s' /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase (s_mem 1))) /\ InvM st' (mpcsrs s').
  Proof.
    pose proof (InvM_decexec_LB_U (Ox"00008003" : mword 32) st_x mem0 (s_mem 1) ram_region 0) as H. cbv zeta in H.
    refine (H _ (rel_wit 1) _ _ _ _ _ _ _ _ _ _ _ _).
    - unfold known. vm_compute. reflexivity.
    - rewrite s_mem_mem. exact (mrel0 1).
    - rewrite st_x_other by discriminate. exact u_priv.
    - reflexivity.
    - rewrite st_x_other by discriminate. rewrite !st_u_other by discriminate. vm_compute. reflexivity.
    - rewrite va_eq_LB. vm_compute. reflexivity.
    - rewrite va_eq_LB. rewrite st_x_other by discriminate. rewrite u_regions. vm_compute. reflexivity.
    - reflexivity.
    - rewrite va_eq_LB. vm_compute. reflexivity.
    - rewrite st_x_other by discriminate. rewrite !st_u_other by discriminate. vm_compute. reflexivity.
    - rewrite addr_eq_LB. rewrite s_mem_csrs. change (mpmode (s_mem 1)) with Spec.Machine.User. unfold a_wit. vm_compute. reflexivity.
    - rewrite s_mem_mem, addr_eq_LB. exact (load0 1 ltac:(lia)).
    - rewrite s_mem_csrs. exact st_x_InvM.
  Qed.

  (** LH : mot 0x00009003 *)
  Lemma addr_eq_LH : (sgetr (s_mem 2) (ridx (Regidx (subrange_vec_dec (Ox"00009003" : mword 32) 19 15))) + Zmod.of_Z (2 ^ 32) (sint (subrange_vec_dec (Ox"00009003" : mword 32) 31 20)))%Zmod = a_wit.
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"00009003" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    assert (E2: sint (subrange_vec_dec (Ox"00009003" : mword 32) 31 20) = 0) by (vm_compute; reflexivity).
    rewrite E1, E2, sgetr_1. unfold a_wit. vm_compute. reflexivity.
  Qed.

  Lemma va_eq_LH : add_vec (sget st_x (ridx (Regidx (subrange_vec_dec (Ox"00009003" : mword 32) 19 15)))) (sign_extend' 32 (subrange_vec_dec (Ox"00009003" : mword 32) 31 20)) = (to_bits 32 16384 : mword 32).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"00009003" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    rewrite E1. unfold sget. cbn [Z.eqb]. unfold st_x, sset. cbn. rewrite supd_same.
    apply mw_ext_gen. vm_compute. reflexivity.
  Qed.

  Lemma wit_decexec_LH_U :
    exists st' s', runm (encdec_backwards (Ox"00009003" : mword 32) >>= fun i => execute i) (st_x, mem0) = Some (RETIRE_SUCCESS, (st', mem0))
      /\ exec_free (Execute.execute (decode RV32IM (uint (Ox"00009003" : mword 32)))) (s_mem 2) = ONormal tt s'
      /\ rel st' s' /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase (s_mem 2))) /\ InvM st' (mpcsrs s').
  Proof.
    pose proof (InvM_decexec_LH_U (Ox"00009003" : mword 32) st_x mem0 (s_mem 2) ram_region 0) as H. cbv zeta in H.
    refine (H _ (rel_wit 2) _ _ _ _ _ _ _ _ _ _ _ _).
    - unfold known. vm_compute. reflexivity.
    - rewrite s_mem_mem. exact (mrel0 2).
    - rewrite st_x_other by discriminate. exact u_priv.
    - reflexivity.
    - rewrite st_x_other by discriminate. rewrite !st_u_other by discriminate. vm_compute. reflexivity.
    - rewrite va_eq_LH. vm_compute. reflexivity.
    - rewrite va_eq_LH. rewrite st_x_other by discriminate. rewrite u_regions. vm_compute. reflexivity.
    - reflexivity.
    - rewrite va_eq_LH. vm_compute. reflexivity.
    - rewrite st_x_other by discriminate. rewrite !st_u_other by discriminate. vm_compute. reflexivity.
    - rewrite addr_eq_LH. rewrite s_mem_csrs. change (mpmode (s_mem 2)) with Spec.Machine.User. unfold a_wit. vm_compute. reflexivity.
    - rewrite s_mem_mem, addr_eq_LH. exact (load0 2 ltac:(lia)).
    - rewrite s_mem_csrs. exact st_x_InvM.
  Qed.

  (** LBU : mot 0x0000C003 *)
  Lemma addr_eq_LBU : (sgetr (s_mem 1) (ridx (Regidx (subrange_vec_dec (Ox"0000C003" : mword 32) 19 15))) + Zmod.of_Z (2 ^ 32) (sint (subrange_vec_dec (Ox"0000C003" : mword 32) 31 20)))%Zmod = a_wit.
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"0000C003" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    assert (E2: sint (subrange_vec_dec (Ox"0000C003" : mword 32) 31 20) = 0) by (vm_compute; reflexivity).
    rewrite E1, E2, sgetr_1. unfold a_wit. vm_compute. reflexivity.
  Qed.

  Lemma va_eq_LBU : add_vec (sget st_x (ridx (Regidx (subrange_vec_dec (Ox"0000C003" : mword 32) 19 15)))) (sign_extend' 32 (subrange_vec_dec (Ox"0000C003" : mword 32) 31 20)) = (to_bits 32 16384 : mword 32).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"0000C003" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    rewrite E1. unfold sget. cbn [Z.eqb]. unfold st_x, sset. cbn. rewrite supd_same.
    apply mw_ext_gen. vm_compute. reflexivity.
  Qed.

  Lemma wit_decexec_LBU_U :
    exists st' s', runm (encdec_backwards (Ox"0000C003" : mword 32) >>= fun i => execute i) (st_x, mem0) = Some (RETIRE_SUCCESS, (st', mem0))
      /\ exec_free (Execute.execute (decode RV32IM (uint (Ox"0000C003" : mword 32)))) (s_mem 1) = ONormal tt s'
      /\ rel st' s' /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase (s_mem 1))) /\ InvM st' (mpcsrs s').
  Proof.
    pose proof (InvM_decexec_LBU_U (Ox"0000C003" : mword 32) st_x mem0 (s_mem 1) ram_region 0) as H. cbv zeta in H.
    refine (H _ (rel_wit 1) _ _ _ _ _ _ _ _ _ _ _ _).
    - unfold known. vm_compute. reflexivity.
    - rewrite s_mem_mem. exact (mrel0 1).
    - rewrite st_x_other by discriminate. exact u_priv.
    - reflexivity.
    - rewrite st_x_other by discriminate. rewrite !st_u_other by discriminate. vm_compute. reflexivity.
    - rewrite va_eq_LBU. vm_compute. reflexivity.
    - rewrite va_eq_LBU. rewrite st_x_other by discriminate. rewrite u_regions. vm_compute. reflexivity.
    - reflexivity.
    - rewrite va_eq_LBU. vm_compute. reflexivity.
    - rewrite st_x_other by discriminate. rewrite !st_u_other by discriminate. vm_compute. reflexivity.
    - rewrite addr_eq_LBU. rewrite s_mem_csrs. change (mpmode (s_mem 1)) with Spec.Machine.User. unfold a_wit. vm_compute. reflexivity.
    - rewrite s_mem_mem, addr_eq_LBU. exact (load0 1 ltac:(lia)).
    - rewrite s_mem_csrs. exact st_x_InvM.
  Qed.

  (** LHU : mot 0x0000D003 *)
  Lemma addr_eq_LHU : (sgetr (s_mem 2) (ridx (Regidx (subrange_vec_dec (Ox"0000D003" : mword 32) 19 15))) + Zmod.of_Z (2 ^ 32) (sint (subrange_vec_dec (Ox"0000D003" : mword 32) 31 20)))%Zmod = a_wit.
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"0000D003" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    assert (E2: sint (subrange_vec_dec (Ox"0000D003" : mword 32) 31 20) = 0) by (vm_compute; reflexivity).
    rewrite E1, E2, sgetr_1. unfold a_wit. vm_compute. reflexivity.
  Qed.

  Lemma va_eq_LHU : add_vec (sget st_x (ridx (Regidx (subrange_vec_dec (Ox"0000D003" : mword 32) 19 15)))) (sign_extend' 32 (subrange_vec_dec (Ox"0000D003" : mword 32) 31 20)) = (to_bits 32 16384 : mword 32).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"0000D003" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    rewrite E1. unfold sget. cbn [Z.eqb]. unfold st_x, sset. cbn. rewrite supd_same.
    apply mw_ext_gen. vm_compute. reflexivity.
  Qed.

  Lemma wit_decexec_LHU_U :
    exists st' s', runm (encdec_backwards (Ox"0000D003" : mword 32) >>= fun i => execute i) (st_x, mem0) = Some (RETIRE_SUCCESS, (st', mem0))
      /\ exec_free (Execute.execute (decode RV32IM (uint (Ox"0000D003" : mword 32)))) (s_mem 2) = ONormal tt s'
      /\ rel st' s' /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase (s_mem 2))) /\ InvM st' (mpcsrs s').
  Proof.
    pose proof (InvM_decexec_LHU_U (Ox"0000D003" : mword 32) st_x mem0 (s_mem 2) ram_region 0) as H. cbv zeta in H.
    refine (H _ (rel_wit 2) _ _ _ _ _ _ _ _ _ _ _ _).
    - unfold known. vm_compute. reflexivity.
    - rewrite s_mem_mem. exact (mrel0 2).
    - rewrite st_x_other by discriminate. exact u_priv.
    - reflexivity.
    - rewrite st_x_other by discriminate. rewrite !st_u_other by discriminate. vm_compute. reflexivity.
    - rewrite va_eq_LHU. vm_compute. reflexivity.
    - rewrite va_eq_LHU. rewrite st_x_other by discriminate. rewrite u_regions. vm_compute. reflexivity.
    - reflexivity.
    - rewrite va_eq_LHU. vm_compute. reflexivity.
    - rewrite st_x_other by discriminate. rewrite !st_u_other by discriminate. vm_compute. reflexivity.
    - rewrite addr_eq_LHU. rewrite s_mem_csrs. change (mpmode (s_mem 2)) with Spec.Machine.User. unfold a_wit. vm_compute. reflexivity.
    - rewrite s_mem_mem, addr_eq_LHU. exact (load0 2 ltac:(lia)).
    - rewrite s_mem_csrs. exact st_x_InvM.
  Qed.

  (** SW : mot 0x0000A023 *)
  Lemma addr_eq_SW : (sgetr (s_mem 4) (ridx (Regidx (subrange_vec_dec (Ox"0000A023" : mword 32) 19 15))) + Zmod.of_Z (2 ^ 32) (sint (concat_vec (subrange_vec_dec (Ox"0000A023" : mword 32) 31 25) (subrange_vec_dec (Ox"0000A023" : mword 32) 11 7))))%Zmod = a_wit.
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"0000A023" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    assert (E2: sint (concat_vec (subrange_vec_dec (Ox"0000A023" : mword 32) 31 25) (subrange_vec_dec (Ox"0000A023" : mword 32) 11 7)) = 0) by (vm_compute; reflexivity).
    rewrite E1, E2, sgetr_1. unfold a_wit. vm_compute. reflexivity.
  Qed.

  Lemma va_eq_SW : add_vec (sget st_x (ridx (Regidx (subrange_vec_dec (Ox"0000A023" : mword 32) 19 15)))) (sign_extend' 32 (concat_vec (subrange_vec_dec (Ox"0000A023" : mword 32) 31 25) (subrange_vec_dec (Ox"0000A023" : mword 32) 11 7))) = (to_bits 32 16384 : mword 32).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"0000A023" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    rewrite E1. unfold sget. cbn [Z.eqb]. unfold st_x, sset. cbn. rewrite supd_same.
    apply mw_ext_gen. vm_compute. reflexivity.
  Qed.

  Lemma wit_decexec_SW_U :
    exists mem' s', runm (encdec_backwards (Ox"0000A023" : mword 32) >>= fun i => execute i) (st_x, mem0) = Some (RETIRE_SUCCESS, (st_x, mem'))
      /\ exec_free (Execute.execute (decode RV32IM (uint (Ox"0000A023" : mword 32)))) (s_mem 4) = ONormal tt s'
      /\ rel st_x s' /\ @mrel Mem mem' (getMem (MetricRiscvMachine.getMachine (mpbase s'))) /\ InvM st_x (mpcsrs s').
  Proof.
    destruct (store_ex 4 (regToInt32 (ZToReg 0)) ltac:(lia)) as [m2 Hm2].
    pose proof (InvM_decexec_SW_U (Ox"0000A023" : mword 32) st_x mem0 (s_mem 4) ram_region m2) as H. cbv zeta in H.
    refine (H _ (rel_wit 4) _ _ _ _ _ _ _ _ _ _ _ _).
    - unfold known. vm_compute. reflexivity.
    - rewrite s_mem_mem. exact (mrel0 4).
    - rewrite st_x_other by discriminate. exact u_priv.
    - reflexivity.
    - rewrite st_x_other by discriminate. rewrite !st_u_other by discriminate. vm_compute. reflexivity.
    - rewrite va_eq_SW. vm_compute. reflexivity.
    - rewrite va_eq_SW. rewrite st_x_other by discriminate. rewrite u_regions. vm_compute. reflexivity.
    - reflexivity.
    - rewrite va_eq_SW. vm_compute. reflexivity.
    - rewrite st_x_other by discriminate. rewrite !st_u_other by discriminate. vm_compute. reflexivity.
    - rewrite addr_eq_SW. rewrite s_mem_csrs. change (mpmode (s_mem 4)) with Spec.Machine.User. unfold a_wit. vm_compute. reflexivity.
    - rewrite s_mem_mem, addr_eq_SW.
      assert (E3: ridx (Regidx (subrange_vec_dec (Ox"0000A023" : mword 32) 24 20)) = 0) by (vm_compute; reflexivity).
      rewrite E3, sgetr_0. exact Hm2.
    - rewrite s_mem_csrs. exact st_x_InvM.
  Qed.

  (** SB : mot 0x00008023 *)
  Lemma addr_eq_SB : (sgetr (s_mem 1) (ridx (Regidx (subrange_vec_dec (Ox"00008023" : mword 32) 19 15))) + Zmod.of_Z (2 ^ 32) (sint (concat_vec (subrange_vec_dec (Ox"00008023" : mword 32) 31 25) (subrange_vec_dec (Ox"00008023" : mword 32) 11 7))))%Zmod = a_wit.
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"00008023" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    assert (E2: sint (concat_vec (subrange_vec_dec (Ox"00008023" : mword 32) 31 25) (subrange_vec_dec (Ox"00008023" : mword 32) 11 7)) = 0) by (vm_compute; reflexivity).
    rewrite E1, E2, sgetr_1. unfold a_wit. vm_compute. reflexivity.
  Qed.

  Lemma va_eq_SB : add_vec (sget st_x (ridx (Regidx (subrange_vec_dec (Ox"00008023" : mword 32) 19 15)))) (sign_extend' 32 (concat_vec (subrange_vec_dec (Ox"00008023" : mword 32) 31 25) (subrange_vec_dec (Ox"00008023" : mword 32) 11 7))) = (to_bits 32 16384 : mword 32).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"00008023" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    rewrite E1. unfold sget. cbn [Z.eqb]. unfold st_x, sset. cbn. rewrite supd_same.
    apply mw_ext_gen. vm_compute. reflexivity.
  Qed.

  Lemma wit_decexec_SB_U :
    exists mem' s', runm (encdec_backwards (Ox"00008023" : mword 32) >>= fun i => execute i) (st_x, mem0) = Some (RETIRE_SUCCESS, (st_x, mem'))
      /\ exec_free (Execute.execute (decode RV32IM (uint (Ox"00008023" : mword 32)))) (s_mem 1) = ONormal tt s'
      /\ rel st_x s' /\ @mrel Mem mem' (getMem (MetricRiscvMachine.getMachine (mpbase s'))) /\ InvM st_x (mpcsrs s').
  Proof.
    destruct (store_ex 1 (regToInt8 (ZToReg 0)) ltac:(lia)) as [m2 Hm2].
    pose proof (InvM_decexec_SB_U (Ox"00008023" : mword 32) st_x mem0 (s_mem 1) ram_region m2) as H. cbv zeta in H.
    refine (H _ (rel_wit 1) _ _ _ _ _ _ _ _ _ _ _ _).
    - unfold known. vm_compute. reflexivity.
    - rewrite s_mem_mem. exact (mrel0 1).
    - rewrite st_x_other by discriminate. exact u_priv.
    - reflexivity.
    - rewrite st_x_other by discriminate. rewrite !st_u_other by discriminate. vm_compute. reflexivity.
    - rewrite va_eq_SB. vm_compute. reflexivity.
    - rewrite va_eq_SB. rewrite st_x_other by discriminate. rewrite u_regions. vm_compute. reflexivity.
    - reflexivity.
    - rewrite va_eq_SB. vm_compute. reflexivity.
    - rewrite st_x_other by discriminate. rewrite !st_u_other by discriminate. vm_compute. reflexivity.
    - rewrite addr_eq_SB. rewrite s_mem_csrs. change (mpmode (s_mem 1)) with Spec.Machine.User. unfold a_wit. vm_compute. reflexivity.
    - rewrite s_mem_mem, addr_eq_SB.
      assert (E3: ridx (Regidx (subrange_vec_dec (Ox"00008023" : mword 32) 24 20)) = 0) by (vm_compute; reflexivity).
      rewrite E3, sgetr_0. exact Hm2.
    - rewrite s_mem_csrs. exact st_x_InvM.
  Qed.

  (** SH : mot 0x00009023 *)
  Lemma addr_eq_SH : (sgetr (s_mem 2) (ridx (Regidx (subrange_vec_dec (Ox"00009023" : mword 32) 19 15))) + Zmod.of_Z (2 ^ 32) (sint (concat_vec (subrange_vec_dec (Ox"00009023" : mword 32) 31 25) (subrange_vec_dec (Ox"00009023" : mword 32) 11 7))))%Zmod = a_wit.
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"00009023" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    assert (E2: sint (concat_vec (subrange_vec_dec (Ox"00009023" : mword 32) 31 25) (subrange_vec_dec (Ox"00009023" : mword 32) 11 7)) = 0) by (vm_compute; reflexivity).
    rewrite E1, E2, sgetr_1. unfold a_wit. vm_compute. reflexivity.
  Qed.

  Lemma va_eq_SH : add_vec (sget st_x (ridx (Regidx (subrange_vec_dec (Ox"00009023" : mword 32) 19 15)))) (sign_extend' 32 (concat_vec (subrange_vec_dec (Ox"00009023" : mword 32) 31 25) (subrange_vec_dec (Ox"00009023" : mword 32) 11 7))) = (to_bits 32 16384 : mword 32).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"00009023" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    rewrite E1. unfold sget. cbn [Z.eqb]. unfold st_x, sset. cbn. rewrite supd_same.
    apply mw_ext_gen. vm_compute. reflexivity.
  Qed.

  Lemma wit_decexec_SH_U :
    exists mem' s', runm (encdec_backwards (Ox"00009023" : mword 32) >>= fun i => execute i) (st_x, mem0) = Some (RETIRE_SUCCESS, (st_x, mem'))
      /\ exec_free (Execute.execute (decode RV32IM (uint (Ox"00009023" : mword 32)))) (s_mem 2) = ONormal tt s'
      /\ rel st_x s' /\ @mrel Mem mem' (getMem (MetricRiscvMachine.getMachine (mpbase s'))) /\ InvM st_x (mpcsrs s').
  Proof.
    destruct (store_ex 2 (regToInt16 (ZToReg 0)) ltac:(lia)) as [m2 Hm2].
    pose proof (InvM_decexec_SH_U (Ox"00009023" : mword 32) st_x mem0 (s_mem 2) ram_region m2) as H. cbv zeta in H.
    refine (H _ (rel_wit 2) _ _ _ _ _ _ _ _ _ _ _ _).
    - unfold known. vm_compute. reflexivity.
    - rewrite s_mem_mem. exact (mrel0 2).
    - rewrite st_x_other by discriminate. exact u_priv.
    - reflexivity.
    - rewrite st_x_other by discriminate. rewrite !st_u_other by discriminate. vm_compute. reflexivity.
    - rewrite va_eq_SH. vm_compute. reflexivity.
    - rewrite va_eq_SH. rewrite st_x_other by discriminate. rewrite u_regions. vm_compute. reflexivity.
    - reflexivity.
    - rewrite va_eq_SH. vm_compute. reflexivity.
    - rewrite st_x_other by discriminate. rewrite !st_u_other by discriminate. vm_compute. reflexivity.
    - rewrite addr_eq_SH. rewrite s_mem_csrs. change (mpmode (s_mem 2)) with Spec.Machine.User. unfold a_wit. vm_compute. reflexivity.
    - rewrite s_mem_mem, addr_eq_SH.
      assert (E3: ridx (Regidx (subrange_vec_dec (Ox"00009023" : mword 32) 24 20)) = 0) by (vm_compute; reflexivity).
      rewrite E3, sgetr_0. exact Hm2.
    - rewrite s_mem_csrs. exact st_x_InvM.
  Qed.
End Wit2.
