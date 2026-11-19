(** * Témoin d'état d'un chargement en mode User : toutes les hypothèses de [InvM_decexec_LW_U] vraies ensemble

    [st_x] (l'état de mode U [st_u] de [SailResetWit], avec [x1] = 0x4000) et [s_mem] (une machine de la spécification : [x1] = 0x4000, [pc] = 0, mémoire de quatre octets nuls
    à 0x4000, [mpcsrs] = [cs_u], mode User) avec la mémoire de Sail [mem0] (octets nuls) vérifient ensemble [InvM], [rel], [mrel], le privilège et le mode User, [MPRV] = 0, l'alignement,
    la région PMA lisible qui apparie, [is_aligned_paddr], [htif_tohost_base = None], [pmp_gate] et [load_Z].  [wit_decexec_LW_U] instancie [InvM_decexec_LW_U] sur le mot 0x0000A003
    ([lw x0, 0(x1)]) : ses hypothèses sont satisfaites, la conclusion en découle.

    Le mode Machine n'a pas de témoin ici (lacune nommée).

    Axiomes : ceux de [SailDecExecD] et [SailResetWit]. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Memory coqutil.Map.OfListWord coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.BitSlice riscv.Spec.Decode riscv.Spec.Execute.
Require Import riscv.Spec.Machine.
Require processor.PmpSpec.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging riscv.Platform.MinimalMMIO.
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

Section Wit2.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Definition bytes0 : list Init.Byte.byte := Byte.x00 :: Byte.x00 :: Byte.x00 :: Byte.x00 :: nil.
  Definition a_wit : W := ZToReg 16384.
  Definition m_wit : Mem := map.of_list_word_at a_wit bytes0.
  Definition r_wit : Registers := map.put map.empty 1 (ZToReg 16384).
  Definition s_mem : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 0) (ZToReg 4) m_wit nil nil None) EmptyMetricLog) cs_u Spec.Machine.User.

  Lemma s_mem_mem : getMem (MetricRiscvMachine.getMachine (mpbase s_mem)) = m_wit.
  Proof. reflexivity. Qed.

  Lemma s_mem_csrs : mpcsrs s_mem = cs_u.
  Proof. reflexivity. Qed.

  Lemma sgetr_1 : sgetr s_mem 1 = ZToReg 16384.
  Proof.
    unfold sgetr, s_mem, sregs. cbn [mpbase MetricRiscvMachine.getMachine RiscvMachine.getRegs]. unfold MinimalMMIO.getReg, r_wit.
    vm_compute (((0 <? 1) && (1 <? 32))%bool). rewrite map.get_put_same. reflexivity.
  Qed.

  Lemma sgetr_other (i: Z) : 1 <= i < 32 -> i <> 1 -> sgetr s_mem i = ZToReg 0.
  Proof.
    intros Hi Hn. unfold sgetr, s_mem, sregs. cbn [mpbase MetricRiscvMachine.getMachine RiscvMachine.getRegs]. unfold MinimalMMIO.getReg, r_wit.
    assert (E: ((0 <? i) && (i <? 32))%bool = true) by (rewrite Bool.andb_true_iff, !Z.ltb_lt; lia). rewrite E.
    rewrite map.get_put_diff by lia. rewrite map.get_empty. reflexivity.
  Qed.

  Lemma mrel0 : @mrel Mem mem0 m_wit.
  Proof.
    intros a b Ha H. unfold mem0. unfold m_wit in H.
    rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)) in H.
    destruct (Z.to_nat (Zmod.unsigned (bits.of_Z 32 a - a_wit))) as [|[|[|[|n]]]]; cbn in H;
      try (inversion H; subst; reflexivity); try (destruct n; discriminate).
  Qed.

  Lemma load0 : Memory.load_Z (width := 32) m_wit a_wit 4 = Some 0.
  Proof.
    unfold Memory.load_Z, m_wit.
    rewrite (Memory.load_bytes_bytes_at (ltac:(lia) : 0 < 32) bytes0 a_wit 4 eq_refl).
    - reflexivity.
    - lia.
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

  Lemma rel_wit : rel st_x s_mem.
  Proof.
    split.
    - intros i Hi. apply mw_ext_gen. rewrite uint_to_mw.
      destruct (Z.eq_dec i 1) as [->|Hne].
      + rewrite sgetr_1. unfold st_x, sset. cbn. rewrite supd_same. rewrite uint_to_mw. reflexivity.
      + rewrite (sgetr_other i Hi Hne).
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

  Lemma addr_eq : (sgetr s_mem (ridx (Regidx (subrange_vec_dec (Ox"0000A003" : mword 32) 19 15))) + Zmod.of_Z (2 ^ 32) (sint (subrange_vec_dec (Ox"0000A003" : mword 32) 31 20)))%Zmod = a_wit.
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"0000A003" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    assert (E2: sint (subrange_vec_dec (Ox"0000A003" : mword 32) 31 20) = 0) by (vm_compute; reflexivity).
    rewrite E1, E2, sgetr_1. unfold a_wit. vm_compute. reflexivity.
  Qed.

  Lemma va_eq : add_vec (sget st_x (ridx (Regidx (subrange_vec_dec (Ox"0000A003" : mword 32) 19 15)))) (sign_extend' 32 (subrange_vec_dec (Ox"0000A003" : mword 32) 31 20))
    = (to_bits 32 16384 : mword 32).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"0000A003" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    rewrite E1. unfold sget. cbn [Z.eqb]. unfold st_x, sset. cbn. rewrite supd_same.
    apply mw_ext_gen. vm_compute. reflexivity.
  Qed.

  Lemma wit_decexec_LW_U :
    exists st' s', runm (encdec_backwards (Ox"0000A003" : mword 32) >>= fun i => execute i) (st_x, mem0) = Some (RETIRE_SUCCESS, (st', mem0))
      /\ exec_free (Execute.execute (decode RV32IM (uint (Ox"0000A003" : mword 32)))) s_mem = ONormal tt s'
      /\ rel st' s' /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase s_mem)) /\ InvM st' (mpcsrs s').
  Proof.
    pose proof (InvM_decexec_LW_U (Ox"0000A003") st_x mem0 s_mem ram_region 0) as H. cbv zeta in H.
    refine (H _ rel_wit _ _ _ _ _ _ _ _ _ _ _ _).
    - unfold known. vm_compute. reflexivity.
    - rewrite s_mem_mem. exact mrel0.
    - rewrite st_x_other by discriminate. exact u_priv.
    - reflexivity.
    - rewrite st_x_other by discriminate. rewrite !st_u_other by discriminate. vm_compute. reflexivity.
    - rewrite va_eq. vm_compute. reflexivity.
    - rewrite va_eq. rewrite st_x_other by discriminate. rewrite u_regions. vm_compute. reflexivity.
    - reflexivity.
    - rewrite va_eq. vm_compute. reflexivity.
    - rewrite st_x_other by discriminate. rewrite !st_u_other by discriminate. vm_compute. reflexivity.
    - rewrite addr_eq. rewrite s_mem_csrs. change (mpmode s_mem) with Spec.Machine.User. unfold a_wit. vm_compute. reflexivity.
    - rewrite s_mem_mem, addr_eq. exact load0.
    - rewrite s_mem_csrs. exact st_x_InvM.
  Qed.
End Wit2.
