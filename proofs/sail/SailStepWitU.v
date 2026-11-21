(** * Témoin du pas en mode Utilisateur : [addi x1, x0, 1] à 0x2000, PMP acceptante

    [step_wit_compute_U] instancie [SailStepUA.sail_step_compute_U] à un état de mode User : [st_pu] = [st_x] ([st_u] de [SailResetWit] : privilège User, PMP du processus 0 [cs_u], une région PMA, [x1] = 0x4000)
    avec [PC] = 0x2000, dans la fenêtre de code que la PMP laisse exécuter ([cfgP0] : entrée 1, TOR, R et X, [0x2000, 0x3000)).  Mémoire de Sail [memU] et machine de la spécification [s_U] (mêmes registres,
    [pc] = 0x2000, [nextPc] = 0x2004, [mpcsrs] = [cs_u], mode User) dont les quatre octets à 0x2000 sont ceux de 0x00100093, adresses 0x2000 à 0x2003 exécutables.  Toutes les hypothèses sont vraies ensemble
    ([pmp_gate Fetch] accepte en mode User, [elp] n'attend pas de landing pad).

    Axiomes : ceux de [SailStepUA] et [SailResetWit]. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Memory coqutil.Map.OfListWord coqutil.Word.Bitwidth coqutil.Word.Bitwidth32 coqutil.Word.LittleEndianList.
Require Import riscv.Utility.Utility riscv.Utility.FreeMonad riscv.Utility.Monads riscv.Spec.Decode riscv.Spec.Execute riscv.Spec.Machine riscv.Spec.Primitives.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging riscv.Platform.Memory.
Require Import riscv.Platform.Run.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailDecode
  Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailReset Aizelin.Sail.SailResetWit
  Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailDecExecA Aizelin.Sail.SailDecExecWit2 Aizelin.Sail.SailDecExecWitM Aizelin.Sail.SailStepA Aizelin.Sail.SailStepUA.
Import Defs.
Local Open Scope Z_scope.

Definition st_pu : sstate := supd st_x PC (to_mw (ZToReg 8192 : W)).

Lemma st_pu_PC : st_pu PC = to_mw (ZToReg 8192 : W).
Proof. unfold st_pu. apply supd_same. Qed.

Lemma st_pu_other (r: register) : r <> PC -> r <> xreg 1 -> st_pu r = st_u r.
Proof. intros H1 H2. unfold st_pu. rewrite supd_other by (exact (not_eq_sym H1)). apply st_x_other. exact H2. Qed.

Lemma st_pu_InvM : InvM st_pu cs_u.
Proof.
  refine (invM_noncsr st_x st_pu cs_u _ st_x_InvM).
  intros r Hr. unfold st_pu. apply supd_other. intros E. subst r. unfold prot in Hr. repeat (destruct Hr as [Hr|Hr]); discriminate.
Qed.

Definition memU : pmem := fun a => if Z.eqb a 8192 then 147 else if Z.eqb a 8194 then 16 else 0.
Definition bytesU : list Init.Byte.byte := Byte.x93 :: Byte.x00 :: Byte.x10 :: Byte.x00 :: nil.

Section WitU.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Definition m_U : Mem := map.of_list_word_at (ZToReg 8192 : W) bytesU.
  Definition s_U : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 8192) (ZToReg 8196) m_U (ZToReg 8192 :: ZToReg 8193 :: ZToReg 8194 :: ZToReg 8195 :: nil) nil None) EmptyMetricLog)
      cs_u Spec.Machine.User.

  Lemma mrel_U : @mrel Mem memU m_U.
  Proof.
    intros a b Ha H. unfold m_U in H.
    rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)) in H.
    assert (Z0: Zmod.unsigned (ZToReg 8192 : W) = 8192) by reflexivity.
    assert (Hu: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 8192 : W)) = (a - 8192) mod 2 ^ 32).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z, Z0. destruct Ha as [Ha0 Ha1]. rewrite (Z.mod_small a (2 ^ 32)) by lia. reflexivity. }
    rewrite Hu in H. destruct Ha as [Ha0 Ha1].
    destruct (Z_lt_ge_dec a 8192) as [Hlt|Hge].
    - exfalso. assert (Hn: nth_error bytesU (Z.to_nat ((a - 8192) mod 2 ^ 32)) = None).
      { apply nth_error_None. cbn [bytesU length]. assert (Hm: (a - 8192) mod 2 ^ 32 = a - 8192 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia). rewrite Hm. lia. }
      rewrite Hn in H. discriminate H.
    - rewrite (Z.mod_small (a - 8192) (2 ^ 32)) in H by lia.
      assert (Hc: a = 8192 \/ a = 8193 \/ a = 8194 \/ a = 8195 \/ 8196 <= a) by lia.
      destruct Hc as [->|[->|[->|[->|Hc]]]]; cbn in H; unfold memU; cbn; try (injection H as <-; reflexivity).
      exfalso. assert (Hn: nth_error bytesU (Z.to_nat (a - 8192)) = None) by (apply nth_error_None; cbn; lia). rewrite Hn in H. discriminate H.
  Qed.

  Lemma load_U : @coqutil.Map.Memory.load_Z 32 _ m_U (ZToReg 8192 : W) 4 = Some 1048723.
  Proof.
    unfold coqutil.Map.Memory.load_Z, m_U.
    rewrite (Memory.load_bytes_bytes_at (ltac:(lia) : 0 < 32) bytesU (ZToReg 8192 : W) 4 eq_refl) by lia.
    reflexivity.
  Qed.

  Lemma rel_U : rel st_pu s_U.
  Proof.
    pose proof (rel_wit 4) as (H1 & _). split.
    - intros i Hi. unfold st_pu. rewrite (supd_other st_x PC _ (R_bitvector_32 (xreg i)) (not_eq_sym (xreg_ne_PC i Hi))). exact (H1 i Hi).
    - rewrite st_pu_PC. reflexivity.
  Qed.

  Lemma st_pu_priv : st_pu cur_privilege = User.
  Proof. rewrite (st_pu_other cur_privilege ltac:(discriminate) ltac:(discriminate)). exact u_priv. Qed.

  Lemma st_pu_htif : st_pu htif_tohost_base = None.
  Proof. rewrite (st_pu_other htif_tohost_base ltac:(discriminate) ltac:(discriminate)), (st_u_other htif_tohost_base ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)). exact (proj1 (proj2 (proj2 st_reset_hyps))). Qed.

  Lemma st_pu_regions : st_pu pma_regions = ram_region :: nil.
  Proof. rewrite (st_pu_other pma_regions ltac:(discriminate) ltac:(discriminate)). exact u_regions. Qed.

  Theorem step_wit_compute_U :
    exists st'' s'', runm sail_step (st_pu, memU) = Some (tt, (st'', memU))
      /\ exec_free (run1 RV32IM) s_U = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ getMem s''.(mpbase).(MetricRiscvMachine.getMachine) = getMem s_U.(mpbase).(MetricRiscvMachine.getMachine)
      /\ exists b, run sail_pro st_pu = Some (tt, supd st_pu minstret_increment b)
           /\ st'' minstret = (if b then add_vec_int (st_pu minstret) 1 else st_pu minstret).
  Proof.
    refine (sail_step_compute_U st_pu memU s_U ram_region ram_region 1048723 st_pu_InvM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - exact rel_U.
    - exact mrel_U.
    - exact st_pu_priv.
    - reflexivity.
    - rewrite st_pu_PC. vm_compute. reflexivity.
    - exact st_pu_htif.
    - rewrite st_pu_regions, st_pu_PC. vm_compute. reflexivity.
    - reflexivity.
    - rewrite st_pu_PC. vm_compute. reflexivity.
    - rewrite st_pu_regions, st_pu_PC. vm_compute. reflexivity.
    - reflexivity.
    - rewrite st_pu_PC. vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - exact load_U.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - intros w Hw. assert (Hw': w = (Ox"00100093" : mword 32)) by (apply mw_ext_gen; rewrite Hw; vm_compute; reflexivity). subst w.
      unfold fam_compute. repeat first [ (left; vm_compute; reflexivity) | right ].
    - rewrite (st_pu_other elp ltac:(discriminate) ltac:(discriminate)), (st_u_other elp ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)). to_st0. vm_compute. reflexivity.
  Qed.
End WitU.
