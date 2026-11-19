(** * Témoin du théorème du pas de SW : [sw x0, 0(x0)] au pc de reset

    [step_wit_sw_M] instancie [SailStepSW.sail_step_sw_M] à l'état du reset ([st_m] de [SailDecExecWitM] : mode Machine, PMP éteinte, région PMA [ram_region], [pc] = 0) avec une mémoire de
    Sail [memS] et une machine de la spécification [s_S] dont les quatre octets à l'adresse 0 sont ceux du mot 0x00002023 ([sw x0, 0(x0)]), adresses 0 à 3 exécutables.
    Les registres sont ceux de [s_memM] (x1 = 0x4000, les autres nuls), [mpcsrs] = [cs_reset], mode Machine, [nextPc] = 4.  Toutes les hypothèses du théorème sont vraies ensemble :
    [InvM], [rel], [mrel], privilège Machine, [pmp_hi_off], PMA, [pmp_gate], [isXAddr4B], [load_Z] = 0x00002023, [snpc = spc + 4], [z mod 4 = 3], le mot est dans [fam_compute], et
    le registre [elp] n'attend pas de landing pad à l'état du reset (condition de l'hypothèse Zicfilp du théorème : elle est satisfaite).

    Axiomes : ceux de [SailStepA] et [SailDecExecWitM]. *)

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
  Aizelin.Sail.SailDecExecA Aizelin.Sail.SailDecExecWit2 Aizelin.Sail.SailDecExecWitM Aizelin.Sail.SailExec Aizelin.Sail.SailDecExecA Aizelin.Sail.SailStepA Aizelin.Sail.SailDecExecD Aizelin.Sail.SailStepLW Aizelin.Sail.SailStepSW.
Import Defs.
Local Open Scope Z_scope.

(** Mémoire de Sail : les octets de 0x00002023 (petit-boutiste : 0x23, 0x20, 0x00, 0x00) à l'adresse 0, le reste nul. *)
Definition memS : pmem := fun a => if Z.eqb a 0 then 35 else if Z.eqb a 1 then 32 else 0.

Definition bytesS : list Init.Byte.byte := Byte.x23 :: Byte.x20 :: Byte.x00 :: Byte.x00 :: nil.

Section WitS.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Definition m_S : Mem := map.of_list_word_at (ZToReg 0 : W) bytesS.
  Definition s_S : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 0) (ZToReg 4) m_S (ZToReg 0 :: ZToReg 1 :: ZToReg 2 :: ZToReg 3 :: nil) nil None) EmptyMetricLog)
      cs_reset Spec.Machine.Machine.

  Lemma mrel_S : @mrel Mem memS m_S.
  Proof.
    intros a b Ha H. unfold m_S in H.
    rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)) in H.
    assert (Z0: Zmod.unsigned (ZToReg 0 : W) = 0) by reflexivity.
    assert (Hu: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 0 : W)) = a).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z, Z0, Z.sub_0_r, Z.mod_mod by lia. apply Z.mod_small. lia. }
    rewrite Hu in H.
    destruct Ha as [Ha0 Ha1].
    assert (Hc: a = 0 \/ a = 1 \/ a = 2 \/ a = 3 \/ 4 <= a) by lia.
    destruct Hc as [->|[->|[->|[->|Hc]]]]; cbn in H; unfold memS; cbn; try (injection H as <-; reflexivity).
    exfalso. assert (Hn: nth_error bytesS (Z.to_nat a) = None) by (apply nth_error_None; cbn; lia). rewrite Hn in H. discriminate H.
  Qed.

  Lemma load_S : @coqutil.Map.Memory.load_Z 32 _ m_S (ZToReg 0 : W) 4 = Some 8227.
  Proof.
    unfold coqutil.Map.Memory.load_Z, m_S.
    rewrite (Memory.load_bytes_bytes_at (ltac:(lia) : 0 < 32) bytesS (ZToReg 0 : W) 4 eq_refl) by lia.
    reflexivity.
  Qed.

  Lemma store_ex_S (v: ZmodDef.bits (8 * Z.of_nat 4)) : exists m2, Memory.store_bytes 4 m_S (ZToReg 0 : W) v = Some m2.
  Proof.
    unfold Memory.store_bytes. unfold coqutil.Map.Memory.store_Z, coqutil.Map.Memory.store_bytes.
    rewrite LittleEndianList.length_le_split.
    unfold m_S. rewrite (Memory.load_bytes_bytes_at (ltac:(lia) : 0 < 32) bytesS (ZToReg 0 : W) 4 eq_refl) by lia.
    eexists. reflexivity.
  Qed.

  Lemma m_pcS : st_m PC = st_reset PC.
  Proof. rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. reflexivity. Qed.

  Theorem step_wit_sw_M :
    exists st'' s'' mem'', runm sail_step (st_m, memS) = Some (tt, (st'', mem''))
      /\ exec_free (run1 RV32IM) s_S = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ @mrel Mem mem'' (getMem s''.(mpbase).(MetricRiscvMachine.getMachine)).
  Proof.
    destruct (store_ex_S (regToInt32 (sgetr s_S (ridx (Regidx (subrange_vec_dec (Ox"00002023" : mword 32) 24 20)))))) as [m2 Hm2].
    refine (sail_step_sw_M st_m memS s_S ram_region ram_region ram_region 8227 m2 st_m_InvM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - exact (rel_witM 4).
    - exact mrel_S.
    - exact m_priv.
    - rewrite m_pcS. to_st0. vm_compute. reflexivity.
    - exact m_htif.
    - exact m_hi_off.
    - rewrite m_regions, m_pcS. to_st0. vm_compute. reflexivity.
    - reflexivity.
    - rewrite m_pcS. to_st0. vm_compute. reflexivity.
    - rewrite m_regions, m_pcS. to_st0. vm_compute. reflexivity.
    - reflexivity.
    - rewrite m_pcS. to_st0. vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - exact load_S.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - intros w Hw. assert (Hw': w = (Ox"00002023" : mword 32)) by (apply mw_ext_gen; rewrite Hw; vm_compute; reflexivity). subst w.
      unfold sw_hyp. cbv zeta.
      refine (conj _ (conj m_mprv (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
      + rewrite m_regions. vm_compute. reflexivity.
      + reflexivity.
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
      + assert (Ea: Zmod.add (sgetr s_S (ridx (Regidx (subrange_vec_dec (Ox"00002023" : mword 32) 19 15)))) (Zmod.of_Z (2 ^ 32) (sint (concat_vec (subrange_vec_dec (Ox"00002023" : mword 32) 31 25) (subrange_vec_dec (Ox"00002023" : mword 32) 11 7)))) = (ZToReg 0 : W)) by (vm_compute; reflexivity).
        rewrite Ea. exact Hm2.
    - rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. to_st0. vm_compute. reflexivity.
  Qed.
End WitS.
