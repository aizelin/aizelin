(** * Le pas complet « préfixe de [try_step] puis fetch et exécution » : calcul en mode Machine, et son témoin au reset

    [SailStepIrq.try_pre] est une TRANSCRIPTION À LA MAIN du préfixe de [try_step] / [run_hart_active] qui précède le fetch ([update_mip], [sail_pro], triggers, [dispatchInterrupt], trigger de fetch) ;
    ce n'est PAS la fonction engendrée par Sail (celle-ci n'est pas dans la sortie Rocq).  [try_step_core] = [try_pre] suivi de la suite (fetch, [sail_tail]) : c'est le membre gauche de l'énoncé,
    toujours une transcription du préfixe de [try_step].

    - [runm_try_step_core] : sous [Hmip] et [Hirq] (pont de [SailStepIrq]), [try_step_core] et [sail_step] ont le même résultat dans [runm] ;
    - [try_step_compute_M] : [SailStepA.sail_step_compute_M] pour [try_step_core], sous [st mip = zeros 32] ([SailStepMip.update_mip_zero]) et [mstatus.MIE] = 0 ([SailStepIrq.no_irq_M_MIE0]) ;
    - [try_step_compute_U], [try_step_wit_U] : les mêmes énoncés en mode Utilisateur, avec [mie = 0] ([SailStepIrqU.no_irq_U_mie0]) à la place de [mstatus.MIE] = 0 ;
    - [try_step_wit_M] : le témoin au reset ([st_m], [addi], mémoire [memI]) de [SailStep wit], pour [try_step_core].

    Dans le modèle prouvé, [plat_have_clint] et [plat_have_sig] valent [false] : [mip] ne peut pas monter, les théorèmes ne disent rien d'une interruption du minuteur (voir [docs/tcb.md]).

    Axiomes : ceux de [SailStepA], [SailStepIrq], [SailStepMip] et [SailStepWit]. *)

From Stdlib Require Import ZArith List Lia FunctionalExtensionality.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Memory coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.FreeMonad riscv.Utility.Monads riscv.Spec.Decode riscv.Spec.Execute riscv.Spec.Machine riscv.Spec.Primitives.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging riscv.Platform.Memory riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.Run.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailDecode Aizelin.Sail.SailRegs
  Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailReset Aizelin.Sail.SailResetWit
  Aizelin.Sail.SailDecExecA Aizelin.Sail.SailStepFrame Aizelin.Sail.SailStepFrameA Aizelin.Sail.SailStepSpec Aizelin.Sail.SailStepSpecRun Aizelin.Sail.SailFetchLinkM Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailPmpDeny Aizelin.Sail.SailHiOff
  Aizelin.Sail.SailDecExecWitM Aizelin.Sail.SailStepA Aizelin.Sail.SailStepIrq Aizelin.Sail.SailStepIrqU Aizelin.Sail.SailStepMip Aizelin.Sail.SailStepWit Aizelin.Sail.SailStepUA Aizelin.Sail.SailStepWitU.
Import Defs.
Local Open Scope Z_scope.

Definition sail_fetch_tail : M unit :=
  fetch tt >>= fun fr =>
  match ext_fetch_hook fr with
  | F_Base w => sail_tail w
  | _ => returnM tt
  end.

Definition try_step_core : M unit := try_pre >>= fun go => if go then sail_fetch_tail else returnM tt.

Lemma sail_step_split : sail_step = sail_pro >> sail_fetch_tail.
Proof. reflexivity. Qed.

Lemma runm_try_step_core (st: sstate) (mem: pmem) :
  run (update_mip tt) st = Some (tt, st) ->
  (forall b, run (dispatchInterrupt (st cur_privilege)) (supd st minstret_increment b) = Some (None, supd st minstret_increment b)) ->
  runm try_step_core (st, mem) = runm sail_step (st, mem).
Proof.
  intros Hmip Hirq. destruct (try_pre_reduit st Hmip Hirq) as (b & Hp & Ht).
  unfold try_step_core. rewrite runm_bind. rewrite (run_to_runm try_pre st _ true mem Ht). cbv iota beta.
  rewrite sail_step_split. unfold bind0. rewrite runm_bind. rewrite (run_to_runm sail_pro st _ tt mem Hp). cbv iota beta. reflexivity.
Qed.

Section S.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Theorem try_step_compute_M (st: sstate) (mem: pmem) (s: MPrivMachine) (reg1 reg2: PMA_Region) (z: Z) :
    st mip = zeros 32 -> eq_vec (_get_Mstatus_MIE (st mstatus)) (('b"1") : mword 1) = false ->
    InvM st (mpcsrs s) -> rel st s -> @mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine -> uint (st PC) mod 4 = 0 -> st htif_tohost_base = None -> pmp_hi_off st ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (st PC))) 2 = Some reg1 ->
    (reg1.(PMA_Region_attributes)).(PMA_executable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 (st PC))) 2 = true ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (add_vec_int (st PC) 2))) 2 = Some reg2 ->
    (reg2.(PMA_Region_attributes)).(PMA_executable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 (add_vec_int (st PC) 2))) 2 = true ->
    pmp_gate Fetch s.(mpcsrs) s.(mpmode) (ld_access Fetch) (regToZ_unsigned (spc s)) 4 = true ->
    isXAddr4B (spc s) (getXAddrs s.(mpbase).(MetricRiscvMachine.getMachine)) = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) (spc s) 4 = Some z ->
    snpc s = Zmod.add (spc s) 4 ->
    z mod 4 = 3 ->
    (forall w: mword 32, uint w = z -> fam_compute w) ->
    eq_vec (st elp) (landing_pad_bits_backwards LP_EXPECTED) = false ->
    exists st'' s'', runm try_step_core (st, mem) = Some (tt, (st'', mem))
      /\ exec_free (run1 RV32IM) s = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ getMem s''.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine)
      /\ exists b, run sail_pro st = Some (tt, supd st minstret_increment b)
           /\ st'' minstret = (if b then add_vec_int (st minstret) 1 else st minstret).
  Proof.
    intros Hm0 HM HI Hrel Hmr Hc Ha Hh Hhi Hm1 Hr1 Hal1 Hm2 Hr2 Hal2 Hg Hx Hl Hsn Hz3 Hfam Hlp.
    destruct (sail_step_compute_M st mem s reg1 reg2 z HI Hrel Hmr Hc Ha Hh Hhi Hm1 Hr1 Hal1 Hm2 Hr2 Hal2 Hg Hx Hl Hsn Hz3 Hfam Hlp) as (st'' & s'' & R & rest).
    exists st'', s''. split; [|exact rest].
    rewrite (runm_try_step_core st mem (update_mip_zero st Hm0)); [exact R|].
    intros b. exact (no_irq_M_MIE0 st b Hc HM).
  Qed.

  Theorem try_step_wit_M :
    exists st'' s'', runm try_step_core (st_m, memI) = Some (tt, (st'', memI))
      /\ exec_free (run1 RV32IM) s_I = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ getMem s''.(mpbase).(MetricRiscvMachine.getMachine) = getMem s_I.(mpbase).(MetricRiscvMachine.getMachine)
      /\ exists b, run sail_pro st_m = Some (tt, supd st_m minstret_increment b)
           /\ st'' minstret = (if b then add_vec_int (st_m minstret) 1 else st_m minstret).
  Proof.
    destruct step_wit_M as (st'' & s'' & R & rest). exists st'', s''. split; [|exact rest].
    rewrite (runm_try_step_core st_m memI (update_mip_zero st_m st_m_mip)); [exact R|].
    intros b. apply no_irq_M_MIE0; [exact m_priv|]. vm_compute. reflexivity.
  Qed.

  (** Mode Utilisateur : mêmes énoncés, avec [mie = 0] ([SailStepIrqU.no_irq_U_mie0]) à la place de [mstatus.MIE] = 0. *)
  Theorem try_step_compute_U (st: sstate) (mem: pmem) (s: MPrivMachine) (reg1 reg2: PMA_Region) (z: Z) :
    st mip = zeros 32 -> st mie = zeros' 32 ->
    InvM st (mpcsrs s) -> rel st s -> @mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User -> s.(mpmode) = Spec.Machine.User -> uint (st PC) mod 4 = 0 -> st htif_tohost_base = None ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (st PC))) 2 = Some reg1 ->
    (reg1.(PMA_Region_attributes)).(PMA_executable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 (st PC))) 2 = true ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (add_vec_int (st PC) 2))) 2 = Some reg2 ->
    (reg2.(PMA_Region_attributes)).(PMA_executable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 (add_vec_int (st PC) 2))) 2 = true ->
    pmp_gate Fetch s.(mpcsrs) s.(mpmode) (ld_access Fetch) (regToZ_unsigned (spc s)) 4 = true ->
    isXAddr4B (spc s) (getXAddrs s.(mpbase).(MetricRiscvMachine.getMachine)) = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) (spc s) 4 = Some z ->
    snpc s = Zmod.add (spc s) 4 ->
    z mod 4 = 3 ->
    (forall w: mword 32, uint w = z -> fam_compute w) ->
    eq_vec (st elp) (landing_pad_bits_backwards LP_EXPECTED) = false ->
    exists st'' s'', runm try_step_core (st, mem) = Some (tt, (st'', mem))
      /\ exec_free (run1 RV32IM) s = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ getMem s''.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine)
      /\ exists b, run sail_pro st = Some (tt, supd st minstret_increment b)
           /\ st'' minstret = (if b then add_vec_int (st minstret) 1 else st minstret).
  Proof.
    intros Hm0 Hmie HI Hrel Hmr Hc Hsm Ha Hh Hm1 Hr1 Hal1 Hm2 Hr2 Hal2 Hg Hx Hl Hsn Hz3 Hfam Hlp.
    destruct (sail_step_compute_U st mem s reg1 reg2 z HI Hrel Hmr Hc Hsm Ha Hh Hm1 Hr1 Hal1 Hm2 Hr2 Hal2 Hg Hx Hl Hsn Hz3 Hfam Hlp) as (st'' & s'' & R & rest).
    exists st'', s''. split; [|exact rest].
    rewrite (runm_try_step_core st mem (update_mip_zero st Hm0)); [exact R|].
    intros b. exact (no_irq_U_mie0 st b Hc Hmie).
  Qed.

  Lemma st_pu_mie : st_pu mie = zeros' 32.
  Proof.
    rewrite (st_pu_other mie ltac:(discriminate) ltac:(discriminate)), (st_u_other mie ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)).
    apply mw_ext_gen. vm_compute. reflexivity.
  Qed.

  Theorem try_step_wit_U :
    exists st'' s'', runm try_step_core (st_pu, memU) = Some (tt, (st'', memU))
      /\ exec_free (run1 RV32IM) s_U = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ getMem s''.(mpbase).(MetricRiscvMachine.getMachine) = getMem s_U.(mpbase).(MetricRiscvMachine.getMachine)
      /\ exists b, run sail_pro st_pu = Some (tt, supd st_pu minstret_increment b)
           /\ st'' minstret = (if b then add_vec_int (st_pu minstret) 1 else st_pu minstret).
  Proof.
    destruct step_wit_compute_U as (st'' & s'' & R & rest). exists st'', s''. split; [|exact rest].
    rewrite (runm_try_step_core st_pu memU (update_mip_zero st_pu st_pu_mip)); [exact R|].
    intros b. exact (no_irq_U_mie0 st_pu b st_pu_priv st_pu_mie).
  Qed.
End S.
