(** * Écart ouvert : la lecture de [minstret] côté Sail après un pas vaut 1, côté spécification 0

    Fait établi dans le modèle Rocq (pas d'hypothèse : [step_wit_M] est le témoin de [SailStepA.sail_step_compute_M]).  À l'état du reset ([st_m] : mode Machine, [mcountinhibit] et
    [minstretcfg] nuls), [should_inc_minstret] est vrai : après le pas de [addi x1, x0, 1] ([sail_step]), le registre [minstret] de Sail vaut 1.  Le CSR 0xB02 que lit [csrr] est ce registre
    ([read_CSR] : [mB02_hRead] de [SailInvCnt]) : il rend 1.  La spécification lit 0 ([mB02_hGet] : [getCSR MInstRet] rend 0 et [lookupCSR 2818 = MInstRet]).  Deux pas (un [addi] puis un
    [csrrs rd, minstret, x0]) donnent donc [rd] = 1 côté Sail et [rd] = 0 côté spécification : les états finaux ne sont pas en relation ([rel]).  C'est l'écart « valeur lue non comparée » de
    [SailInvCnt] (qui ne démontre que la conservation de [InvM]), ici rendu concret.  Rien dans la configuration du cœur ne l'exclut : [mcountinhibit] est « non supporté » dans
    [config-coeur.json], mais le registre de Sail vaut 0 au reset et [should_inc_minstret] le lit.

    Axiomes : ceux de [SailStepWit] et [SailInvCnt]. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Spec.Decode riscv.Spec.Execute riscv.Spec.Machine riscv.Spec.CSR riscv.Spec.CSRGetSet riscv.Spec.ExecuteCSR.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine riscv.Platform.Run.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRunMem Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailReset Aizelin.Sail.SailResetWit
  Aizelin.Sail.SailDecExecWit2 Aizelin.Sail.SailDecExecWitM Aizelin.Sail.SailStepA Aizelin.Sail.SailStepWit Aizelin.Sail.SailInvCnt.
Import Defs.
Local Open Scope Z_scope.

Lemma run_pro_val (st: sstate) : run sail_pro st = Some (tt, supd st minstret_increment
  (if eq_vec (_get_Counterin_IR (st mcountinhibit)) (('b"0") : mword 1)
   then eq_vec (counter_priv_filter_bit (st minstretcfg) (st cur_privilege)) (('b"0") : mword 1) else false)).
Proof.
  unfold sail_pro. cbn. destruct (eq_vec (_get_Counterin_IR (st mcountinhibit)) _); reflexivity.
Qed.

Lemma pro_true : run sail_pro st_m = Some (tt, supd st_m minstret_increment true).
Proof.
  rewrite run_pro_val. f_equal. f_equal.
  rewrite m_priv. rewrite (st_m_other mcountinhibit ltac:(discriminate)), (st_m_other minstretcfg ltac:(discriminate)).
  rewrite (st_m0_other mcountinhibit ltac:(discriminate)), (st_m0_other minstretcfg ltac:(discriminate)).
  to_st0. vm_compute. reflexivity.
Qed.

Section Gap.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

  Theorem minstret_gap :
    exists st'' s'', runm sail_step (st_m, memI) = Some (tt, (st'', memI))
      /\ exec_free (run1 RV32IM) s_I = ONormal tt s''
      /\ uint (subrange_vec_dec (st'' minstret) 31 0 : mword 32) = 1
      /\ run (read_CSR (Ox"B02")) st'' = Some (subrange_vec_dec (st'' minstret) 31 0, st'')
      /\ exec_free (CSRGetSet.getCSR Spec.CSR.MInstRet) s'' = ONormal 0 s''
      /\ Spec.CSR.lookupCSR 2818 = Spec.CSR.MInstRet.
  Proof.
    destruct step_wit_M as (st'' & s'' & R & E & _ & _ & _ & _ & b & Hb & Hm).
    rewrite pro_true in Hb. injection Hb as Hb. 
    assert (Hbb: b = true).
    { pose proof (f_equal (fun f => f (R_bool minstret_increment)) Hb) as H. cbn beta in H. rewrite !supd_same in H. symmetry. exact H. }
    subst b. cbv iota in Hm.
    exists st'', s''. refine (conj R (conj E (conj _ (conj _ (conj _ _))))).
    - rewrite Hm. rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. to_st0. vm_compute. reflexivity.
    - exact (mB02_hRead st'').
    - exact (mB02_hGet s'').
    - exact mB02_lookup.
  Qed.
End Gap.
