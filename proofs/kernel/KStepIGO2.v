(** * Interruptions, phase 2, (c2) point (2b) : [QQL] -> [QQO] sous l'invariant [h_pmpcfg0 hu = cfgP0].

    Le pc du noeud interrompu est le pc sauve du processus [p0] ([PendingB]) ; [CtxAllI] (deuxieme conjoint, [PcCfg])
    lie ce pc a son mot de configuration PMP, et [PmpC (cfg_of_snip ..) hu] a [h_pmpcfg0 hu].  Donc
    [h_pmpcfg0 hu = cfgP0] (le noeud a ete pris dans la phase du producteur) entraine [pc u < 0x3000], donc [~ MidPc].
      [nomid_of_P0cfg]  : [IBBody P s p0 .. u cs0 hu] et [h_pmpcfg0 hu = cfgP0] => [~ MidPc (pc u)] ;
      [qqo_of_qql_P0]   : un etat [QQL] dont tout noeud verifie [h_pmpcfg0 hu = cfgP0] est [QQO]. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import Kernel KCompile KChain8 KChain9 KUCon KUConPc KSiteExt KGoodIB KIrqPend KNodeInvL KStepIGO KStepIF KGood2I KUserAl KStepICO.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelPhase processor.KernelRT processor.KernelUProd processor.KernelUSys processor.KernelPmpProc processor.KernelPmpSnip.
Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Section IGO2.
  Context {UC : UCon}.
  Local Notation Pc u := (RiscvMachine.getPc (getMachine (mpbase u))).
  Local Notation slot ctxs q k := (nth (36 * q + k) ctxs (bits.of_Z 32 0)).

  Lemma land4_le x : 0 <= x -> 0 <= Z.land x (-4) <= x.
  Proof.
    intros H.
    assert (E : Z.land x (-4) = Z.shiftl (Z.shiftr x 2) 2).
    { rewrite <- (Z.ldiff_ones_r x 2) by lia. rewrite Z.ldiff_land. reflexivity. }
    rewrite E. rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia.
    change (2 ^ 2) with 4. lia.
  Qed.

  Lemma nomid_of_P0cfg P s p0 curp ctxs qs R m0 mc0 h0 (u : MPrivMachine) cs0 hu :
    IBBody P s p0 curp ctxs qs R m0 mc0 h0 u cs0 hu -> h_pmpcfg0 hu = cfgP0 -> ~ MidPc (Zmod.unsigned (Pc u)).
  Proof.
    intros (_ & _ & _ & _ & _ & Hp0 & (_ & Hpc) & _ & Hpend & _) Hc.
    destruct Hpend as (_ & _ & _ & _ & Hpcu & _ & _ & _ & _ & (Hcfg & _) & _).
    rewrite Hc in Hcfg. 
    set (w := nth (36 * p0) ctxs (bits.of_Z 32 0)) in *.
    pose proof (Hpc p0 Hp0) as Hsn. unfold PcCfg in Hsn. fold w in Hsn.
    set (x := Zmod.unsigned (slot ctxs p0 32)) in *.
    assert (Hx : 0 <= x < 2 ^ 32).
    { subst x. pose proof (Zmod.unsigned_range (slot ctxs p0 32)) as HR.
      revert HR. generalize (Zmod.unsigned (slot ctxs p0 32)). intros z HR.
      change (2 ^ 32) with 4294967296 in *. lia. }
    assert (Hlt : x < 0x3000).
    { destruct Hsn as (H1 & H2 & H3).
      destruct (Z_lt_ge_dec x 0x3000) as [H | H]; [exact H|].
      pose proof (H3 (Z.ge_le _ _ H)) as E. exfalso. rewrite E in Hcfg. vm_compute in Hcfg. discriminate. }
    assert (Hlt2 : x < 0x2000 -> False).
    { intros H. pose proof ((proj1 Hsn) H) as E. rewrite E in Hcfg. vm_compute in Hcfg. discriminate. }
    pose proof (land4_le x ltac:(lia)) as Hl.
    rewrite Hpcu. rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia).
    unfold MidPc. lia.
  Qed.

  Lemma qqo_of_qql_P0 cs s : QQL cs s ->
    (forall P p0 curp ctxs qs R m0 mc0 h0 u cs0 hu, IBBody P s p0 curp ctxs qs R m0 mc0 h0 u cs0 hu -> h_pmpcfg0 hu = cfgP0) ->
    QQO cs s.
  Proof.
    intros Hq Hf. apply (qqo_of_qql_nomid cs s Hq).
    intros P p0 curp ctxs qs R m0 mc0 h0 u cs0 hu HB. exact (nomid_of_P0cfg _ _ _ _ _ _ _ _ _ _ _ _ _ HB (Hf _ _ _ _ _ _ _ _ _ _ _ _ HB)).
  Qed.
End IGO2.

Print Assumptions nomid_of_P0cfg.
Print Assumptions qqo_of_qql_P0.
