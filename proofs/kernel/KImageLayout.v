(** * J8 : l'empreinte du noyau est sous [lo] — borne de [Fk] par calcul sur les plages d'adresses.

    [Fk_below] : si chaque brique de [Fk] (noyau, pile, arguments, données [R00], code d'entrée, de sortie et tremplin,
    code des deux programmes, compteurs, tableaux des contextes, des files et des tables) tient entre son adresse de base et
    [lo], alors toute case de toute mémoire qui satisfait [Fk] est sous [lo]. *)

Require Import Coq.Lists.List.
Import ListNotations.
From Coq Require Import ZArith Lia.
Require Import coqutil.Map.Interface coqutil.Map.Properties.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
Require Import riscv.Utility.Utility riscv.Spec.Decode riscv.Utility.Encode.
Require Import bedrock2.Lift1Prop bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars.
Require compiler.SeparationLogic compiler.LowerPipeline.
Require Import KSend KArr Kernel KTrapIrq KCompile KLayout KEnd KChain KChain2 KChain4.
Require Import processor.KernelProgs processor.KernelEntry processor.KernelExit processor.KernelTramp processor.KernelPmpProc processor.KernelPmpSnip.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Lemma Below_of_Rg' a n lo P : Dom (Rg a n) P -> 0 <= n -> Zmod.unsigned a + n <= lo -> lo <= 2 ^ 32 -> Below lo P.
Proof. intros D H1 H2 H3. exact (Below_of_Rg a n lo P H1 H2 H3 D). Qed.

Section Avoid.
  Local Notation word := (bits 32).
  Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

  Definition Avoid (lo hi : Z) (P : mem32 -> Prop) : Prop := Dom (fun x => Zmod.unsigned x < lo \/ hi <= Zmod.unsigned x) P.

  Lemma Avoid_sep lo hi P Q : Avoid lo hi P -> Avoid lo hi Q -> Avoid lo hi (sep P Q).
  Proof.
    intros H1 H2. unfold Avoid in *.
    eapply Dom_mono; [|exact (Dom_sep _ _ _ _ H1 H2)]. intros x [H|H]; exact H.
  Qed.

  Lemma Avoid_of_Rg a n lo hi P :
    Dom (Rg a n) P -> 0 <= n -> Zmod.unsigned a + n <= 2 ^ 32 ->
    (Zmod.unsigned a + n <= lo \/ hi <= Zmod.unsigned a) -> Avoid lo hi P.
  Proof.
    intros D Hn Hw Hd. eapply Dom_mono; [|exact D].
    intros x (i & Hi & ->).
    assert (Ra: 0 <= Zmod.unsigned a < 2 ^ 32) by (apply bits.unsigned_range; lia).
    rewrite Zmod.unsigned_add, Zmod.unsigned_of_Z.
    rewrite (Z.mod_small i) by lia.
    rewrite Z.mod_small by lia. lia.
  Qed.
End Avoid.

Section Snip.
  Local Notation word := (bits 32).

  (** C4c : les routines de réglage PMP des processus 0 et 1 occupent [0x60, 0xD8), celle du processus 2 [0x7C0, 0x800). *)
  Lemma snip_end0 : Zmod.unsigned (ZToReg 0x60 : word) + 4 * Z.of_nat (length (snip_prog cfgP0)) = 0x9C.
  Proof. vm_compute. reflexivity. Qed.
  Lemma snip_end1 : Zmod.unsigned (ZToReg 0x9C : word) + 4 * Z.of_nat (length (snip_prog cfgP1)) = 0xD8.
  Proof. vm_compute. reflexivity. Qed.

  Lemma snip_end2 : Zmod.unsigned (ZToReg 0x7C0 : word) + 4 * Z.of_nat (length (snip_prog cfgP2)) = 0x7FC.
  Proof. vm_compute. reflexivity. Qed.

  Lemma Below_snip lo : 0x800 <= lo -> lo <= 2 ^ 32 -> Below lo RsnipK.
  Proof.
    intros H1 H2. unfold RsnipK. apply Below_sep.
    - eapply Below_of_Rg'; [apply Dom_program|lia| |exact H2]. match goal with |- ?a <= _ => replace a with 0x9C by (vm_compute; reflexivity) end. lia.
    - apply Below_sep.
      + eapply Below_of_Rg'; [apply Dom_program|lia| |exact H2]. match goal with |- ?a <= _ => replace a with 0xD8 by (vm_compute; reflexivity) end. lia.
      + eapply Below_of_Rg'; [apply Dom_program|lia| |exact H2]. match goal with |- ?a <= _ => replace a with 0x7FC by (vm_compute; reflexivity) end. lia.
  Qed.

  Lemma Avoid_snip lo hi : 0x800 <= lo \/ hi <= 0x60 -> Avoid lo hi RsnipK.
  Proof.
    intros H. unfold RsnipK. apply Avoid_sep.
    - eapply Avoid_of_Rg; [apply Dom_program|lia| |].
      + match goal with |- ?a <= _ => replace a with 0x9C by (vm_compute; reflexivity) end. lia.
      + lazymatch goal with |- ?x <= _ \/ _ <= ?y =>
          replace x with 0x9C by (vm_compute; reflexivity); replace y with 0x60 by (vm_compute; reflexivity) end.
        lia.
    - apply Avoid_sep.
      + eapply Avoid_of_Rg; [apply Dom_program|lia| |].
        * match goal with |- ?a <= _ => replace a with 0xD8 by (vm_compute; reflexivity) end. lia.
        * lazymatch goal with |- ?x <= _ \/ _ <= ?y =>
            replace x with 0xD8 by (vm_compute; reflexivity); replace y with 0x9C by (vm_compute; reflexivity) end.
          lia.
      + eapply Avoid_of_Rg; [apply Dom_program|lia| |].
        * match goal with |- ?a <= _ => replace a with 0x7FC by (vm_compute; reflexivity) end. lia.
        * lazymatch goal with |- ?x <= _ \/ _ <= ?y =>
            replace x with 0x7FC by (vm_compute; reflexivity); replace y with 0x7C0 by (vm_compute; reflexivity) end.
          lia.
  Qed.
End Snip.

Section FkBelow.
  Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.
  Local Notation word := (bits 32).
  Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

  Lemma Fk_below pf slo shi (args : list word) entry ie it (R00 : mem32 -> Prop)
    cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts (npn capn : nat) lo :
    lo <= 2 ^ 32 -> length args = 8%nat -> Below lo R00 ->
    (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = capn)%nat) -> 4 * (Z.of_nat capn + 1) < 2 ^ 32 ->
    Zmod.unsigned pf + 4 * Z.of_nat (length instrs_kernel) <= lo ->
    Zmod.unsigned slo + Zmod.unsigned (Zmod.sub shi slo) <= lo ->
    Zmod.unsigned shi + 4 * 8 <= lo ->
    Zmod.unsigned (tramp_of entry ie) + 4 * Z.of_nat (length (tramp_prog it)) <= lo ->
    Zmod.unsigned (ret_of entry) + 4 * Z.of_nat (length exit_prog_a0) <= lo -> 0x800 <= lo ->
    Zmod.unsigned entry + 4 * Z.of_nat (length (entry_prog ie)) <= lo ->
    Zmod.unsigned (ZToReg 0x2000 : word) + 4 * Z.of_nat (length prod_prog) <= lo ->
    Zmod.unsigned (ZToReg 0x3000 : word) + 4 * Z.of_nat (length cons_prog) <= lo ->
    Zmod.unsigned (ZToReg 0x1C00 : word) + 4 * Z.of_nat (length idle_prog) <= lo ->
    Zmod.unsigned cur + 4 <= lo -> Zmod.unsigned (Zmod.add cur (bits.of_Z 32 4)) + 4 <= lo ->
    Zmod.unsigned cbase + 4 * Z.of_nat (length ctxs) <= lo ->
    Zmod.unsigned qbase + 4 * (Z.of_nat capn + 1) * Z.of_nat (length qs) <= lo ->
    Zmod.unsigned tdom + 4 * Z.of_nat (length doms) <= lo ->
    Zmod.unsigned tsrc + 4 * Z.of_nat (length srcs) <= lo ->
    Zmod.unsigned tdst + 4 * Z.of_nat (length dsts) <= lo ->
    Below lo (Fk pf slo shi args entry ie it R00 cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn).
  Proof.
    intros Hlo Hargs HR00 Hq Hcap Hk Hst Hargsb Htr Hex Hsn Hen Hpr Hco Hid Hc1 Hc2 Hcb Hqb Hdb Hsb Htb.
    assert (Hpos : forall n, 0 <= 4 * Z.of_nat n) by (intros; lia).
    unfold Fk, Aker, Bker, RdataK, RexE, RexecKx, RexecK, RuserCode.
    apply Below_sep.
    - apply Below_sep.
      + apply Below_sep.
        * apply Below_sep.
          -- eapply Below_of_Rg'; [apply Dom_program|lia|exact Hk|exact Hlo].
          -- eapply Below_of_Rg'; [apply Dom_mem_available|pose proof (Zmod.unsigned_range (Zmod.sub shi slo)); lia|exact Hst|exact Hlo].
        * apply Below_sep.
          -- eapply Below_of_Rg'; [apply Dom_scalars|lia|rewrite Hargs; lia|exact Hlo].
          -- exact HR00.
      + apply Below_sep.
        * apply Below_sep.
          -- eapply Below_of_Rg'; [apply Dom_program|lia|exact Htr|exact Hlo].
          -- apply Below_sep; [eapply Below_of_Rg'; [apply Dom_program|lia|exact Hex|exact Hlo] | exact (Below_snip lo Hsn Hlo)].
        * apply Below_sep.
          -- eapply Below_of_Rg'; [apply Dom_program|lia|exact Hen|exact Hlo].
          -- apply Below_sep.
             ++ eapply Below_of_Rg'; [apply Dom_program|lia|exact Hpr|exact Hlo].
             ++ apply Below_sep.
                ** eapply Below_of_Rg'; [apply Dom_program|lia|exact Hco|exact Hlo].
                ** eapply Below_of_Rg'; [apply Dom_program|lia|exact Hid|exact Hlo].
    - apply Below_sep.
      + apply Below_sep.
        * eapply Below_of_Rg'; [apply Dom_scalar32|lia|exact Hc1|exact Hlo].
        * eapply Below_of_Rg'; [apply Dom_scalar32|lia|exact Hc2|exact Hlo].
      + eapply Dom_mono; [|exact (Dom_KArrs cbase qbase tdom tsrc tdst capn ctxs qs doms srcs dsts Hq Hcap)].
        intros x [H|[H|[H|[H|H]]]]; eapply Rg_below; try exact H; try exact Hlo; lia.
  Qed.
  Lemma Pcode_below pf entry ie it lo :
    lo <= 2 ^ 32 ->
    Zmod.unsigned pf + 4 * Z.of_nat (length instrs_kernel) <= lo ->
    Zmod.unsigned (tramp_of entry ie) + 4 * Z.of_nat (length (tramp_prog it)) <= lo ->
    Zmod.unsigned (ret_of entry) + 4 * Z.of_nat (length exit_prog_a0) <= lo -> 0x800 <= lo ->
    Zmod.unsigned entry + 4 * Z.of_nat (length (entry_prog ie)) <= lo ->
    Zmod.unsigned (ZToReg 0x2000 : word) + 4 * Z.of_nat (length prod_prog) <= lo ->
    Zmod.unsigned (ZToReg 0x3000 : word) + 4 * Z.of_nat (length cons_prog) <= lo ->
    Zmod.unsigned (ZToReg 0x1C00 : word) + 4 * Z.of_nat (length idle_prog) <= lo ->
    Below lo (Pcode pf entry ie it).
  Proof.
    intros Hlo Hk Htr Hex Hsn Hen Hpr Hco Hid.
    unfold Pcode, RexE, RexecKx, RexecK, RuserCode.
    apply Below_sep.
    - eapply Below_of_Rg'; [apply Dom_program|lia|exact Hk|exact Hlo].
    - apply Below_sep.
      + apply Below_sep.
        * eapply Below_of_Rg'; [apply Dom_program|lia|exact Htr|exact Hlo].
        * apply Below_sep; [eapply Below_of_Rg'; [apply Dom_program|lia|exact Hex|exact Hlo] | exact (Below_snip lo Hsn Hlo)].
      + apply Below_sep.
        * eapply Below_of_Rg'; [apply Dom_program|lia|exact Hen|exact Hlo].
        * apply Below_sep.
          -- eapply Below_of_Rg'; [apply Dom_program|lia|exact Hpr|exact Hlo].
          -- apply Below_sep.
             ++ eapply Below_of_Rg'; [apply Dom_program|lia|exact Hco|exact Hlo].
             ++ eapply Below_of_Rg'; [apply Dom_program|lia|exact Hid|exact Hlo].
  Qed.

  (** La borne [Hklt] de [Stat] pour des données quelconques de bonne forme. *)
  Lemma Kset_below pf slo shi args entry ie it R00 cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn lo x :
    Below lo (Fk pf slo shi args entry ie it R00 cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn) ->
    Below lo (Pcode pf entry ie it) -> (exists m, Pcode pf entry ie it m) ->
    Kset pf slo shi args entry ie it R00 cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn x ->
    Zmod.unsigned x < lo.
  Proof.
    intros HF HP (m0 & Hm0) [(m & v & Hm & Hx)|Hx].
    - exact (HF m Hm x ltac:(rewrite Hx; discriminate)).
    - destruct (Hx m0 Hm0) as [v Hv]. exact (HP m0 Hm0 x ltac:(rewrite Hv; discriminate)).
  Qed.
  Lemma Pcode_avoid pf entry ie it lo hi :
    Zmod.unsigned pf + 4 * Z.of_nat (length instrs_kernel) <= 2 ^ 32 ->
    (Zmod.unsigned pf + 4 * Z.of_nat (length instrs_kernel) <= lo \/ hi <= Zmod.unsigned pf) ->
    Zmod.unsigned (tramp_of entry ie) + 4 * Z.of_nat (length (tramp_prog it)) <= 2 ^ 32 ->
    (Zmod.unsigned (tramp_of entry ie) + 4 * Z.of_nat (length (tramp_prog it)) <= lo \/ hi <= Zmod.unsigned (tramp_of entry ie)) ->
    Zmod.unsigned (ret_of entry) + 4 * Z.of_nat (length exit_prog_a0) <= 2 ^ 32 ->
    (Zmod.unsigned (ret_of entry) + 4 * Z.of_nat (length exit_prog_a0) <= lo \/ hi <= Zmod.unsigned (ret_of entry)) ->
    (0x800 <= lo \/ hi <= 0x60) ->
    Zmod.unsigned entry + 4 * Z.of_nat (length (entry_prog ie)) <= 2 ^ 32 ->
    (Zmod.unsigned entry + 4 * Z.of_nat (length (entry_prog ie)) <= lo \/ hi <= Zmod.unsigned entry) ->
    Zmod.unsigned (ZToReg 0x2000 : word) + 4 * Z.of_nat (length prod_prog) <= 2 ^ 32 ->
    (Zmod.unsigned (ZToReg 0x2000 : word) + 4 * Z.of_nat (length prod_prog) <= lo \/ hi <= Zmod.unsigned (ZToReg 0x2000 : word)) ->
    Zmod.unsigned (ZToReg 0x3000 : word) + 4 * Z.of_nat (length cons_prog) <= 2 ^ 32 ->
    (Zmod.unsigned (ZToReg 0x3000 : word) + 4 * Z.of_nat (length cons_prog) <= lo \/ hi <= Zmod.unsigned (ZToReg 0x3000 : word)) ->
    Zmod.unsigned (ZToReg 0x1C00 : word) + 4 * Z.of_nat (length idle_prog) <= 2 ^ 32 ->
    (Zmod.unsigned (ZToReg 0x1C00 : word) + 4 * Z.of_nat (length idle_prog) <= lo \/ hi <= Zmod.unsigned (ZToReg 0x1C00 : word)) ->
    Avoid lo hi (Pcode pf entry ie it).
  Proof.
    intros W1 D1 W2 D2 W3 D3 Dsn W4 D4 W5 D5 W6 D6 W7 D7.
    unfold Pcode, RexE, RexecKx, RexecK, RuserCode.
    apply Avoid_sep.
    - eapply Avoid_of_Rg; [apply Dom_program|lia|exact W1|exact D1].
    - apply Avoid_sep.
      + apply Avoid_sep.
        * eapply Avoid_of_Rg; [apply Dom_program|lia|exact W2|exact D2].
        * apply Avoid_sep; [eapply Avoid_of_Rg; [apply Dom_program|lia|exact W3|exact D3] | exact (Avoid_snip lo hi Dsn)].
      + apply Avoid_sep.
        * eapply Avoid_of_Rg; [apply Dom_program|lia|exact W4|exact D4].
        * apply Avoid_sep.
          -- eapply Avoid_of_Rg; [apply Dom_program|lia|exact W5|exact D5].
          -- apply Avoid_sep.
             ++ eapply Avoid_of_Rg; [apply Dom_program|lia|exact W6|exact D6].
             ++ eapply Avoid_of_Rg; [apply Dom_program|lia|exact W7|exact D7].
  Qed.
End FkBelow.
