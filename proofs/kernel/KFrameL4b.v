(** * Interruptions, phase 2, lot L4 (b1) : partie basse de [Acc cs0] après une phase d'un autre processus et un cycle du noyau.

    - [acc_ge_1C00] : tout octet accessible (PMP de l'une des trois configurations) est à partir de 0x1C00 ;
    - [cyc_nonprog_eq] : pour l'image, le cycle du noyau ne change pas un octet hors de [S_fine] (ni son domaine) :
      hors de l'empreinte, [KFoot_img_fine] ; le cadre et le domaine de [CycPostI] font le reste ;
    - [acc_low_nonprog] : phase puis cycle, un octet de [Acc cs0] hors de [S_fine] est celui de la mémoire de départ ;
    - [option_all_agree], [load4_agree] : deux mémoires qui lisent la même valeur sur 4 octets ont les mêmes octets
      (pour les octets de code, par [CodeAt]).

    Reste (note de reprise) : les octets de programme (code et message de [S_fine]) identiques dans deux états [Dyn]
    (par [UEnv_of_Dyn] et [MsgR00]), puis l'assemblage de [Acc cs0] en entier. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import Kernel KCompile KChain4 KChain6 KChain8 KReset KUCon KAccReg KSafeGI KSafeGOI KCfgInj KFrameL4.
Require KHwMie.
Require Import processor.PrivPlatform processor.CsrSpec processor.PmpSpec processor.KernelConf processor.KernelUserNI
  processor.KernelUProd processor.KernelPmpProc processor.KernelPmpSnip processor.KernelUSysR processor.KernelPhase.
Require Import riscv.Platform.FE310ExtSpec.
Require Import coqutil.Map.Interface.
Require Import KImageStat KFootFine.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

(** Tout octet accessible d'un processus de l'image est à partir de 0x1C00. *)
Lemma acc_ge_1C00 (h : HW) c (x : word) :
  PmpC c h -> (c = cfgP0 \/ c = cfgP1 \/ c = cfgP2) -> Acc (of_hw h) x -> 0x1C00 <= Zmod.unsigned x.
Proof.
  intros (Hc & A0 & A1 & A2 & A3) Hcc Hacc.
  destruct (acc_region _ x Hacc) as (i & l & hh & at_ & Hi & Hreg & Hperm & Hbox).
  cbv [of_hw r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3] in Hreg, Hperm.
  rewrite Hc in A0, A1, A2, A3.
  rewrite A0, A1, A2, A3, Hc in Hreg. rewrite Hc in Hperm.
  assert (Hi4 : i = 0%nat \/ i = 1%nat \/ i = 2%nat \/ i = 3%nat) by lia.
  clear Hc A0 A1 A2 A3 Hacc Hi.
  destruct Hcc as [E | [E | E]]; subst c;
  destruct Hi4 as [-> | [-> | [-> | ->]]]; destruct at_;
  vm_compute in Hreg, Hperm;
  try discriminate Hreg; try discriminate Hperm;
  inversion Hreg; subst;
  specialize (Hbox ltac:(lia));
  lia.
Qed.

Section FrameL4b.
  Context {UC : UCon}.
  Local Notation Mm t := (RiscvMachine.getMem (getMachine (mpbase t))).

  (** Hors de [S_fine], le cycle du noyau de l'image conserve l'octet et son domaine. *)
  Lemma cyc_nonprog_eq p0 curp ctxs qs R m mc h (tm : mem32) sf :
    Dyn imgP curp ctxs qs R m mc h -> CycPostI imgP p0 curp ctxs qs tm sf ->
    forall x : word, ~ S_fine x -> map.get (Mm sf) x = map.get tm x.
  Proof.
    intros HD HC x Hx.
    assert (Hnk : forall curp2 ctxs2 qs2, length ctxs2 = (36 * pr_npn imgP)%nat -> length qs2 = pr_nen imgP ->
        (forall uf, In uf qs2 -> (length (fst uf) + length (snd uf) = pr_capn imgP)%nat) ->
        ~ KFoot imgP curp2 ctxs2 qs2 x).
    { intros c2 x2 q2 Hl1 Hl2 Hq HK. apply Hx.
      refine (KFoot_img_fine c2 x2 q2 x _ _ _ HK); [ rewrite Hl1; reflexivity | rewrite Hl2; reflexivity | ].
      intros uf Huf. exact (Hq uf Huf). }
    destruct HC as (curp' & ctxs' & qs' & R' & m' & mc' & h2 & Hs & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfr & Hdom & _).
    assert (Hm : Mm sf = RiscvMachine.getMem m') by (rewrite Hs; reflexivity).
    rewrite Hm.
    cbv [Dyn] in HD. destruct HD as (Hl1 & Hl2 & _ & Hinv & _).
    assert (Hnf := Hnk curp ctxs qs Hl1 Hl2 Hinv).
    destruct (map.get tm x) as [v|] eqn:E.
    - pose proof (Hfr x Hnf ltac:(rewrite E; discriminate)) as H. rewrite E in H. exact H.
    - destruct (map.get (RiscvMachine.getMem m') x) as [w|] eqn:E2; [ | reflexivity ].
      exfalso. refine (Hdom x Hnk _ E). rewrite E2. discriminate.
  Qed.

  (** Phase d'un autre processus puis cycle du noyau : un octet de [Acc cs0] hors de [S_fine] est celui de départ. *)
  Lemma acc_low_nonprog p0 curp ctxs qs R (m0 : RiscvMachine.RiscvMachine) mc0 h0 (t sf : MPrivMachine) (hu : HW) c0 :
    Dyn imgP curp ctxs qs R m0 mc0 h0 ->
    TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t ->
    CycPostI imgP p0 curp ctxs qs (Mm t) sf ->
    PmpC c0 hu -> (c0 = cfgP0 \/ c0 = cfgP1 \/ c0 = cfgP2) -> h_pmpcfg0 h0 <> c0 ->
    forall x : word, Acc (of_hw hu) x -> ~ S_fine x -> map.get (Mm sf) x = map.get (RiscvMachine.getMem m0) x.
  Proof.
    intros HD HT HC Hp Hc Hne x Hacc Hx.
    exact (eq_trans (cyc_nonprog_eq p0 curp ctxs qs R m0 mc0 h0 (Mm t) sf HD HC x Hx)
                    (phase_acc_frame h0 hu _ _ t c0 HT Hp Hc Hne x Hacc)).
  Qed.
End FrameL4b.

(** Deux lectures de 4 octets de même valeur : mêmes octets. *)
Lemma option_all_len {A : Type} (l : list (option A)) bs :
  coqutil.Datatypes.List.option_all l = Some bs -> length bs = length l.
Proof.
  revert bs. induction l as [|o l IH]; intros bs H; cbn [coqutil.Datatypes.List.option_all] in H.
  - inversion H. reflexivity.
  - destruct o as [a|]; [ | discriminate ].
    destruct (coqutil.Datatypes.List.option_all l) as [r|] eqn:E; [ | discriminate ].
    inversion H. cbn [length]. f_equal. exact (IH r eq_refl).
Qed.

Lemma option_all_agree (f g : word -> option Init.Byte.byte) (l : list word) (bs : list Init.Byte.byte) :
  coqutil.Datatypes.List.option_all (List.map f l) = Some bs ->
  coqutil.Datatypes.List.option_all (List.map g l) = Some bs ->
  forall x, In x l -> f x = g x.
Proof.
  revert bs. induction l as [|a l IH]; intros bs H1 H2 x Hx; [ destruct Hx | ].
  cbn [List.map coqutil.Datatypes.List.option_all] in H1, H2.
  destruct (f a) as [b1|] eqn:E1; [ | discriminate ].
  destruct (coqutil.Datatypes.List.option_all (List.map f l)) as [r1|] eqn:R1; [ | discriminate ].
  destruct (g a) as [b2|] eqn:E2; [ | discriminate ].
  destruct (coqutil.Datatypes.List.option_all (List.map g l)) as [r2|] eqn:R2; [ | discriminate ].
  inversion H1; subst bs. inversion H2; subst b2 r2.
  destruct Hx as [<- | Hx]; [ rewrite E1, E2; reflexivity | exact (IH r1 eq_refl eq_refl x Hx) ].
Qed.

Lemma load4_agree (m1 m2 : mem32) (p : word) (z : Z) :
  Map.Memory.load_Z m1 p 4 = Some z -> Map.Memory.load_Z m2 p 4 = Some z ->
  forall x, In x (Map.Memory.footprint p 4) -> map.get m1 x = map.get m2 x.
Proof.
  intros H1 H2. cbv [Map.Memory.load_Z Map.Memory.load_bytes] in H1, H2.
  destruct (coqutil.Datatypes.List.option_all (List.map (map.get m1) (Map.Memory.footprint p 4))) as [b1|] eqn:E1; [ | discriminate ].
  destruct (coqutil.Datatypes.List.option_all (List.map (map.get m2) (Map.Memory.footprint p 4))) as [b2|] eqn:E2; [ | discriminate ].
  injection H1 as H1. injection H2 as H2.
  pose proof (option_all_len _ _ E1) as L1. pose proof (option_all_len _ _ E2) as L2.
  rewrite List.length_map in L1, L2.
  assert (Hb : b1 = b2) by exact (LittleEndianList.le_combine_inj b1 b2 (eq_trans L1 (eq_sym L2)) (eq_trans H1 (eq_sym H2))).
  subst b2. exact (option_all_agree _ _ _ b1 E1 E2).
Qed.

Print Assumptions acc_ge_1C00.
Print Assumptions cyc_nonprog_eq.
Print Assumptions acc_low_nonprog.
Print Assumptions load4_agree.
