(** * B2 : la PMP de l'image laisse passer les accès du noyau en mode M.

    [S_img] sur-approche le domaine de la mémoire du noyau ([Fk]) : [0, 0x1820) (code d'entrée, noyau, données,
    pile, arguments), [0x2000, 0x2800) et [0x3000, 0x3100) (code et rodata des deux programmes).  Les trous
    [0x1820, 0x2000) et [0x2800, 0x3000) empêchent tout accès de 1, 2 ou 4 octets dans [S_img] d'enjamber les
    frontières 0x2000 et 0x3000 (C4c : 0x3000 sépare les réglages PMP des deux processus) ; rien n'est au-dessus de
    0x3100, donc aucune frontière 0x4000 ou de périphérique n'est touchée.  [gate_img] : [GateS] pour
    toute partie de [S_img], avec l'une des deux configurations PMP par processus ([PmpAny]). *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Map.Properties.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Machine riscv.Spec.Decode.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import processor.PrivPlatform.
Require Import processor.PmpSpec.
Require Import processor.CsrSpec.
Require Import processor.KernelEmbedS.
Require Import processor.KernelUProd processor.KernelPmpProc.

Local Open Scope Z_scope.

Section GateImg.
  Local Notation word := (bits 32).
  Context {BW: Bitwidth 32} {Mem: map.map word byte} {Mem_ok: map.ok Mem} {Registers: map.map Register word}.
  Local Existing Instance FE310_mmio.

  Definition S_img (k: word) : Prop :=
    Zmod.unsigned k < 0x1820 \/ (0x1C00 <= Zmod.unsigned k < 0x1E00) \/ (0x2000 <= Zmod.unsigned k < 0x2800) \/
    (0x3000 <= Zmod.unsigned k < 0x3100).

  Lemma unsigned_add_of_Z_small (x: word) i :
    0 <= i -> Zmod.unsigned x + i < 4294967296 ->
    Zmod.unsigned (Zmod.add x (bits.of_Z 32 i)) = Zmod.unsigned x + i.
  Proof.
    intros H0 H1. pose proof (Zmod.unsigned_range x) as Hr.
    rewrite Zmod.unsigned_add, bits.unsigned_of_Z_small.
    - apply Z.mod_small. split; [lia|]. exact H1.
    - split; [exact H0|]. lia.
  Qed.

  (** Une fenêtre de 1, 2 ou 4 octets dans [S_img] reste d'un seul côté du trou. *)
  Lemma window_img (x: word) n :
    (n = 1 \/ n = 2 \/ n = 4)%nat -> window_in (width := 32) S_img x n ->
    Zmod.unsigned x + Z.of_nat n <= 0x1820 \/ (0x1C00 <= Zmod.unsigned x /\ Zmod.unsigned x + Z.of_nat n <= 0x1E00) \/
    (0x2000 <= Zmod.unsigned x /\ Zmod.unsigned x + Z.of_nat n <= 0x2800) \/
    (0x3000 <= Zmod.unsigned x /\ Zmod.unsigned x + Z.of_nat n <= 0x3100).
  Proof.
    intros Hn Hw.
    assert (HM : 2 ^ 32 = 4294967296) by reflexivity.
    pose proof (Zmod.unsigned_range x) as Hr.
    assert (Hn1 : (0 < n)%nat) by lia.
    pose proof (Hw 0%nat Hn1) as H0.
    pose proof (Hw (n - 1)%nat ltac:(lia)) as H1.
    cbv [S_img] in H0, H1.
    assert (Hub : Zmod.unsigned x < 4294967296) by lia.
    rewrite (unsigned_add_of_Z_small x (Z.of_nat 0)) in H0 by lia.
    assert (Hu0 : Zmod.unsigned x < 0x3100) by (destruct H0 as [H|[H|[H|H]]]; lia).
    rewrite (unsigned_add_of_Z_small x (Z.of_nat (n - 1))) in H1 by lia.
    assert (Hz : Z.of_nat n = 1 \/ Z.of_nat n = 2 \/ Z.of_nat n = 4) by lia.
    destruct H0 as [H0|[H0|[H0|H0]]]; destruct H1 as [H1|[H1|[H1|H1]]]; lia.
  Qed.

  (** La PMP de l'image laisse passer, en mode M, tout accès du noyau dans [S ⊆ S_img] et tout accès de
      périphérique aligné. *)
  Lemma gate_img (S: word -> Prop) (h: HW) :
    PmpAny h -> h.(h_mprv) = 0 -> (forall k, S k -> S_img k) -> GateS S (of_hw h) Machine.
  Proof.
    intros Hp Hv0 Hsub at_ x n Hn Ha.
    assert (HA : PmpA h /\ (h_pmpcfg0 h = cfgP0 \/ h_pmpcfg0 h = cfgP1 \/ h_pmpcfg0 h = cfgP2)).
    { destruct Hp as [(Hc & HA) | [(Hc & HA) | (Hc & HA)]]; (split; [exact HA | ]);
      [left; exact Hc | right; left; exact Hc | right; right; exact Hc]. }
    destruct HA as ((Ha0 & Ha1 & Ha2 & Ha3) & Hcc).
    cbv [pmp_gate]. rewrite (data_mode_0 (of_hw h) Machine Hv0).   (* isa-conf2 lot C *)
    cbv [pmp_okR of_hw]. cbn [r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3].
    rewrite Ha0, Ha1, Ha2, Ha3.
    change (regToZ_unsigned x) with (Zmod.unsigned x).
    destruct Ha as [Hw | (Hm & Hal)].
    - assert (Hw' : window_in (width := 32) S_img x n) by (intros i Hi; apply Hsub; apply Hw; exact Hi).
      pose proof (window_img x n Hn Hw') as [H | [(H1 & H2) | [(H1 & H2) | (H1 & H2)]]].
      + apply (pmp_p_machine_low (h_pmpcfg0 h) Hcc); [pose proof (Zmod.unsigned_range x); lia | lia | lia].
      + apply (pmp_p_machine_idle (h_pmpcfg0 h) Hcc); lia.
      + apply (pmp_p_machine_mid0 (h_pmpcfg0 h) Hcc); lia.
      + apply (pmp_p_machine_mid1 (h_pmpcfg0 h) Hcc); lia.
    - cbv [isMMIOAligned FE310_mmio] in Hal. cbn in Hal. destruct Hal as (-> & Hal).
      apply pmp_ok_machine; [pose proof (Zmod.unsigned_range x); lia | right; right; reflexivity | exact Hal].
  Qed.
  Lemma mmio_iff (x: word) : isMMIOAddr x <-> (isOTP x \/ isPRCI x \/ isGPIO0 x \/ isUART0 x \/ isSPI1 x).
  Proof. split; intro H; exact H. Qed.

  (** Une fenêtre alignée de périphérique est faite d'adresses de périphérique. *)
  Lemma mmio_window (a: word) n i :
    isMMIOAddr a -> isMMIOAligned n a -> (i < n)%nat -> isMMIOAddr (Zmod.add a (bits.of_Z 32 (Z.of_nat i))).
  Proof.
    intros Ha (-> & Hal) Hi.
    assert (HM : 2 ^ 32 = 4294967296) by reflexivity.
    pose proof (Zmod.unsigned_range a) as Hr.
    rewrite mmio_iff. apply mmio_iff in Ha.
    assert (Hua : Zmod.unsigned a < 4294967296) by lia.
    assert (Hu : Zmod.unsigned (Zmod.add a (bits.of_Z 32 (Z.of_nat i))) = Zmod.unsigned a + Z.of_nat i).
    { apply unsigned_add_of_Z_small; [lia|].
      destruct Ha as [H|[H|[H|[H|H]]]]; cbv [isOTP isPRCI isGPIO0 isUART0 isSPI1] in H; lia. }
    cbv [isOTP isPRCI isGPIO0 isUART0 isSPI1]. rewrite Hu.
    destruct Ha as [H|[H|[H|[H|H]]]]; cbv [isOTP isPRCI isGPIO0 isUART0 isSPI1] in H;
      [left|right; left|right; right; left|right; right; right; left|right; right; right; right]; Z.div_mod_to_equations; lia.
  Qed.

End GateImg.

Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.Run.
Require Import riscv.Utility.runsToNonDet.
Require Import processor.KernelRT.
Require Import processor.KernelFrame.
Require Import processor.KernelRoundtrip.

Section RTRestricted.
  Local Notation word := (bits 32).
  Context {BW: Bitwidth 32} {Mem: map.map word byte} {Mem_ok: map.ok Mem} {Registers: map.map Register word}.
  Local Existing Instance FE310_mmio.
  Local Notation M := (free action result).

  Lemma Fr_of_split (mem mK mR: Mem) :
    map.split mem mK mR -> map.undef_on mem isMMIOAddr ->
    Fr (width := 32) (fun k => map.get mK k <> None) mR.
  Proof.
    intros Hs Hu. split.
    - intros k Hk. destruct Hs as [_ Hd]. destruct (map.get mR k) as [v|] eqn:E; [|reflexivity].
      exfalso. destruct (map.get mK k) as [w|] eqn:E2; [|apply Hk; reflexivity]. exact (Hd k w v E2 E).
    - intros a n Ha Hal i Hi. pose proof (mmio_window a n i Ha Hal Hi) as Hw.
      pose proof (Hu _ Hw) as Hn. destruct Hs as [Hm _]. destruct (map.get mR (Zmod.add a (bits.of_Z 32 (Z.of_nat i)))) as [v|] eqn:E; [|reflexivity].
      exfalso. rewrite Hm, map.get_putmany_dec, E in Hn. rewrite map.get_empty in Hn. discriminate.
  Qed.


  (** Un [runsTo] de bedrock2 pour la machine **restreinte** [b0] (mémoire réduite à l'empreinte du noyau),
      avec cadre [m2] (le reste de la mémoire), donne le [RT] de la machine complète en mode M, sous la PMP de
      l'image, pourvu que le domaine de la mémoire restreinte soit dans [S_img] et que le cadre soit vide
      sur ce domaine et sur les fenêtres de périphériques. *)
  Lemma RT_embed_restricted (h: HW) (b0: MetricRiscvMachine) (m2: Mem) (Q: MPrivMachine -> Prop)
        (P: MetricRiscvMachine -> Prop) :
    PmpAny h -> h.(h_mprv) = 0 ->
    (forall k, map.get (getMem (getMachine b0)) k <> None -> S_img k) ->
    Fr (fun k => map.get (getMem (getMachine b0)) k <> None) m2 ->
    runsToNonDet.runsTo (fun (b: MetricRiscvMachine) (mid: MetricRiscvMachine -> Prop) =>
                           free.interp interp_action (run1 RV32IM : M unit) b (fun _ => mid)) b0 P ->
    (forall b', P b' -> dom_in (fun k => map.get (getMem (getMachine b0)) k <> None) (getMachine b') ->
       RT (extMP m2 (mkMPrivMachine b' (of_hw h) Machine)) Q) ->
    RT (extMP m2 (mkMPrivMachine b0 (of_hw h) Machine)) Q.
  Proof.
    intros Hp Hv0 Hsub Hf Hrun Hcont.
    set (S := fun k => map.get (getMem (getMachine b0)) k <> None).
    assert (Hd0 : dom_in S (getMachine b0)) by (intros k Hk; exact Hk).
    assert (HG : GateS S (of_hw h) Machine) by exact (gate_img S h Hp Hv0 Hsub).
    pose proof (RT_embed_S (of_hw h) Machine S
                  (fun s => exists b', s = mkMPrivMachine b' (of_hw h) Machine /\ P b' /\ dom_in S (getMachine b'))
                  P b0 eq_refl HG Hd0 Hrun) as H0.
    assert (H1 : RT (mkMPrivMachine b0 (of_hw h) Machine)
                    (fun s => exists b', s = mkMPrivMachine b' (of_hw h) Machine /\ P b' /\ dom_in S (getMachine b'))).
    { apply H0. intros b' Hpb Hdb. apply RT_done. exists b'. split; [reflexivity|]. split; assumption. }
    pose proof (RT_frame S m2 _ (mkMPrivMachine b0 (of_hw h) Machine) Hf Hd0 H1) as H2.
    eapply RT_bind; [exact H2|].
    intros s'' (s' & (b' & -> & Hpb & Hdb) & ->).
    exact (Hcont b' Hpb Hdb).
  Qed.
End RTRestricted.
