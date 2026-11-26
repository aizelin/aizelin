(** * J4.3 : le stub [trap_exit].

    Programme (mode M, [sp] = adresse de la zone de contexte [ctx]) :
    - [lw t0, 128(sp) ; csrw mepc, t0] : le pc de reprise ;
    - [csrw mscratch, sp] : [mscratch] = [ctx] (convention K2 en mode utilisateur) ;
    - [lw xr, 4r(sp)] pour r = 1, 3..31 : restauration des registres ;
    - [lw sp, 8(sp)] : le [sp] utilisateur ;
    - [mret]. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.CSR.
Require Import riscv.Utility.Encode.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import processor.PrivPlatform.
Require Import processor.PmpSpec.
Require Import processor.CsrSpec.
Require Import processor.KernelMem.
Require Import processor.KernelTrip.
Require Import processor.KernelSaves.
Require Import processor.KernelLoads.
Require Import processor.KernelEntry.
Require Import processor.KernelPmpProc processor.KernelPmpSnip.
Import ListNotations.

Local Open Scope Z_scope.

Section KernelExit.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.


  Lemma hw_ok_mret h : @hw_ok width h -> @hw_ok width (mret_hw h).
  Proof.
    intros Hok.
    destruct Hok as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19 & A20).
    cbv [hw_ok mret_hw mret_mprv u32] in *. cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp
      h_mtie h_msie h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3 h_tw h_mprv].
    repeat match goal with H: _ /\ _ |- _ => destruct H end.
    (* isa-conf2 lot C : MPRV gardé si MPP = M, remis à 0 sinon *)
    repeat split; try assumption; try (destruct (Z.eqb (h_mpp h) 3); [assumption | left; reflexivity]);
      first [left; reflexivity | right; reflexivity].
  Qed.

  Lemma unsigned_int32ToReg z : 0 <= z < 2 ^ 32 ->
    Zmod.unsigned (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z) : word) = z.
  Proof.
    intros H. subst width.
    change (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z))
      with (Zmod.of_Z (2 ^ 32) (Zmod.signed (Zmod.of_Z (2 ^ 32) z))).
    rewrite Zmod.unsigned_of_Z, Zmod.mod_signed, Zmod.unsigned_of_Z. apply Z.mod_small. lia.
  Qed.

  Definition exit_head : list Instruction :=
    [IInstruction (Lw 5 2 128); CSRInstruction (Csrrw 0 5 833); CSRInstruction (Csrrw 0 2 832);
     IInstruction (Lw 5 2 0); IInstruction (Jalr 1 5 0)].
  Definition exit_loads : list Instruction := map (fun p => IInstruction (Lw (fst p) 2 (snd p))) save_list.
  Definition exit_tail : list Instruction := [IInstruction (Lw 2 2 8); CSRInstruction Mret].
  Definition exit_prog : list Instruction := exit_head ++ exit_loads ++ exit_tail.

  Lemma length_exit_head : length exit_head = 5%nat. Proof. reflexivity. Qed.
  Lemma length_exit_loads : length exit_loads = 30%nat. Proof. reflexivity. Qed.

  Lemma nodup_fst_save_list : NoDup (map fst save_list).
  Proof.
    cbv [save_list save_regs]. cbn [map fst].
    repeat (constructor; [cbn [In]; intros H; repeat (destruct H as [H|H]; [lia|]); exact H|]).
    constructor.
  Qed.

  Lemma save_list_regs : forall p, In p save_list -> 0 < fst p < 32 /\ fst p <> 2.
  Proof.
    intros p Hp. cbv [save_list] in Hp. apply in_map_iff in Hp as [r [<- Hr]]. cbn [fst].
    pose proof (save_regs_range (width := width) r Hr). assert (r <> 2) by (intros ->; exact (not_in_save_regs_2 Hr)). lia.
  Qed.

  Lemma in_save_regs_complete r : 1 <= r <= 31 -> r <> 2 -> In r save_regs.
  Proof. intros H1 H2. cbv [save_regs]. cbn [In]. lia. Qed.

  Lemma csr_set_pmpcfg0 h v : csr_set h (lookupCSR 928) v = hs_pmpcfg0 h (pmp_legal v).
  Proof. reflexivity. Qed.

  (** Les deux configurations du noyau sont légales : l'écriture les garde (isa-conf : ni octet W sans R). *)
  Lemma land_cfgP z : z = cfgP0 \/ z = cfgP1 \/ z = cfgP2 -> pmp_legal z = z.
  Proof. intros [-> | [-> | ->]]; vm_compute; reflexivity. Qed.

  Lemma hw_ok_pmpcfg h z : @hw_ok width h -> (z = cfgP0 \/ z = cfgP1 \/ z = cfgP2) -> @hw_ok width (csr_set h (lookupCSR 928) z).
  Proof.
    intros Hok Hz. rewrite csr_set_pmpcfg0, (land_cfgP z Hz).
    destruct h as [a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19].
    cbv [hw_ok hs_pmpcfg0 u32] in *. cbn in *.
    destruct Hok as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19 & A20).
    destruct A17 as [A17a A17b]. repeat split; first [assumption | lia | (destruct Hz as [Hz | [Hz | Hz]]; rewrite Hz; unfold cfgP0, cfgP1, cfgP2; subst width; assert (HM: 2 ^ 32 = 4294967296) by reflexivity; lia)].
  Qed.

  Theorem trap_exit_correct (ex ctx: word) (regs0: Registers) (mem0: Mem) (xa0: XAddrs) (lg: list LogItem) (h0: HW) z128 z8 z0 :
    Zmod.unsigned ctx mod 4 = 0 -> Zmod.unsigned ctx + 144 <= 2 ^ 32 ->
    getReg regs0 2 = ctx ->
    CodeAt mem0 ex exit_prog -> XAt xa0 ex 37 ->
    Memory.load_Z mem0 (slot ctx 128) 4 = Some z128 ->
    Memory.load_Z mem0 (slot ctx 8) 4 = Some z8 ->
    Memory.load_Z mem0 (slot ctx 0) 4 = Some z0 -> SnipZ z0 -> Snips mem0 xa0 -> Zmod.unsigned ex mod 4 = 0 ->
    (forall r, In r save_regs -> exists z, Memory.load_Z mem0 (slot ctx (4 * r)) 4 = Some z) ->
    exists regs' h',
      Trip 52 (St ex regs0 mem0 xa0 lg h0) (StRet regs' mem0 xa0 lg h') /\
      h' = hs_pmp (hs_mscratch (hs_mepc h0 (Z.land z128 (-4))) (Zmod.unsigned ctx)) (cfg_of_snip z0) /\
      getReg regs' 2 = int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z8) /\
      (forall r z, In r save_regs -> Memory.load_Z mem0 (slot ctx (4 * r)) 4 = Some z ->
         getReg regs' r = int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) /\
      (forall r, 0 < r < 32 -> exists v, map.get regs' r = Some v).
  Proof.
    intros Hca Hcr Hr0 Hcode Hxa Hz128 Hz8 Hz0 Hz0s Hsn Hexa Hrd.
    destruct (zone_slot (Hw := Hw) ctx Hca Hcr) as [Hal _].
    assert (Hzone128: zone_p 128) by (split; [split; lia|reflexivity]).
    assert (Hzone8: zone_p 8) by (split; [split; lia|reflexivity]).
    assert (Hzone0: zone_p 0) by (split; [split; lia|reflexivity]).
    assert (Hb128: 0 <= z128 < 2 ^ 32) by (pose proof (Map.Memory.load_Z_bound _ _ _ _ Hz128); cbn in H; lia).
    assert (Hb8: 0 <= z8 < 2 ^ 32) by (pose proof (Map.Memory.load_Z_bound _ _ _ _ Hz8); cbn in H; lia).
    assert (Hb0: 0 <= z0 < 2 ^ 32) by (pose proof (Map.Memory.load_Z_bound _ _ _ _ Hz0); cbn in H; lia).
    unfold exit_prog in Hcode.
    apply CodeAt_app in Hcode as [Hhead Hcode]. rewrite length_exit_head in Hcode.
    apply CodeAt_app in Hcode as [Hlds Htl]. rewrite length_exit_loads, adv_add in Htl.
    cbv [exit_head] in Hhead. cbn [CodeAt] in Hhead.
    destruct Hhead as (Hl1 & Hv1 & Hl2 & Hv2 & Hl3 & Hv3 & Hl4 & Hv4 & Hl4b & Hv4b & _).
    cbv [exit_tail] in Htl. cbn [CodeAt] in Htl.
    destruct Htl as (Hl5 & Hv5x & Hl6 & Hv6 & _).
    change (XAt xa0 ex 37) with (XAt xa0 ex (5 + (30 + 2))) in Hxa.
    apply XAt_add in Hxa as [Hxh Hxa]. apply XAt_add in Hxa as [Hxl Hxt].
    rewrite adv_add in Hxt.
    cbn [XAt] in Hxh, Hxt. destruct Hxh as (Hx1 & Hx2 & Hx3 & Hx4 & Hx4b & _). destruct Hxt as (Hx5 & Hx6 & _).
    (* 1 : lw t0, 128(sp) *)
    assert (Haddr128: Utility.add (getReg regs0 2) (ZToReg 128) = slot ctx 128) by (rewrite Hr0; reflexivity).
    assert (T1: Trip 1 (St ex regs0 mem0 xa0 lg h0)
                 (St (Zmod.add ex 4) (setReg 5 (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z128)) regs0) mem0 xa0 lg h0)).
    { pose proof (Trip_lw (Hw := Hw) ex regs0 mem0 xa0 lg h0 5 2 128 z128 (conj Hx1 (conj Hl1 Hv1))) as T.
      rewrite Haddr128 in T. apply T; [apply Hal; exact Hzone128|exact Hz128]. }
    set (regs1 := setReg 5 (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z128)) regs0).
    assert (Hv5: regToZ_unsigned (getReg regs1 5) = z128).
    { unfold regs1. rewrite getReg_setReg_same by lia. exact (unsigned_int32ToReg z128 Hb128). }
    (* 2 : csrw mepc, t0 *)
    set (h1 := hs_mepc h0 (Z.land z128 (-4))).
    assert (T2: Trip 1 (St (Zmod.add ex 4) regs1 mem0 xa0 lg h0) (St (Zmod.add (Zmod.add ex 4) 4) regs1 mem0 xa0 lg h1)).
    { pose proof (Trip_csrrw (Hw := Hw) (Zmod.add ex 4) regs1 mem0 xa0 lg h0 0 5 833 eq_refl eq_refl) as T.
      rewrite Hv5 in T. apply T; [|exact (conj Hx2 (conj Hl2 Hv2))].
      intros Hok. split; [exact (hw_ok_mepc (Hw := Hw) h0 z128 (proj1 Hok) Hb128) | exact (proj2 Hok)]. }
    (* 3 : csrw mscratch, sp *)
    assert (Hr1: getReg regs1 2 = ctx) by (unfold regs1; rewrite getReg_setReg_diff by lia; exact Hr0).
    assert (Hrng: 0 <= Zmod.unsigned ctx < 2 ^ width)
      by (pose proof (bits.unsigned_range ctx) as R; apply R; lia).
    set (h2 := hs_mscratch h1 (Zmod.unsigned ctx)).
    assert (T3: Trip 1 (St (Zmod.add (Zmod.add ex 4) 4) regs1 mem0 xa0 lg h1)
                 (St (Zmod.add (Zmod.add (Zmod.add ex 4) 4) 4) regs1 mem0 xa0 lg h2)).
    { pose proof (Trip_csrrw (Hw := Hw) (Zmod.add (Zmod.add ex 4) 4) regs1 mem0 xa0 lg h1 0 2 832 eq_refl eq_refl) as T.
      rewrite Hr1 in T. apply T; [|exact (conj Hx3 (conj Hl3 Hv3))].
      intros Hok. split; [exact (hw_ok_hs_mscratch h1 (Zmod.unsigned ctx) (proj1 Hok) Hrng) | exact (proj2 Hok)]. }
    (* 3b : lw t0, 0(sp) ; csrw pmpcfg0, t0 *)
    assert (Haddr0: Utility.add (getReg regs1 2) (ZToReg 0) = slot ctx 0) by (rewrite Hr1; reflexivity).
    assert (T3b: Trip 1 (St (Zmod.add (Zmod.add (Zmod.add ex 4) 4) 4) regs1 mem0 xa0 lg h2)
                  (St (Zmod.add (Zmod.add (Zmod.add (Zmod.add ex 4) 4) 4) 4)
                      (setReg 5 (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z0)) regs1) mem0 xa0 lg h2)).
    { pose proof (Trip_lw (Hw := Hw) (Zmod.add (Zmod.add (Zmod.add ex 4) 4) 4) regs1 mem0 xa0 lg h2 5 2 0 z0
                    (conj Hx4 (conj Hl4 Hv4))) as T.
      rewrite Haddr0 in T. apply T; [apply Hal; exact Hzone0|exact Hz0]. }
    set (regs4 := setReg 5 (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z0)) regs1).
    (* 3c : jalr ra, 0(t0) : la routine PMP du processus (C4c) *)
    destruct (snip_of_z mem0 xa0 z0 Hsn Hz0s) as (HCs & HXs & Hc).
    assert (Hz0b: 0 <= z0 < 2 ^ 32) by (destruct Hz0s as [-> | [-> | ->]]; lia).
    assert (Hz0w: getReg regs4 5 = ZToReg z0).
    { unfold regs4. rewrite getReg_setReg_same by lia. apply Zmod.unsigned_inj. rewrite (unsigned_int32ToReg z0 Hb0).
      symmetry. exact (unsigned_ZToReg_w (Hw := Hw) z0 Hz0b). }
    assert (Hz0a: Zmod.unsigned (ZToReg z0 : word) mod 4 = 0)
      by (rewrite (unsigned_ZToReg_w (Hw := Hw) z0 Hz0b); destruct Hz0s as [-> | [-> | ->]]; reflexivity).
    destruct (jalr_target_aligned (Hw := Hw) (ZToReg z0) Hz0a) as [Et Ea].
    assert (T3c: Trip 1 (St (Zmod.add (Zmod.add (Zmod.add (Zmod.add ex 4) 4) 4) 4) regs4 mem0 xa0 lg h2)
                  (St (ZToReg z0) (setReg 1 (Utility.add (Zmod.add (Zmod.add (Zmod.add (Zmod.add ex 4) 4) 4) 4) (ZToReg 4)) regs4)
                      mem0 xa0 lg h2)).
    { pose proof (Trip_jalr (Hw := Hw) (Zmod.add (Zmod.add (Zmod.add (Zmod.add ex 4) 4) 4) 4) regs4 mem0 xa0 lg h2 1 5 0
                    (conj Hx4b (conj Hl4b Hv4b))) as T.
      rewrite Hz0w, Et in T. exact (T Ea). }
    set (regs5 := setReg 1 (Utility.add (Zmod.add (Zmod.add (Zmod.add (Zmod.add ex 4) 4) 4) 4) (ZToReg 4)) regs4).
    assert (Hra: getReg regs5 1 = adv ex 5) by (unfold regs5; rewrite getReg_setReg_same by lia; reflexivity).
    assert (Hraa: Zmod.unsigned (getReg regs5 1) mod 4 = 0) by (rewrite Hra; exact (adv_aligned (Hw := Hw) 5 ex Hexa)).
    set (h3 := hs_pmp h2 (cfg_of_snip z0)).
    pose proof (Trip_snip (Hw := Hw) (cfg_of_snip z0) (ZToReg z0) regs5 mem0 xa0 lg h2 Hc HCs HXs Hraa) as T3d.
    rewrite Hra in T3d.
    set (regs6 := fst (exec_list (snip_head (cfg_of_snip z0)) regs5 h2)) in T3d.
    assert (Hr4: getReg regs6 2 = ctx).
    { unfold regs6. rewrite (snip_regs (Hw := Hw)) by (exact Hc || lia).
      unfold regs5. rewrite getReg_setReg_diff by lia. unfold regs4. rewrite getReg_setReg_diff by lia. exact Hr1. }
    (* 4 : les restaurations *)
    assert (Hrd': forall p, In p save_list -> exists z, Memory.load_Z mem0 (slot ctx (snd p)) 4 = Some z).
    { intros p Hp. cbv [save_list] in Hp. apply in_map_iff in Hp as [r [<- Hr]]. cbn [snd]. exact (Hrd r Hr). }
    destruct (Trip_loads (Hw := Hw) 2 ctx zone_p save_list (adv ex 5) regs6 mem0 xa0 lg h3 Hr4
                nodup_fst_save_list save_list_regs (zone_save_list (width := width) (Hw := Hw)) Hal Hrd' Hlds Hxl)
      as (regs2 & T4 & Hb2 & _ & Hval & _ & Hmval).
    (* 5 : lw sp, 8(sp) *)
    assert (Haddr8: Utility.add (getReg regs2 2) (ZToReg 8) = slot ctx 8) by (rewrite Hb2; reflexivity).
    assert (T5: Trip 1 (St (adv ex 35) regs2 mem0 xa0 lg h3)
                 (St (Zmod.add (adv ex 35) 4) (setReg 2 (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z8)) regs2) mem0 xa0 lg h3)).
    { pose proof (Trip_lw (Hw := Hw) (adv ex 35) regs2 mem0 xa0 lg h3 2 2 8 z8 (conj Hx5 (conj Hl5 Hv5x))) as T.
      rewrite Haddr8 in T. apply T; [apply Hal; exact Hzone8|exact Hz8]. }
    set (regs3 := setReg 2 (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z8)) regs2).
    (* 6 : mret *)
    assert (Hokm: @hw_ok width h3 -> @hw_ok width (mret_hw h3)) by (intros Hk; exact (hw_ok_mret h3 Hk)).
    pose proof (Trip_mret (Hw := Hw) (Zmod.add (adv ex 35) 4) regs3 mem0 xa0 lg h3 Hokm
                  (conj Hx6 (conj Hl6 Hv6))) as T6.
    exists regs3, h3. split; [|split; [reflexivity|split; [|split]]].
    - refine (Trip_seq _ _ _ _ _ T1 (Trip_seq _ _ _ _ _ T2 (Trip_seq _ _ _ _ _ T3 (Trip_seq _ _ _ _ _ T3b
        (Trip_seq _ _ _ _ _ T3c (Trip_seq _ _ _ _ _ T3d (Trip_seq _ _ _ _ _ T4 (Trip_seq _ _ _ _ _ T5 T6)))))))).
    - unfold regs3. apply getReg_setReg_same. lia.
    - intros r z Hr Hz. unfold regs3.
      assert (Hne2: r <> 2) by (intros ->; exact (not_in_save_regs_2 Hr)).
      rewrite getReg_setReg_diff by lia.
      apply (Hval r (4 * r) z); [apply in_map_iff; exists r; split; [reflexivity|exact Hr]|exact Hz].
    - intros r Hr. unfold regs3.
      destruct (Z.eq_dec r 2) as [->|Hne2].
      + eexists. apply mget_setReg_same. lia.
      + rewrite mget_setReg_diff by lia.
        assert (Hin: In r save_regs) by (apply in_save_regs_complete; lia).
        destruct (Hrd r Hin) as (z & Hz).
        eexists. eapply Hmval; [|exact Hz]. apply in_map_iff. exists r. split; [reflexivity|exact Hin].
  Qed.

  (** Variante où le noyau compilé rend le contexte dans [a0] (registre 10) : deux instructions de
      liaison, [csrw mscratch, a0 ; csrr sp, mscratch], posent [sp = ctx] puis on enchaîne
      sur [trap_exit]. *)
  Definition exit_prog_a0 : list Instruction :=
    [CSRInstruction (Csrrw 0 10 832); CSRInstruction (Csrrs 2 0 832)] ++ exit_prog.

  Lemma ZToReg_unsigned (ctx: word) : (ZToReg (Zmod.unsigned ctx) : word) = ctx.
  Proof. subst width. apply Zmod.of_Z_unsigned. Qed.

  Theorem trap_exit_a0_correct (ex ctx: word) (regs0: Registers) (mem0: Mem) (xa0: XAddrs) (lg: list LogItem) (h0: HW) z128 z8 z0 :
    Zmod.unsigned ctx mod 4 = 0 -> Zmod.unsigned ctx + 144 <= 2 ^ 32 ->
    getReg regs0 10 = ctx ->
    CodeAt mem0 ex exit_prog_a0 -> XAt xa0 ex 39 ->
    Memory.load_Z mem0 (slot ctx 128) 4 = Some z128 ->
    Memory.load_Z mem0 (slot ctx 8) 4 = Some z8 ->
    Memory.load_Z mem0 (slot ctx 0) 4 = Some z0 -> SnipZ z0 -> Snips mem0 xa0 -> Zmod.unsigned ex mod 4 = 0 ->
    (forall r, In r save_regs -> exists z, Memory.load_Z mem0 (slot ctx (4 * r)) 4 = Some z) ->
    exists regs' h',
      Trip 54 (St ex regs0 mem0 xa0 lg h0) (StRet regs' mem0 xa0 lg h') /\
      h' = hs_pmp (hs_mscratch (hs_mepc (hs_mscratch h0 (Zmod.unsigned ctx)) (Z.land z128 (-4))) (Zmod.unsigned ctx))
             (cfg_of_snip z0) /\
      getReg regs' 2 = int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z8) /\
      (forall r z, In r save_regs -> Memory.load_Z mem0 (slot ctx (4 * r)) 4 = Some z ->
         getReg regs' r = int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) /\
      (forall r, 0 < r < 32 -> exists v, map.get regs' r = Some v).
  Proof.
    intros Hca Hcr Hr0 Hcode Hxa Hz128 Hz8 Hz0 Hz0s Hsn Hexa Hrd.
    unfold exit_prog_a0 in Hcode. cbn [app] in Hcode. cbn [CodeAt] in Hcode.
    destruct Hcode as (Hl1 & Hv1 & Hl2 & Hv2 & Hcode).
    change (XAt xa0 ex 39) with (XAt xa0 ex (2 + 37)) in Hxa.
    apply XAt_add in Hxa as [Hxh Hxa]. cbn [XAt] in Hxh. destruct Hxh as (Hx1 & Hx2 & _).
    set (h1 := hs_mscratch h0 (Zmod.unsigned ctx)).
    assert (T1: Trip 1 (St ex regs0 mem0 xa0 lg h0) (St (Zmod.add ex 4) regs0 mem0 xa0 lg h1)).
    { pose proof (Trip_csrrw_mscratch (Hw := Hw) ex regs0 mem0 xa0 lg h0 0 10 (conj Hx1 (conj Hl1 Hv1))) as T.
      rewrite Hr0 in T. exact T. }
    set (regs1 := setReg 2 (ZToReg (csr_get h1 (lookupCSR 832))) regs0).
    assert (Hr1: getReg regs1 2 = ctx).
    { unfold regs1. rewrite getReg_setReg_same by lia. exact (ZToReg_unsigned ctx). }
    assert (T2: Trip 1 (St (Zmod.add ex 4) regs0 mem0 xa0 lg h1) (St (Zmod.add (Zmod.add ex 4) 4) regs1 mem0 xa0 lg h1)).
    { exact (Trip_csrr (Hw := Hw) (Zmod.add ex 4) regs0 mem0 xa0 lg h1 2 832 eq_refl eq_refl (conj Hx2 (conj Hl2 Hv2))). }
    destruct (trap_exit_correct (Zmod.add (Zmod.add ex 4) 4) ctx regs1 mem0 xa0 lg h1 z128 z8 z0
                Hca Hcr Hr1 Hcode Hxa
                Hz128 Hz8 Hz0 Hz0s Hsn (adv_aligned (Hw := Hw) 2 ex Hexa) Hrd) as (regs' & h' & T3 & Hh' & Hsp & Hregs & Hinit).
    exists regs', h'. split; [|split; [exact Hh'|split; [exact Hsp|split; [exact Hregs|exact Hinit]]]].
    exact (Trip_seq _ _ _ _ _ T1 (Trip_seq _ _ _ _ _ T2 T3)).
  Qed.
End KernelExit.
