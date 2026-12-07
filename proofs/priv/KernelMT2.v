(** * B1 (suite) : suites de [sw] et de [lw] en mode M, forme « introduction ».

    Pendants de [Trip_saves] ([KernelSaves.v]) et [Trip_loads] ([KernelLoads.v]) pour [RT] : on part de l'état
    après la suite, déterminé explicitement ([saves_mem], [saves_xa] ; [loads_regs]), et on remonte à l'état
    avant.  Les hypothèses sont celles des lemmes d'élimination. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.Monads.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Utility.runsToNonDet.
Require Import riscv.Spec.Primitives.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.Execute.
Require Import riscv.Spec.ExecuteI.
Require Import riscv.Spec.LeakageOfInstr.
Require Import riscv.Utility.Encode.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import processor.PrivPlatform.
Require Import processor.CsrSpec.
Require Import processor.KernelModel.
Require Import processor.KernelProg.
Require Import processor.KernelTrip.
Require Import processor.KernelConf2.
Require Import riscv.Spec.CSR riscv.Spec.CSRField riscv.Spec.CSRSpec riscv.Spec.ExecuteCSR riscv.Spec.Machine.
Require Import coqutil.Map.Memory coqutil.Word.LittleEndianList.
Require Import processor.KernelMem processor.KernelSaves processor.KernelLoads processor.KernelPmpProc.
Require Import processor.KernelMT.
Import ListNotations.

Local Open Scope Z_scope.

(* isa-conf2 lot C : [MPRV] = 0, tiré de l'état exact [St] (ou de [hw_okM]) du contexte. *)
Ltac mprv0 :=
  first [ assumption
        | match goal with H: St _ _ _ _ _ _ _ |- _ => exact (proj2 (proj1 H)) end
        | match goal with H: hw_okM _ |- _ => exact (proj2 H) end ].

Section KernelMT2.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.

  Lemma MT_saves base ctx (Zs: Z -> Prop) :
    forall (L: list (Z * Z)) pc regs mem xa lg h P,
    getReg regs base = ctx ->
    NoDup (map snd L) ->
    (forall p, In p L -> Zs (snd p)) ->
    (forall o, Zs o -> Zmod.unsigned (slot ctx o) mod 4 = 0) ->
    (forall o o', Zs o -> Zs o' -> o <> o' -> far (slot ctx o) (slot ctx o')) ->
    (forall o, In o (map snd L) -> exists z, Memory.load_Z mem (slot ctx o) 4 = Some z) ->
    CodeAt mem pc (map (fun p => IInstruction (Sw base (fst p) (snd p))) L) ->
    XAt xa pc (length L) ->
    (forall o, In o (map snd L) -> FarCode (slot ctx o) pc (length L)) ->
    RTs (St (adv pc (length L)) regs (saves_mem ctx regs L mem) (saves_xa ctx L xa) lg h) P ->
    RTs (St pc regs mem xa lg h) P.
  Proof.
    induction L as [|[r o] L IH]; intros pc regs mem xa lg h P Hb Hnd Hsub Hal Hfar Hrd Hcode Hxa Hfc Hnext.
    - exact Hnext.
    - cbn [map length fst snd CodeAt] in *.
      destruct Hcode as (Hl & Hv & Hcode').
      destruct Hxa as (Hx & Hxa').
      apply NoDup_cons_iff in Hnd as [Hnotin Hnd'].
      assert (Hoz: Zs o) by (apply (Hsub (r, o)); left; reflexivity).
      assert (Hsubl: forall p, In p L -> Zs (snd p)) by (intros p Hp; apply Hsub; right; exact Hp).
      set (a0 := slot ctx o) in *.
      destruct (Hrd o (or_introl eq_refl)) as [z0 Hz0].
      set (v := regToInt32 (getReg regs r)).
      set (bs := le_split 4 (Zmod.unsigned v)).
      set (mem1 := Map.Memory.unchecked_store_bytes mem a0 bs).
      assert (Hst: Memory.store_bytes 4 mem a0 v = Some mem1) by exact (store4_ok mem a0 z0 v Hz0).
      assert (Hlen: length bs = 4%nat) by apply length_le_split.
      assert (Haddr: Utility.add (getReg regs base) (ZToReg o) = a0) by (rewrite Hb; reflexivity).
      set (xa1 := invalidateWrittenXAddrs 4 a0 xa).
      assert (Hfo: forall o', In o' (map snd L) -> far a0 (slot ctx o')).
      { intros o' Ho'. pose proof Ho' as Ho2. apply in_map_iff in Ho' as [[r' o2] [Heq Hin]]. cbn [snd] in Heq. subst o2.
        apply Hfar; [exact Hoz| |].
        - apply (Hsub (r', o')). right. exact Hin.
        - intros ->. exact (Hnotin Ho2). }
      assert (Hun1: forall p, far a0 p -> Memory.load_Z mem1 p 4 = Memory.load_Z mem p 4)
        by (intros p Hp; exact (load_Z_unchecked_far (Hw := Hw) mem a0 p bs Hlen Hp)).
      assert (Hmap: length (map (fun p : Z * Z => IInstruction (Sw base (fst p) (snd p))) L) = length L)
        by apply map_length.
      intros s Hs.
      refine (MT_sw pc regs mem xa lg h base r o mem1 P (conj Hx (conj Hl Hv)) _ _ _ s Hs).
      + rewrite Haddr. apply (gate_machine (Hw := Hw)); [|mprv0]. apply Hal. exact Hoz.
      + rewrite Haddr. exact Hst.
      + rewrite Haddr. fold xa1.
        refine (IH (Zmod.add pc 4) regs mem1 xa1 lg h P Hb Hnd' Hsubl Hal Hfar _ _ _ _ Hnext).
        * intros o' Ho'. rewrite (Hun1 _ (Hfo o' Ho')). apply Hrd. right. exact Ho'.
        * apply (CodeAt_store_far (Hw := Hw) mem a0 bs _ Hlen); [|exact Hcode'].
          rewrite Hmap. destruct (Hfc o (or_introl eq_refl)) as [_ Hf]. exact Hf.
        * apply (XAt_invalidate_far (Hw := Hw)); [|exact Hxa']. destruct (Hfc o (or_introl eq_refl)) as [_ Hf]. exact Hf.
        * intros o' Ho'. destruct (Hfc o' (or_intror Ho')) as [_ Hf]. exact Hf.
  Qed.

  (** Les registres après la suite de [lw r, o(base)] pour [(r, o)] dans [L] (mémoire inchangée). *)
  Definition zread (mem: Mem) (ctx: word) (o: Z) : Z :=
    match Memory.load_Z mem (slot ctx o) 4 with Some z => z | None => 0 end.

  Fixpoint loads_regs (ctx: word) (L: list (Z * Z)) (regs: Registers) (mem: Mem) : Registers :=
    match L with
    | nil => regs
    | (r, o) :: L' => loads_regs ctx L' (setReg r (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) (zread mem ctx o))) regs) mem
    end.

  Lemma MT_loads base ctx (Zs: Z -> Prop) :
    forall (L: list (Z * Z)) pc regs mem xa lg h P,
    getReg regs base = ctx ->
    NoDup (map fst L) ->
    (forall p, In p L -> 0 < fst p < 32 /\ fst p <> base) ->
    (forall p, In p L -> Zs (snd p)) ->
    (forall o, Zs o -> Zmod.unsigned (slot ctx o) mod 4 = 0) ->
    (forall p, In p L -> exists z, Memory.load_Z mem (slot ctx (snd p)) 4 = Some z) ->
    CodeAt mem pc (map (fun p => IInstruction (Lw (fst p) base (snd p))) L) ->
    XAt xa pc (length L) ->
    RTs (St (adv pc (length L)) (loads_regs ctx L regs mem) mem xa lg h) P ->
    RTs (St pc regs mem xa lg h) P.
  Proof.
    induction L as [|[r o] L IH]; intros pc regs mem xa lg h P Hb Hnd Hr Hsub Hal Hrd Hcode Hxa Hnext.
    - exact Hnext.
    - cbn [map length fst snd CodeAt] in *.
      destruct Hcode as (Hl & Hv & Hcode'). destruct Hxa as (Hx & Hxa').
      apply NoDup_cons_iff in Hnd as [Hnotin Hnd'].
      destruct (Hrd (r, o) (or_introl eq_refl)) as [z0 Hz0]. cbn [snd] in Hz0.
      assert (Hrr: 0 < r < 32 /\ r <> base) by (apply (Hr (r, o)); left; reflexivity).
      assert (Hoz: Zs o) by (apply (Hsub (r, o)); left; reflexivity).
      assert (Haddr: Utility.add (getReg regs base) (ZToReg o) = slot ctx o) by (rewrite Hb; reflexivity).
      assert (Hzr: zread mem ctx o = z0) by (unfold zread; rewrite Hz0; reflexivity).
      set (regs1 := setReg r (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z0)) regs).
      assert (Hb1: getReg regs1 base = ctx)
        by (subst regs1; rewrite getReg_setReg_diff' by (exact (proj2 Hrr)); exact Hb).
      intros s Hs.
      refine (MT_lw pc regs mem xa lg h r base o z0 P (conj Hx (conj Hl Hv)) _ _ _ s Hs).
      + rewrite Haddr. apply (gate_machine (Hw := Hw)); [|mprv0]. apply Hal. exact Hoz.
      + rewrite Haddr. exact Hz0.
      + refine (IH (Zmod.add pc 4) regs1 mem xa lg h P Hb1 Hnd' (fun p Hp => Hr p (or_intror Hp)) (fun p Hp => Hsub p (or_intror Hp))
                  Hal (fun p Hp => Hrd p (or_intror Hp)) Hcode' Hxa' _).
        change (loads_regs ctx L (setReg r (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) (zread mem ctx o))) regs) mem)
          with (loads_regs ctx ((r, o) :: L) regs mem) in *.
        cbn [loads_regs] in Hnext. rewrite Hzr in Hnext. exact Hnext.
  Qed.

  (** Les faits sur [loads_regs] (mêmes énoncés que ceux de [Trip_loads]). *)
  Lemma loads_regs_facts base ctx :
    forall (L: list (Z * Z)) regs mem,
    getReg regs base = ctx ->
    NoDup (map fst L) ->
    (forall p, In p L -> 0 < fst p < 32 /\ fst p <> base) ->
    (forall p, In p L -> exists z, Memory.load_Z mem (slot ctx (snd p)) 4 = Some z) ->
    getReg (loads_regs ctx L regs mem) base = ctx /\
    (forall r, (forall p, In p L -> fst p <> r) -> getReg (loads_regs ctx L regs mem) r = getReg regs r) /\
    (forall r o z, In (r, o) L -> Memory.load_Z mem (slot ctx o) 4 = Some z ->
       getReg (loads_regs ctx L regs mem) r = int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) /\
    (forall r, (forall p, In p L -> fst p <> r) -> map.get (loads_regs ctx L regs mem) r = map.get regs r) /\
    (forall r o z, In (r, o) L -> Memory.load_Z mem (slot ctx o) 4 = Some z ->
       map.get (loads_regs ctx L regs mem) r = Some (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z))).
  Proof.
    induction L as [|[r o] L IH]; intros regs mem Hb Hnd Hr Hrd.
    - cbn [loads_regs]. refine (conj Hb (conj (fun _ _ => eq_refl) (conj (fun r o z H => False_ind _ H)
        (conj (fun _ _ => eq_refl) (fun r o z H => False_ind _ H))))).
    - cbn [map fst snd] in *.
      apply NoDup_cons_iff in Hnd as [Hnotin Hnd'].
      destruct (Hrd (r, o) (or_introl eq_refl)) as [z0 Hz0]. cbn [snd] in Hz0.
      assert (Hrr: 0 < r < 32 /\ r <> base) by (apply (Hr (r, o)); left; reflexivity).
      assert (Hzr: zread mem ctx o = z0) by (unfold zread; rewrite Hz0; reflexivity).
      set (regs1 := setReg r (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z0)) regs).
      assert (Hb1: getReg regs1 base = ctx)
        by (subst regs1; rewrite getReg_setReg_diff' by (exact (proj2 Hrr)); exact Hb).
      destruct (IH regs1 mem Hb1 Hnd' (fun p Hp => Hr p (or_intror Hp)) (fun p Hp => Hrd p (or_intror Hp)))
        as (Hb2 & Hother & Hval & Hmap & Hset).
      cbn [loads_regs]. rewrite Hzr. fold regs1.
      refine (conj Hb2 (conj _ (conj _ (conj _ _)))).
      + intros r' Hne. rewrite (Hother r'); [|intros p Hp; apply Hne; right; exact Hp].
        subst regs1. apply getReg_setReg_diff'. apply (Hne (r, o)). left. reflexivity.
      + intros r' o' z [Heq|Hin] Hz.
        * injection Heq as <- <-. rewrite (Hother r).
          -- subst regs1. rewrite getReg_setReg_same' by exact (proj1 Hrr).
             rewrite Hz0 in Hz. injection Hz as <-. reflexivity.
          -- intros p Hp. intros E. apply Hnotin. apply in_map_iff. exists p. split; [exact E|exact Hp].
        * exact (Hval r' o' z Hin Hz).
      + intros r' Hne. rewrite (Hmap r'); [|intros p Hp; apply Hne; right; exact Hp].
        subst regs1. apply get_setReg_diff. intros E. apply (Hne (r, o)); [left; reflexivity|exact E].
      + intros r' o' z [Heq|Hin] Hz.
        * injection Heq as <- <-. rewrite (Hmap r).
          -- subst regs1. rewrite get_setReg_same by exact (proj1 Hrr). rewrite Hz0 in Hz. injection Hz as <-. reflexivity.
          -- intros p Hp. intros E. apply Hnotin. apply in_map_iff. exists p. split; [exact E|exact Hp].
        * exact (Hset r' o' z Hin Hz).
  Qed.
End KernelMT2.

Require Import processor.KernelEntry processor.KernelTramp processor.KernelExit processor.CsrSpec processor.KernelPmpSnip.

Section KernelMT3.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.

  (** Le tremplin, forme « introduction » : mêmes hypothèses et mêmes faits que [tramp_correct]. *)
  Theorem tramp_RT (pc ksp: word) (regs: Registers) (mem: Mem) (xa: XAddrs) (lg: list LogItem) (h: HW) (jal_imm: Z) :
    @hw_okM width h ->
    Zmod.unsigned ksp mod 4 = 0 -> Zmod.unsigned ksp + 144 <= 2 ^ 32 ->
    getReg regs 2 = ksp ->
    (forall p, In p tramp_loads -> exists z, Memory.load_Z mem (slot ksp (snd p)) 4 = Some z) ->
    CodeAt mem pc (tramp_prog jal_imm) -> XAt xa pc 10 ->
    Utility.remu (Utility.add (adv pc 9) (ZToReg jal_imm)) (ZToReg 4) = ZToReg 0 ->
    let regs' := loads_regs ksp tramp_loads regs mem in
    (getReg regs' 2 = ksp /\
     (forall r z i, (i < 8)%nat -> r = 10 + Z.of_nat i ->
        Memory.load_Z mem (slot ksp (4 * Z.of_nat i)) 4 = Some z ->
        getReg regs' r = int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) /\
     (forall r, (r < 10 \/ 18 <= r) -> getReg regs' r = getReg regs r) /\
     (forall r z i, (i < 8)%nat -> r = 10 + Z.of_nat i ->
        Memory.load_Z mem (slot ksp (4 * Z.of_nat i)) 4 = Some z ->
        map.get regs' r = Some (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z))) /\
     (forall r, (r < 10 \/ 18 <= r) -> map.get regs' r = map.get regs r)) /\
    (forall P, RTs (St (Utility.add (adv pc 9) (ZToReg jal_imm)) regs' mem xa lg (hclr h)) P -> RTs (St pc regs mem xa lg h) P).
  Proof.
    intros Hok Hca Hcr Hr2 Hrd Hcode Hxa Hal regs'.
    destruct (zone_slot (Hw := Hw) ksp Hca Hcr) as [Hzal _].
    pose proof (loads_regs_facts 2 ksp tramp_loads regs mem Hr2 (nodup_tramp_loads (width := width)) (tramp_loads_range (width := width)) Hrd)
      as (Hb & Hother & Hval & Hmap & Hset).
    split.
    - refine (conj Hb (conj _ (conj _ (conj _ _)))).
      + intros r z i Hi -> Hz. apply (Hval (10 + Z.of_nat i) (4 * Z.of_nat i) z); [|exact Hz].
        cbv [tramp_loads]. apply in_map_iff. exists i. split; [reflexivity|]. apply in_seq. lia.
      + intros r Hr. apply Hother. intros p Hp. cbv [tramp_loads] in Hp. apply in_map_iff in Hp as [i [<- Hi]].
        cbn [fst]. apply in_seq in Hi. lia.
      + intros r z i Hi -> Hz. apply (Hset (10 + Z.of_nat i) (4 * Z.of_nat i) z); [|exact Hz].
        cbv [tramp_loads]. apply in_map_iff. exists i. split; [reflexivity|]. apply in_seq. lia.
      + intros r Hr. apply Hmap. intros p Hp. cbv [tramp_loads] in Hp. apply in_map_iff in Hp as [i [<- Hi]].
        cbn [fst]. apply in_seq in Hi. lia.
    - intros P Hnext.
      unfold tramp_prog in Hcode. apply CodeAt_app in Hcode as [Hlds Hrest].
      rewrite length_map, length_tramp_loads in Hrest.
      change 10%nat with (length tramp_loads + 2)%nat in Hxa. apply XAt_add in Hxa as [Hxl Hxr].
      change (adv pc 8) with (adv pc (length tramp_loads)) in Hxr, Hrest.
      change (adv pc 9) with (adv pc (length tramp_loads + 1)) in Hal |- *.
      cbn [CodeAt] in Hrest. destruct Hrest as (Hlc & Hvc & Hrest). destruct Hrest as (Hlj & Hvj & _).
      cbn [XAt] in Hxr. destruct Hxr as (Hxc & Hxj & _).
      assert (HzZ: regToZ_unsigned (ZToReg 0 : word) = 0).
      { apply regToZ_ZToReg. split; [lia | rewrite Hw; reflexivity]. }
      assert (Hadv: Zmod.add (adv pc (length tramp_loads)) 4 = adv pc (length tramp_loads + 1)).
      { rewrite <- adv_add. reflexivity. }
      eapply (MT_loads (Hw := Hw) 2 ksp zone_p tramp_loads pc regs mem xa lg h P Hr2 (nodup_tramp_loads (width := width)) (tramp_loads_range (width := width))
                (tramp_loads_zone (width := width) (Hw := Hw)) Hzal Hrd Hlds Hxl).
      eapply (MT_csrrw (Hw := Hw) (adv pc (length tramp_loads)) (loads_regs ksp tramp_loads regs mem) mem xa lg h 0 0 772 P
                (conj Hxc (conj Hlc Hvc)) mie_perm mie_ccls
                (ltac:(intros Hk; rewrite getReg_0, HzZ; exact (hw_okM_hclr (Hw := Hw) h Hk)))).
      cbn [negb Z.eqb]. rewrite getReg_0, HzZ, Hadv. rewrite Hadv in Hxj, Hlj.
      eapply (MT_jal (adv pc (length tramp_loads + 1)) (loads_regs ksp tramp_loads regs mem) mem xa lg (csr_set h (lookupCSR 772) 0) 0 jal_imm P);
        [ exact (conj Hxj (conj Hlj Hvj)) | exact Hal | rewrite setReg_zero; exact Hnext ].

  Qed.

  (** Le stub [trap_exit], forme « introduction » : mêmes hypothèses et mêmes faits que [trap_exit_correct]. *)
  Theorem trap_exit_RT (ex ctx: word) (regs0: Registers) (mem0: Mem) (xa0: XAddrs) (lg: list LogItem) (h0: HW) z128 z8 z0 :
    Zmod.unsigned ctx mod 4 = 0 -> Zmod.unsigned ctx + 144 <= 2 ^ 32 ->
    getReg regs0 2 = ctx ->
    CodeAt mem0 ex exit_prog -> XAt xa0 ex 37 ->
    Memory.load_Z mem0 (slot ctx 128) 4 = Some z128 ->
    Memory.load_Z mem0 (slot ctx 8) 4 = Some z8 ->
    Memory.load_Z mem0 (slot ctx 0) 4 = Some z0 -> SnipZ z0 -> Snips mem0 xa0 -> Zmod.unsigned ex mod 4 = 0 ->
    (forall r, In r save_regs -> exists z, Memory.load_Z mem0 (slot ctx (4 * r)) 4 = Some z) ->
    let regs1 := setReg 5 (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z128)) regs0 in
    let regs4 := setReg 5 (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z0)) regs1 in
    let h2 := hs_mscratch (hs_mepc h0 (Z.land z128 (-4))) (Zmod.unsigned ctx) in
    let regs5 := setReg 1 (Utility.add (Zmod.add (Zmod.add (Zmod.add (Zmod.add ex 4) 4) 4) 4) (ZToReg 4)) regs4 in
    let regs6 := fst (exec_list (snip_head (cfg_of_snip z0)) regs5 h2) in
    let h3 := hs_pmp h2 (cfg_of_snip z0) in
    let regs3 := setReg 2 (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z8)) (loads_regs ctx save_list regs6 mem0) in
    (getReg regs3 2 = int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z8) /\
     (forall r z, In r save_regs -> Memory.load_Z mem0 (slot ctx (4 * r)) 4 = Some z ->
        getReg regs3 r = int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) /\
     (forall r, 0 < r < 32 -> exists v, map.get regs3 r = Some v)) /\
    (forall P, RTs (StRet regs3 mem0 xa0 lg h3) P -> RTs (St ex regs0 mem0 xa0 lg h0) P).
  Proof.
    intros Hca Hcr Hr0 Hcode Hxa Hz128 Hz8 Hz0 Hz0s Hsn Hexa Hrd regs1 regs4 h2 regs5 regs6 h3 regs3.
    destruct (zone_slot (Hw := Hw) ctx Hca Hcr) as [Hal _].
    destruct (snip_of_z mem0 xa0 z0 Hsn Hz0s) as (HCs & HXs & Hc).
    assert (Hzone128: zone_p 128) by (split; [split; lia|reflexivity]).
    assert (Hzone8: zone_p 8) by (split; [split; lia|reflexivity]).
    assert (Hzone0: zone_p 0) by (split; [split; lia|reflexivity]).
    assert (Hb128: 0 <= z128 < 2 ^ 32) by (pose proof (Map.Memory.load_Z_bound _ _ _ _ Hz128); cbn in H; lia).
    assert (Hb8: 0 <= z8 < 2 ^ 32) by (pose proof (Map.Memory.load_Z_bound _ _ _ _ Hz8); cbn in H; lia).
    assert (Hb0: 0 <= z0 < 2 ^ 32) by (pose proof (Map.Memory.load_Z_bound _ _ _ _ Hz0); cbn in H; lia).
    assert (Hr1: getReg regs1 2 = ctx) by (unfold regs1; rewrite getReg_setReg_diff by lia; exact Hr0).
    assert (Hr4: getReg regs4 2 = ctx) by (unfold regs4; rewrite getReg_setReg_diff by lia; exact Hr1).
    assert (Hr6: getReg regs6 2 = ctx).
    { unfold regs6. rewrite (snip_regs (Hw := Hw)) by (exact Hc || lia).
      unfold regs5. rewrite getReg_setReg_diff by lia. exact Hr4. }
    assert (Hrd': forall p, In p save_list -> exists z, Memory.load_Z mem0 (slot ctx (snd p)) 4 = Some z).
    { intros p Hp. cbv [save_list] in Hp. apply in_map_iff in Hp as [r [<- Hr]]. cbn [snd]. exact (Hrd r Hr). }
    pose proof (loads_regs_facts 2 ctx save_list regs6 mem0 Hr6 (nodup_fst_save_list (width := width)) (save_list_regs (width := width) (Hw := Hw)) Hrd')
      as (Hb2 & Hother & Hval & Hmap & Hset).
    split.
    - refine (conj _ (conj _ _)).
      + unfold regs3. apply getReg_setReg_same. lia.
      + intros r z Hr Hz. unfold regs3.
        assert (Hne2: r <> 2) by (intros ->; exact (not_in_save_regs_2 Hr)).
        rewrite getReg_setReg_diff by lia.
        apply (Hval r (4 * r) z); [apply in_map_iff; exists r; split; [reflexivity|exact Hr]|exact Hz].
      + intros r Hr. unfold regs3.
        destruct (Z.eq_dec r 2) as [->|Hne2].
        * eexists. apply mget_setReg_same. lia.
        * rewrite mget_setReg_diff by lia.
          assert (Hin: In r save_regs) by (apply (in_save_regs_complete (width := width)); lia).
          destruct (Hrd r Hin) as (z & Hz).
          eexists. eapply Hset; [|exact Hz]. apply in_map_iff. exists r. split; [reflexivity|exact Hin].
    - intros P Hnext s Hs0. pose proof (proj2 (proj1 Hs0)) as Hmprv0. revert s Hs0.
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
      assert (Haddr128: Utility.add (getReg regs0 2) (ZToReg 128) = slot ctx 128) by (rewrite Hr0; reflexivity).
      assert (Hv5: regToZ_unsigned (getReg regs1 5) = z128).
      { unfold regs1. rewrite getReg_setReg_same by lia. exact (unsigned_int32ToReg (Hw := Hw) z128 Hb128). }
      set (h1 := hs_mepc h0 (Z.land z128 (-4))).
      assert (Hrng: 0 <= Zmod.unsigned ctx < 2 ^ width)
        by (pose proof (bits.unsigned_range ctx) as R; apply R; lia).
      (* 1 : lw t0, 128(sp) *)
      eapply (MT_lw ex regs0 mem0 xa0 lg h0 5 2 128 z128 P (conj Hx1 (conj Hl1 Hv1)));
        [ rewrite Haddr128; apply (gate_machine (Hw := Hw)); [|mprv0]; apply Hal; exact Hzone128
        | rewrite Haddr128; exact Hz128 | ].
      (* 2 : csrw mepc, t0 *)
      eapply (MT_csrrw (Hw := Hw) (Zmod.add ex 4) regs1 mem0 xa0 lg h0 0 5 833 P (conj Hx2 (conj Hl2 Hv2)) eq_refl eq_refl).
      { intros Hok. rewrite Hv5. split; [exact (hw_ok_mepc (Hw := Hw) h0 z128 (proj1 Hok) Hb128) | exact (proj2 Hok)]. }
      rewrite Hv5. replace (csr_set h0 (lookupCSR 833) z128) with h1 by reflexivity.
      (* 3 : csrw mscratch, sp *)
      eapply (MT_csrrw (Hw := Hw) (Zmod.add (Zmod.add ex 4) 4) regs1 mem0 xa0 lg h1 0 2 832 P (conj Hx3 (conj Hl3 Hv3)) eq_refl eq_refl).
      { intros Hok. rewrite Hr1. split; [exact (hw_ok_hs_mscratch h1 (Zmod.unsigned ctx) (proj1 Hok) Hrng) | exact (proj2 Hok)]. }
      rewrite Hr1. replace (csr_set h1 (lookupCSR 832) (regToZ_unsigned ctx)) with h2 by reflexivity.
      (* 3b : lw t0, 0(sp) *)
      assert (Haddr0: Utility.add (getReg regs1 2) (ZToReg 0) = slot ctx 0) by (rewrite Hr1; reflexivity).
      eapply (MT_lw (Zmod.add (Zmod.add (Zmod.add ex 4) 4) 4) regs1 mem0 xa0 lg h2 5 2 0 z0 P (conj Hx4 (conj Hl4 Hv4)));
        [ rewrite Haddr0; apply (gate_machine (Hw := Hw)); [|mprv0]; apply Hal; exact Hzone0
        | rewrite Haddr0; exact Hz0 | ].
      (* 3c : jalr ra, 0(t0) : la routine PMP du processus (C4c) *)
      assert (Hz0b: 0 <= z0 < 2 ^ 32) by (destruct Hz0s as [-> | [-> | ->]]; lia).
      assert (Hz0w: getReg regs4 5 = ZToReg z0).
      { unfold regs4. rewrite getReg_setReg_same by lia. apply Zmod.unsigned_inj.
        rewrite (unsigned_int32ToReg (Hw := Hw) z0 Hb0). symmetry. exact (unsigned_ZToReg_w (Hw := Hw) z0 Hz0b). }
      assert (Hz0a: Zmod.unsigned (ZToReg z0 : word) mod 4 = 0)
        by (rewrite (unsigned_ZToReg_w (Hw := Hw) z0 Hz0b); destruct Hz0s as [-> | [-> | ->]]; reflexivity).
      destruct (jalr_target_aligned (Hw := Hw) (ZToReg z0) Hz0a) as [Et Ea].
      eapply (MT_jalr (Hw := Hw) (Zmod.add (Zmod.add (Zmod.add (Zmod.add ex 4) 4) 4) 4) regs4 mem0 xa0 lg h2 1 5 0 P
                (conj Hx4b (conj Hl4b Hv4b))).
      { rewrite Hz0w, Et. exact Ea. }
      rewrite Hz0w, Et. change (setReg 1 _ regs4) with regs5.
      assert (Hra: getReg regs5 1 = adv ex 5) by (unfold regs5; rewrite getReg_setReg_same by lia; reflexivity).
      apply (MT_snip (Hw := Hw) (cfg_of_snip z0) (ZToReg z0) regs5 mem0 xa0 lg h2 P Hc HCs HXs).
      { rewrite Hra. exact (adv_aligned (Hw := Hw) 5 ex Hexa). }
      rewrite Hra. change (fst (exec_list (snip_head (cfg_of_snip z0)) regs5 h2)) with regs6.
      change (hs_pmp h2 (cfg_of_snip z0)) with h3.
      (* 4 : les restaurations *)
      eapply (MT_loads (Hw := Hw) 2 ctx zone_p save_list (adv ex 5) regs6 mem0 xa0 lg h3 P Hr6 (nodup_fst_save_list (width := width)) (save_list_regs (width := width) (Hw := Hw))
                (zone_save_list (width := width) (Hw := Hw)) Hal Hrd' Hlds Hxl).
      (* 5 : lw sp, 8(sp) *)
      assert (Haddr8: Utility.add (getReg (loads_regs ctx save_list regs6 mem0) 2) (ZToReg 8) = slot ctx 8)
        by (rewrite Hb2; reflexivity).
      eapply (MT_lw (adv (adv ex 5) (length save_list)) (loads_regs ctx save_list regs6 mem0) mem0 xa0 lg h3 2 2 8 z8 P).
      { rewrite length_save_list. rewrite adv_add. change (5 + 30)%nat with 35%nat. exact (conj Hx5 (conj Hl5 Hv5x)). }
      { rewrite Haddr8. apply (gate_machine (Hw := Hw)); [|mprv0]. apply Hal. exact Hzone8. }
      { rewrite Haddr8. exact Hz8. }
      (* 6 : mret *)
      eapply MT_mret.
      { rewrite length_save_list. rewrite adv_add. cbn [Nat.add]. exact (conj Hx6 (conj Hl6 Hv6)). }
      { exact (hw_ok_mret h3). }
      exact Hnext.
  Qed.

  (** Une étape « lire un CSR dans t0, le ranger dans la zone de contexte », forme « introduction ». *)
  Lemma MT_phase_C (entry ctx: word) (k: nat) c o regs (mem0 mem: Mem) (xa0 xa: XAddrs) (lg: list LogItem) h (Sprev: list Z) :
    perm_trap Machine false c = false -> ccls_of (lookupCSR c) = CFive ->
    getReg regs 2 = ctx -> zone_p o ->
    (forall o, zone_p o -> Zmod.unsigned (slot ctx o) mod 4 = 0) ->
    (forall o o', zone_p o -> zone_p o' -> o <> o' -> far (slot ctx o) (slot ctx o')) ->
    (forall o k n, zone_p o -> (k + n <= 42)%nat -> FarCode (slot ctx o) (adv entry k) n) ->
    (k + 2 <= 42)%nat ->
    (exists z, Memory.load_Z mem0 (slot ctx o) 4 = Some z) ->
    (forall o', In o' Sprev -> zone_p o' /\ o' <> o) ->
    Unch ctx Sprev mem0 mem xa0 xa ->
    CodeAt mem0 (adv entry k) (entry_c c o) -> XAt xa0 (adv entry k) 2 ->
    forall P,
      RTs (St (adv (adv entry k) 2) (setReg 5 (ZToReg (csr_get h (lookupCSR c))) regs)
             (stw ctx o (ZToReg (csr_get h (lookupCSR c))) mem) (invalidateWrittenXAddrs 4 (slot ctx o) xa) lg h) P ->
      RTs (St (adv entry k) regs mem xa lg h) P.
  Proof.
    intros Hp Hc Hr2 Ho Hal Hfar Hfc Hk Hrd HS U Hcode Hxa P Hnext s Hs0. pose proof (proj2 (proj1 Hs0)) as Hmprv0. revert s Hs0.
    assert (Hrd': exists z, Memory.load_Z mem (slot ctx o) 4 = Some z).
    { rewrite (load_after ctx Sprev mem0 mem xa0 xa o Hfar U Ho HS). exact Hrd. }
    assert (HF: forall o', In o' Sprev -> FarCode (slot ctx o') (adv entry k) 2)
      by (intros o' Ho'; exact (Hfc o' k 2%nat (proj1 (HS o' Ho')) Hk)).
    pose proof (CodeAt_unch ctx Sprev mem0 mem xa0 xa (entry_c c o) U (adv entry k) HF Hcode) as Hcode'.
    pose proof (XAt_unch ctx Sprev mem0 mem xa0 xa U 2%nat (adv entry k) HF Hxa) as Hxa'.
    cbv [entry_c] in Hcode'. cbn [CodeAt] in Hcode'. destruct Hcode' as (Hl1 & Hv1 & Hl2 & Hv2 & _).
    cbn [XAt] in Hxa'. destruct Hxa' as (Hx1 & Hx2 & _).
    set (v := ZToReg (csr_get h (lookupCSR c))).
    set (regs1 := setReg 5 v regs).
    assert (Hr2': getReg regs1 2 = ctx) by (unfold regs1; rewrite getReg_setReg_diff by lia; exact Hr2).
    destruct Hrd' as [z0 Hz0].
    set (v5 := regToInt32 (getReg regs1 5)).
    assert (Hst: Memory.store_bytes 4 mem (Utility.add (getReg regs1 2) (ZToReg o)) v5
                 = Some (stw ctx o v mem)).
    { rewrite Hr2'. assert (Hv5: v5 = regToInt32 v) by (unfold v5, regs1; rewrite getReg_setReg_same by lia; reflexivity).
      rewrite Hv5. exact (store4_ok mem (slot ctx o) z0 (regToInt32 v) Hz0). }
    eapply (MT_csrr (Hw := Hw) (adv entry k) regs mem xa lg h 5 c P (conj Hx1 (conj Hl1 Hv1)) Hp Hc).
    eapply (MT_sw (Zmod.add (adv entry k) 4) regs1 mem xa lg h 2 5 o (stw ctx o v mem) P).
    - exact (conj Hx2 (conj Hl2 Hv2)).
    - rewrite Hr2'. apply (gate_machine (Hw := Hw)); [|mprv0]. apply Hal. exact Ho.
    - exact Hst.
    - rewrite Hr2'. exact Hnext.
  Qed.

  Theorem trap_entry_RT (entry ctx: word) (jal_imm: Z) (regs0: Registers) (mem0: Mem) (xa0: XAddrs) (lg: list LogItem) (h0: HW) :
    Zmod.unsigned entry mod 4 = 0 -> Zmod.unsigned entry + 4 * 42 < 2 ^ 32 ->
    ZToReg (h_mscratch h0) = ctx ->
    Zmod.unsigned ctx mod 4 = 0 -> Zmod.unsigned ctx + 144 <= 2 ^ 32 ->
    (Zmod.unsigned ctx + 144 <= Zmod.unsigned entry \/ Zmod.unsigned entry + 168 <= Zmod.unsigned ctx) ->
    CodeAt mem0 entry (entry_prog jal_imm) -> XAt xa0 entry 42 ->
    (forall o, zone_p o -> exists z, Memory.load_Z mem0 (slot ctx o) 4 = Some z) ->
    Utility.remu (Utility.add (adv entry 41) (ZToReg jal_imm)) (ZToReg 4) = ZToReg 0 ->
    exists regs' mem' xa' h' ksp,
      (h' = hs_mscratch h0 0 /\
      Memory.load_Z mem0 (slot ctx 140) 4 = Some ksp /\
      getReg regs' 1 = Utility.add (adv entry 41) (ZToReg 4) /\
      getReg regs' 2 = int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) ksp) /\
      getReg regs' 5 = ZToReg (h_mtval h0) /\
      (forall r, r <> 1 -> r <> 2 -> r <> 5 -> getReg regs' r = getReg regs0 r) /\
      (forall r, In r save_regs ->
         Memory.load_Z mem' (slot ctx (4 * r)) 4 = Some (Zmod.unsigned (regToInt32 (getReg regs0 r)))) /\
      Memory.load_Z mem' (slot ctx 8) 4 = Some (Zmod.unsigned (regToInt32 (getReg regs0 2))) /\
      Memory.load_Z mem' (slot ctx 128) 4 = Some (Zmod.unsigned (regToInt32 (ZToReg (h_mepc h0)))) /\
      Memory.load_Z mem' (slot ctx 132) 4 = Some (Zmod.unsigned (regToInt32 (ZToReg (h_mcause h0)))) /\
      Memory.load_Z mem' (slot ctx 136) 4 = Some (Zmod.unsigned (regToInt32 (ZToReg (h_mtval h0)))) /\
      Unch ctx Sf mem0 mem' xa0 xa' /\
      mem' = stw ctx 136 (ZToReg (h_mtval h0)) (stw ctx 132 (ZToReg (h_mcause h0))
               (stw ctx 128 (ZToReg (h_mepc h0)) (stw ctx 8 (getReg regs0 2)
                 (saves_mem ctx (setReg 2 ctx regs0) save_list mem0)))) /\
      xa' = invalidateWrittenXAddrs 4 (slot ctx 136) (invalidateWrittenXAddrs 4 (slot ctx 132)
              (invalidateWrittenXAddrs 4 (slot ctx 128) (invalidateWrittenXAddrs 4 (slot ctx 8)
                (saves_xa ctx save_list xa0)))) /\
      (forall r, r <> 1 -> r <> 2 -> r <> 5 -> map.get regs' r = map.get regs0 r) /\
      map.get regs' 1 = Some (Utility.add (adv entry 41) (ZToReg 4)) /\
      map.get regs' 2 = Some (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) ksp)) /\
      (exists v, map.get regs' 5 = Some v)) /\
    (forall P, RTs (St (Utility.add (adv entry 41) (ZToReg jal_imm)) regs' mem' xa' lg h') P ->
               RTs (St entry regs0 mem0 xa0 lg h0) P).
  Proof.
    intros Hea Her Hctx Hca Hcr Hdisj Hcode Hxa Hrd Hjal.
    destruct (zone_slot (Hw := Hw) ctx Hca Hcr) as [Hal Hfar].
    pose proof (farcode_ctx (Hw := Hw) entry ctx Hea Her Hca Hcr Hdisj) as Hfc.
    cbn [entry_prog CodeAt] in Hcode.
    destruct Hcode as (Hl0 & Hv0 & Hcode).
    apply CodeAt_app in Hcode. destruct Hcode as [Hsc Htl].
    rewrite length_save_code in Htl.
    change (XAt xa0 entry 42) with (XAt xa0 entry (1 + (30 + 11))) in Hxa.
    apply XAt_add in Hxa. destruct Hxa as [Hx0 Hxa].
    apply XAt_add in Hxa. destruct Hxa as [Hxs Hxt].
    destruct Hx0 as [Hx0 _].
    (* A : csrrw sp, mscratch, sp *)
    pose proof (Trip_csrrw_mscratch (Hw := Hw) entry regs0 mem0 xa0 lg h0 2 2 (conj Hx0 (conj Hl0 Hv0))) as TA.
    set (regs1 := setReg 2 ctx regs0).
    set (h1 := hs_mscratch h0 (regToZ_unsigned (getReg regs0 2))).
    assert (TA': Trip 1 (St entry regs0 mem0 xa0 lg h0) (St (Zmod.add entry 4) regs1 mem0 xa0 lg h1)).
    { subst regs1 h1. rewrite <-Hctx. exact TA. }
    clear TA.
    (* B : les sauvegardes *)
    assert (Hr1: getReg regs1 2 = ctx) by (subst regs1; apply getReg_setReg_same; lia).
    assert (Hzs: forall o, In o (map snd save_list) -> zone_p o) by (intros o Ho; exact (proj1 (save_snd_facts (width := width) (Hw := Hw) o Ho))).
    assert (Hrd_save: forall o, In o (map snd save_list) -> exists z, Memory.load_Z mem0 (slot ctx o) 4 = Some z)
      by (intros o Ho; apply Hrd; apply Hzs; exact Ho).
    assert (Hfc_save: forall o, In o (map snd save_list) -> FarCode (slot ctx o) (Zmod.add entry 4) (length save_list))
      by (intros o Ho; exact (Hfc o 1%nat 30%nat (Hzs o Ho) ltac:(lia))).
    destruct (Trip_saves (Hw := Hw) 2 ctx zone_p save_list (Zmod.add entry 4) regs1 mem0 xa0 lg h1
                Hr1 (nodup_save_list (width := width)) (zone_save_list (width := width) (Hw := Hw)) Hal Hfar Hrd_save Hsc Hxs Hfc_save)
      as (mem1 & xa1 & TB & SB & UB1 & UB2 & EB & EBx).
    assert (UB: Unch ctx (map snd save_list) mem0 mem1 xa0 xa1) by (split; assumption).
    (* découpage du reste du code *)
    cbv [entry_tail] in Htl.
    change (adv (Zmod.add entry 4) 30) with (adv entry 31) in Htl.
    apply CodeAt_app in Htl as [Hc1 Htl]. rewrite length_entry_c, adv_add in Htl.
    apply CodeAt_app in Htl as [Hc2 Htl]. rewrite length_entry_c, adv_add in Htl.
    apply CodeAt_app in Htl as [Hc3 Htl]. rewrite length_entry_c, adv_add in Htl.
    apply CodeAt_app in Htl as [Hc4 Htl]. rewrite length_entry_c, adv_add in Htl.
    change (adv (adv entry 1) 30) with (adv entry 31) in Hxt.
    change (XAt xa0 (adv entry 31) 11) with (XAt xa0 (adv entry 31) (2 + (2 + (2 + (2 + 3))))) in Hxt.
    apply XAt_add in Hxt as [Hxc1 Hxt]. rewrite adv_add in Hxt.
    apply XAt_add in Hxt as [Hxc2 Hxt]. rewrite adv_add in Hxt.
    apply XAt_add in Hxt as [Hxc3 Hxt]. rewrite adv_add in Hxt.
    apply XAt_add in Hxt as [Hxc4 Hxt]. rewrite adv_add in Hxt.
    assert (Hz8: zone_p 8) by (split; [split; lia|reflexivity]).
    assert (Hz128: zone_p 128) by (split; [split; lia|reflexivity]).
    assert (Hz132: zone_p 132) by (split; [split; lia|reflexivity]).
    assert (Hz136: zone_p 136) by (split; [split; lia|reflexivity]).
    assert (Hz140: zone_p 140) by (split; [split; lia|reflexivity]).
    (* C1 : mscratch -> 8 *)
    destruct (phase_C (Hw := Hw) entry ctx 31%nat 832 8 regs1 mem0 mem1 xa0 xa1 lg h1 (map snd save_list)
                eq_refl eq_refl Hr1 Hz8 Hal Hfar Hfc ltac:(lia) (Hrd 8 Hz8)
                (fun o' Ho' => let f := save_snd_facts (width := width) (Hw := Hw) o' Ho' in conj (proj1 f) (proj1 (proj2 f)))
                UB Hc1 Hxc1) as (mem2 & xa2 & TC1 & SC1 & UC1 & EC1 & EX1).
    set (regs2 := setReg 5 (ZToReg (csr_get h1 (lookupCSR 832))) regs1) in *.
    assert (Hr2: getReg regs2 2 = ctx) by (subst regs2; rewrite getReg_setReg_diff by lia; exact Hr1).
    assert (U2: Unch ctx (map snd save_list ++ [8]) mem0 mem2 xa0 xa2)
      by exact (Unch_trans ctx _ _ mem0 mem1 mem2 xa0 xa1 xa2 UB UC1).
    (* C2 : mepc -> 128 *)
    destruct (phase_C (Hw := Hw) entry ctx 33%nat 833 128 regs2 mem0 mem2 xa0 xa2 lg h1 (map snd save_list ++ [8])
                eq_refl eq_refl Hr2 Hz128 Hal Hfar Hfc ltac:(lia) (Hrd 128 Hz128)
                (HS_app _ _ _ (HS_save (width := width) (Hw := Hw) 128 ltac:(tauto)) (single_ne 8 128 Hz8 ltac:(lia)))
                U2 Hc2 Hxc2) as (mem3 & xa3 & TC2 & SC2 & UC2 & EC2 & EX2).
    set (regs3 := setReg 5 (ZToReg (csr_get h1 (lookupCSR 833))) regs2) in *.
    assert (Hr3: getReg regs3 2 = ctx) by (subst regs3; rewrite getReg_setReg_diff by lia; exact Hr2).
    assert (U3: Unch ctx ((map snd save_list ++ [8]) ++ [128]) mem0 mem3 xa0 xa3)
      by exact (Unch_trans ctx _ _ mem0 mem2 mem3 xa0 xa2 xa3 U2 UC2).
    (* C3 : mcause -> 132 *)
    destruct (phase_C (Hw := Hw) entry ctx 35%nat 834 132 regs3 mem0 mem3 xa0 xa3 lg h1 ((map snd save_list ++ [8]) ++ [128])
                eq_refl eq_refl Hr3 Hz132 Hal Hfar Hfc ltac:(lia) (Hrd 132 Hz132)
                (HS_app _ _ _ (HS_app _ _ _ (HS_save (width := width) (Hw := Hw) 132 ltac:(tauto)) (single_ne 8 132 Hz8 ltac:(lia)))
                        (single_ne 128 132 Hz128 ltac:(lia)))
                U3 Hc3 Hxc3) as (mem4 & xa4 & TC3 & SC3 & UC3 & EC3 & EX3).
    set (regs4 := setReg 5 (ZToReg (csr_get h1 (lookupCSR 834))) regs3) in *.
    assert (Hr4: getReg regs4 2 = ctx) by (subst regs4; rewrite getReg_setReg_diff by lia; exact Hr3).
    assert (U4: Unch ctx (((map snd save_list ++ [8]) ++ [128]) ++ [132]) mem0 mem4 xa0 xa4)
      by exact (Unch_trans ctx _ _ mem0 mem3 mem4 xa0 xa3 xa4 U3 UC3).
    (* C4 : mtval -> 136 *)
    destruct (phase_C (Hw := Hw) entry ctx 37%nat 835 136 regs4 mem0 mem4 xa0 xa4 lg h1 (((map snd save_list ++ [8]) ++ [128]) ++ [132])
                eq_refl eq_refl Hr4 Hz136 Hal Hfar Hfc ltac:(lia) (Hrd 136 Hz136)
                (HS_app _ _ _ (HS_app _ _ _ (HS_app _ _ _ (HS_save (width := width) (Hw := Hw) 136 ltac:(tauto)) (single_ne 8 136 Hz8 ltac:(lia)))
                        (single_ne 128 136 Hz128 ltac:(lia))) (single_ne 132 136 Hz132 ltac:(lia)))
                U4 Hc4 Hxc4) as (mem5 & xa5 & TC4 & SC4 & UC4 & EC4 & EX4).
    set (regs5 := setReg 5 (ZToReg (csr_get h1 (lookupCSR 835))) regs4) in *.
    assert (Hr5: getReg regs5 2 = ctx) by (subst regs5; rewrite getReg_setReg_diff by lia; exact Hr4).
    assert (U5: Unch ctx ((((map snd save_list ++ [8]) ++ [128]) ++ [132]) ++ [136]) mem0 mem5 xa0 xa5)
      by exact (Unch_trans ctx _ _ mem0 mem4 mem5 xa0 xa4 xa5 U4 UC4).
    assert (U5f: Unch ctx Sf mem0 mem5 xa0 xa5) by exact (Unch_mono ctx _ Sf mem0 mem5 xa0 xa5 incl_Sf U5).
    (* le reste : csrw mscratch, zero ; lw sp, 140(sp) ; jal ra, kernel_trap *)
    assert (Hld_unch: forall k, (k + 1 <= 42)%nat ->
              Memory.load_Z mem5 (adv entry k) 4 = Memory.load_Z mem0 (adv entry k) 4)
      by (intros k Hk; apply (proj1 U5f); intros o Ho; exact (proj1 (Hfc o k 1%nat (zone_Sf (width := width) (Hw := Hw) o Ho) Hk))).
    assert (Hx_unch: forall k, (k + 1 <= 42)%nat -> isXAddr4 (adv entry k) xa0 -> isXAddr4 (adv entry k) xa5)
      by (intros k Hk; apply (proj2 U5f); intros o Ho; exact (proj1 (Hfc o k 1%nat (zone_Sf (width := width) (Hw := Hw) o Ho) Hk))).
    cbn [CodeAt] in Htl. cbn [XAt] in Hxt.
    destruct Htl as (Hld & Hvd & Hle & Hve & Hlj & Hvj & _).
    destruct Hxt as (Hxd & Hxe & Hxj & _).
    assert (fetchD: fetchable (adv entry 39) mem5 xa5 (CSRInstruction (Csrrw 0 0 832))).
    { split; [exact (Hx_unch 39%nat ltac:(lia) Hxd)|split; [|exact Hvd]].
      rewrite (Hld_unch 39%nat ltac:(lia)). exact Hld. }
    assert (fetchE: fetchable (adv entry 40) mem5 xa5 (IInstruction (Lw 2 2 140))).
    { split; [exact (Hx_unch 40%nat ltac:(lia) Hxe)|split; [|exact Hve]].
      rewrite (Hld_unch 40%nat ltac:(lia)). exact Hle. }
    assert (fetchF: fetchable (adv entry 41) mem5 xa5 (IInstruction (Jal 1 jal_imm))).
    { split; [exact (Hx_unch 41%nat ltac:(lia) Hxj)|split; [|exact Hvj]].
      rewrite (Hld_unch 41%nat ltac:(lia)). exact Hlj. }
    pose proof (Trip_csrrw_mscratch (Hw := Hw) (adv entry 39) regs5 mem5 xa5 lg h1 0 0 fetchD) as TD.
    set (h2 := hs_mscratch h1 (regToZ_unsigned (getReg regs5 0))) in *.
    destruct (Hrd 140 Hz140) as [ksp Hksp].
    assert (Hksp5: Memory.load_Z mem5 (slot ctx 140) 4 = Some ksp).
    { rewrite (load_after ctx Sf mem0 mem5 xa0 xa5 140 Hfar U5f Hz140
                 (fun o' Ho' => conj (zone_Sf (width := width) (Hw := Hw) o' Ho') (Sf_ne_140 (width := width) (Hw := Hw) o' Ho'))).
      exact Hksp. }
    assert (TE: Trip 1 (St (adv entry 40) regs5 mem5 xa5 lg h2)
                  (St (Zmod.add (adv entry 40) 4)
                      (setReg 2 (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) ksp)) regs5) mem5 xa5 lg h2)).
    { apply (Trip_lw (Hw := Hw) (adv entry 40) regs5 mem5 xa5 lg h2 2 2 140 ksp fetchE).
      - rewrite Hr5. exact (Hal 140 Hz140).
      - rewrite Hr5. exact Hksp5. }
    set (regs6 := setReg 2 (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) ksp)) regs5).
    pose proof (Trip_jal (adv entry 41) regs6 mem5 xa5 lg h2 1 jal_imm fetchF Hjal) as TF.
    set (regs7 := setReg 1 (Utility.add (adv entry 41) (ZToReg 4)) regs6).
    exists regs7, mem5, xa5, h2, ksp.
    refine (conj _ _).
    - assert (Hz4: forall r, In r save_regs -> zone_p (4 * r)).
      { intros r Hr. pose proof (save_regs_range (width := width) r Hr) as R.
        split; [split; lia|rewrite Z.mul_comm; apply Z.mod_mul; lia]. }
      split.
      { cbv [h2 h1]. rewrite getReg_0.
        change (regToZ_unsigned (ZToReg 0)) with (Zmod.unsigned (ZToReg 0 : word)).
        rewrite (unsigned_ZToReg_0 (Hw := Hw)). reflexivity. }
      split; [exact Hksp|].
      split.
      { unfold regs7. apply getReg_setReg_same. lia. }
      split.
      { unfold regs7. rewrite getReg_setReg_diff by lia. unfold regs6. apply getReg_setReg_same. lia. }
      split.
      { unfold regs7. rewrite getReg_setReg_diff by lia. unfold regs6. rewrite getReg_setReg_diff by lia.
        unfold regs5. apply getReg_setReg_same. lia. }
      split.
      { intros r Hn1 Hn2 Hn5. unfold regs7. rewrite getReg_setReg_diff by lia.
        unfold regs6. rewrite getReg_setReg_diff by lia.
        unfold regs5. rewrite getReg_setReg_diff by lia.
        unfold regs4. rewrite getReg_setReg_diff by lia.
        unfold regs3. rewrite getReg_setReg_diff by lia.
        unfold regs2. rewrite getReg_setReg_diff by lia.
        unfold regs1. apply getReg_setReg_diff. lia. }
      split.
      { intros r Hr.
        assert (Hin: In (r, 4 * r) save_list) by (apply in_map_iff; exists r; split; [reflexivity|exact Hr]).
        pose proof (SB r (4 * r) Hin) as H1.
        assert (Hne2: r <> 2) by (intros ->; exact (not_in_save_regs_2 Hr)).
        assert (Hrr: getReg regs1 r = getReg regs0 r) by (unfold regs1; apply getReg_setReg_diff; lia).
        rewrite Hrr in H1.
        pose proof (save_regs_range (width := width) r Hr) as R. pose proof (Hz4 r Hr) as Hz.
        rewrite (load_after ctx [136] mem4 mem5 xa4 xa5 (4 * r) Hfar UC4 Hz (single_ne 136 (4 * r) Hz136 ltac:(lia))).
        rewrite (load_after ctx [132] mem3 mem4 xa3 xa4 (4 * r) Hfar UC3 Hz (single_ne 132 (4 * r) Hz132 ltac:(lia))).
        rewrite (load_after ctx [128] mem2 mem3 xa2 xa3 (4 * r) Hfar UC2 Hz (single_ne 128 (4 * r) Hz128 ltac:(lia))).
        rewrite (load_after ctx [8] mem1 mem2 xa1 xa2 (4 * r) Hfar UC1 Hz (single_ne 8 (4 * r) Hz8 ltac:(lia))).
        exact H1. }
      split.
      { assert (E8: ZToReg (csr_get h1 (lookupCSR 832)) = getReg regs0 2)
          by (change (ZToReg (Zmod.unsigned (getReg regs0 2)) = getReg regs0 2); apply Zmod.of_Z_unsigned).
        rewrite E8 in SC1.
        rewrite (load_after ctx [136] mem4 mem5 xa4 xa5 8 Hfar UC4 Hz8 (single_ne 136 8 Hz136 ltac:(lia))).
        rewrite (load_after ctx [132] mem3 mem4 xa3 xa4 8 Hfar UC3 Hz8 (single_ne 132 8 Hz132 ltac:(lia))).
        rewrite (load_after ctx [128] mem2 mem3 xa2 xa3 8 Hfar UC2 Hz8 (single_ne 128 8 Hz128 ltac:(lia))).
        exact SC1. }
      split.
      { rewrite (load_after ctx [136] mem4 mem5 xa4 xa5 128 Hfar UC4 Hz128 (single_ne 136 128 Hz136 ltac:(lia))).
        rewrite (load_after ctx [132] mem3 mem4 xa3 xa4 128 Hfar UC3 Hz128 (single_ne 132 128 Hz132 ltac:(lia))).
        exact SC2. }
      split.
      { rewrite (load_after ctx [136] mem4 mem5 xa4 xa5 132 Hfar UC4 Hz132 (single_ne 136 132 Hz136 ltac:(lia))).
        exact SC3. }
      split; [exact SC4|].
      split; [exact U5f|].
      assert (E8': ZToReg (csr_get h1 (lookupCSR 832)) = getReg regs0 2)
        by (change (ZToReg (Zmod.unsigned (getReg regs0 2)) = getReg regs0 2); apply Zmod.of_Z_unsigned).
      split; [rewrite EC4, EC3, EC2, EC1, EB, E8'; reflexivity|].
      split; [rewrite EX4, EX3, EX2, EX1, EBx; reflexivity|].
      split.
      { intros r Hn1 Hn2 Hn5. unfold regs7. rewrite mget_setReg_diff by lia.
        unfold regs6. rewrite mget_setReg_diff by lia.
        unfold regs5. rewrite mget_setReg_diff by lia.
        unfold regs4. rewrite mget_setReg_diff by lia.
        unfold regs3. rewrite mget_setReg_diff by lia.
        unfold regs2. rewrite mget_setReg_diff by lia.
        unfold regs1. apply mget_setReg_diff. lia. }
      split.
      { unfold regs7. apply mget_setReg_same. lia. }
      split.
      { unfold regs7. rewrite mget_setReg_diff by lia. unfold regs6. apply mget_setReg_same. lia. }
      { unfold regs7. rewrite mget_setReg_diff by lia. unfold regs6. rewrite mget_setReg_diff by lia.
        unfold regs5. eexists. apply mget_setReg_same. lia. }
    - intros P Hnext s Hs0. pose proof (proj2 (proj1 Hs0)) as Hmprv0. revert s Hs0.
      assert (Hrng0: 0 <= Zmod.unsigned (getReg regs0 2) < 2 ^ width)
        by (pose proof (bits.unsigned_range (getReg regs0 2)) as R; apply R; lia).
      (* A : csrrw sp, mscratch, sp *)
      eapply (MT_csrrw (Hw := Hw) entry regs0 mem0 xa0 lg h0 2 2 832 P (conj Hx0 (conj Hl0 Hv0)) eq_refl eq_refl).
      { intros Hok. split; [exact (hw_ok_hs_mscratch h0 (regToZ_unsigned (getReg regs0 2)) (proj1 Hok) Hrng0) | exact (proj2 Hok)]. }
      assert (EA : (if negb (Z.eqb 2 0) then setReg 2 (ZToReg (csr_get h0 (lookupCSR 832))) regs0 else regs0) = regs1)
        by (subst regs1; cbn [Z.eqb negb Pos.eqb]; cbv iota; rewrite <-Hctx; reflexivity).
      rewrite EA.
      change (csr_set h0 (lookupCSR 832) (regToZ_unsigned (getReg regs0 2))) with h1.
      (* B : les sauvegardes *)
      eapply (MT_saves (Hw := Hw) 2 ctx zone_p save_list (Zmod.add entry 4) regs1 mem0 xa0 lg h1 P Hr1 (nodup_save_list (width := width))
                (zone_save_list (width := width) (Hw := Hw)) Hal Hfar Hrd_save Hsc Hxs Hfc_save).
      rewrite <- EB, <- EBx.
      (* C1 *)
      eapply (MT_phase_C entry ctx 31%nat 832 8 regs1 mem0 mem1 xa0 xa1 lg h1 (map snd save_list)
                eq_refl eq_refl Hr1 Hz8 Hal Hfar Hfc ltac:(lia) (Hrd 8 Hz8)
                (fun o' Ho' => let f := save_snd_facts (width := width) (Hw := Hw) o' Ho' in conj (proj1 f) (proj1 (proj2 f)))
                UB Hc1 Hxc1).
      rewrite <- EC1, <- EX1.
      (* C2 *)
      eapply (MT_phase_C entry ctx 33%nat 833 128 regs2 mem0 mem2 xa0 xa2 lg h1 (map snd save_list ++ [8])
                eq_refl eq_refl Hr2 Hz128 Hal Hfar Hfc ltac:(lia) (Hrd 128 Hz128)
                (HS_app _ _ _ (HS_save (width := width) (Hw := Hw) 128 ltac:(tauto)) (single_ne 8 128 Hz8 ltac:(lia)))
                U2 Hc2 Hxc2).
      rewrite <- EC2, <- EX2.
      (* C3 *)
      eapply (MT_phase_C entry ctx 35%nat 834 132 regs3 mem0 mem3 xa0 xa3 lg h1 ((map snd save_list ++ [8]) ++ [128])
                eq_refl eq_refl Hr3 Hz132 Hal Hfar Hfc ltac:(lia) (Hrd 132 Hz132)
                (HS_app _ _ _ (HS_app _ _ _ (HS_save (width := width) (Hw := Hw) 132 ltac:(tauto)) (single_ne 8 132 Hz8 ltac:(lia)))
                        (single_ne 128 132 Hz128 ltac:(lia)))
                U3 Hc3 Hxc3).
      rewrite <- EC3, <- EX3.
      (* C4 *)
      eapply (MT_phase_C entry ctx 37%nat 835 136 regs4 mem0 mem4 xa0 xa4 lg h1 (((map snd save_list ++ [8]) ++ [128]) ++ [132])
                eq_refl eq_refl Hr4 Hz136 Hal Hfar Hfc ltac:(lia) (Hrd 136 Hz136)
                (HS_app _ _ _ (HS_app _ _ _ (HS_app _ _ _ (HS_save (width := width) (Hw := Hw) 136 ltac:(tauto)) (single_ne 8 136 Hz8 ltac:(lia)))
                        (single_ne 128 136 Hz128 ltac:(lia))) (single_ne 132 136 Hz132 ltac:(lia)))
                U4 Hc4 Hxc4).
      rewrite <- EC4, <- EX4.
      (* D : csrw mscratch, zero *)
      assert (Hrng5: 0 <= Zmod.unsigned (getReg regs5 0) < 2 ^ width)
        by (pose proof (bits.unsigned_range (getReg regs5 0)) as R; apply R; lia).
      eapply (MT_csrrw (Hw := Hw) (adv entry 39) regs5 mem5 xa5 lg h1 0 0 832 P fetchD eq_refl eq_refl).
      { intros Hok. split; [exact (hw_ok_hs_mscratch h1 (regToZ_unsigned (getReg regs5 0)) (proj1 Hok) Hrng5) | exact (proj2 Hok)]. }
      cbn [Z.eqb negb Pos.eqb]. cbv iota.
      change (csr_set h1 (lookupCSR 832) (regToZ_unsigned (getReg regs5 0))) with h2.
      (* E : lw sp, 140(sp) *)
      eapply (MT_lw (adv entry 40) regs5 mem5 xa5 lg h2 2 2 140 ksp P fetchE).
      { rewrite Hr5. apply (gate_machine (Hw := Hw)); [|mprv0]. exact (Hal 140 Hz140). }
      { rewrite Hr5. exact Hksp5. }
      (* F : jal ra, kernel_trap *)
      eapply (MT_jal (adv entry 41) regs6 mem5 xa5 lg h2 1 jal_imm P fetchF Hjal).
      exact Hnext.
  Qed.

  (** Le stub de sortie avec liaison [csrw mscratch, a0 ; csrr sp, mscratch], forme « introduction ». *)
  Theorem trap_exit_a0_RT (ex ctx: word) (regs0: Registers) (mem0: Mem) (xa0: XAddrs) (lg: list LogItem) (h0: HW) z128 z8 z0 :
    Zmod.unsigned ctx mod 4 = 0 -> Zmod.unsigned ctx + 144 <= 2 ^ 32 ->
    getReg regs0 10 = ctx ->
    CodeAt mem0 ex exit_prog_a0 -> XAt xa0 ex 39 ->
    Memory.load_Z mem0 (slot ctx 128) 4 = Some z128 ->
    Memory.load_Z mem0 (slot ctx 8) 4 = Some z8 ->
    Memory.load_Z mem0 (slot ctx 0) 4 = Some z0 -> SnipZ z0 -> Snips mem0 xa0 -> Zmod.unsigned ex mod 4 = 0 ->
    (forall r, In r save_regs -> exists z, Memory.load_Z mem0 (slot ctx (4 * r)) 4 = Some z) ->
    exists regs' h',
      h' = hs_pmp (hs_mscratch (hs_mepc (hs_mscratch h0 (Zmod.unsigned ctx)) (Z.land z128 (-4))) (Zmod.unsigned ctx))
             (cfg_of_snip z0) /\
      getReg regs' 2 = int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z8) /\
      (forall r z, In r save_regs -> Memory.load_Z mem0 (slot ctx (4 * r)) 4 = Some z ->
         getReg regs' r = int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) /\
      (forall r, 0 < r < 32 -> exists v, map.get regs' r = Some v) /\
      (forall P, RTs (StRet regs' mem0 xa0 lg h') P -> RTs (St ex regs0 mem0 xa0 lg h0) P).
  Proof.
    intros Hca Hcr Hr0 Hcode Hxa Hz128 Hz8 Hz0 Hz0s Hsn Hexa Hrd.
    unfold exit_prog_a0 in Hcode. cbn [app] in Hcode. cbn [CodeAt] in Hcode.
    destruct Hcode as (Hl1 & Hv1 & Hl2 & Hv2 & Hcode).
    change (XAt xa0 ex 39) with (XAt xa0 ex (2 + 37)) in Hxa.
    apply XAt_add in Hxa as [Hxh Hxa]. cbn [XAt] in Hxh. destruct Hxh as (Hx1 & Hx2 & _).
    set (h1 := hs_mscratch h0 (Zmod.unsigned ctx)).
    set (regs1 := setReg 2 (ZToReg (csr_get h1 (lookupCSR 832))) regs0).
    assert (Hr1: getReg regs1 2 = ctx).
    { unfold regs1. rewrite getReg_setReg_same by lia. exact (ZToReg_unsigned (Hw := Hw) ctx). }
    destruct (trap_exit_RT (Zmod.add (Zmod.add ex 4) 4) ctx regs1 mem0 xa0 lg h1 z128 z8 z0
                Hca Hcr Hr1 Hcode Hxa Hz128 Hz8 Hz0 Hz0s Hsn (adv_aligned (Hw := Hw) 2 ex Hexa) Hrd)
      as ((Hsp & Hregs & Hinit) & HRT).
    eexists _, (hs_pmp (hs_mscratch (hs_mepc h1 (Z.land z128 (-4))) (Zmod.unsigned ctx)) (cfg_of_snip z0)).
    refine (conj eq_refl (conj Hsp (conj Hregs (conj Hinit _)))).
    intros P Hnext s Hs0. pose proof (proj2 (proj1 Hs0)) as Hmprv0. revert s Hs0.
    assert (Hrng: 0 <= Zmod.unsigned ctx < 2 ^ width)
      by (pose proof (bits.unsigned_range ctx) as R; apply R; lia).
    eapply (MT_csrrw (Hw := Hw) ex regs0 mem0 xa0 lg h0 0 10 832 P (conj Hx1 (conj Hl1 Hv1)) eq_refl eq_refl).
    { intros Hok. rewrite Hr0. split; [exact (hw_ok_hs_mscratch h0 (Zmod.unsigned ctx) (proj1 Hok) Hrng) | exact (proj2 Hok)]. }
    rewrite Hr0. cbn [Z.eqb negb Pos.eqb]. cbv iota.
    change (csr_set h0 (lookupCSR 832) (regToZ_unsigned ctx)) with h1.
    eapply (MT_csrr (Hw := Hw) (Zmod.add ex 4) regs0 mem0 xa0 lg h1 2 832 P (conj Hx2 (conj Hl2 Hv2)) eq_refl eq_refl).
    exact (HRT P Hnext).
  Qed.
End KernelMT3.
