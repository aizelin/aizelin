(** * J4.3 : une suite de [lw rd, o(base)] depuis une zone de contexte (la restauration de [trap_exit]).

    La mémoire ne change pas ; seuls les registres [rd] changent.  Récurrence sur la liste. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import riscv.Utility.Encode.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import processor.PrivPlatform.
Require Import processor.KernelMem.
Require Import processor.KernelTrip.
Require Import processor.KernelSaves.

Local Open Scope Z_scope.

Section KernelLoads.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem} {Registers: map.map Register word}.
  Context {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.

  Lemma getReg_setReg_same' (regs: Registers) r v : 0 < r < 32 -> getReg (setReg r v regs) r = v.
  Proof.
    intros H.
    assert (E1: (0 <? r) = true) by (apply Z.ltb_lt; lia).
    assert (E2: (r <? 32) = true) by (apply Z.ltb_lt; lia).
    cbv [getReg setReg]. rewrite E1, E2. cbn [andb].
    rewrite map.get_put_same. reflexivity.
  Qed.

  Lemma getReg_setReg_diff' (regs: Registers) r r' v : r <> r' -> getReg (setReg r v regs) r' = getReg regs r'.
  Proof.
    intros H. cbv [getReg setReg].
    destruct (((0 <? r) && (r <? 32))%bool) eqn:E; [|reflexivity].
    destruct (((0 <? r') && (r' <? 32))%bool) eqn:E'; [|reflexivity].
    rewrite map.get_put_diff by (intros ->; exact (H eq_refl)). reflexivity.
  Qed.

  Lemma Trip_loads base ctx (Zs: Z -> Prop) :
    forall (L: list (Z * Z)) pc regs mem xa h,
    getReg regs base = ctx ->
    NoDup (map fst L) ->
    (forall p, In p L -> 0 < fst p < 32 /\ fst p <> base) ->
    (forall p, In p L -> Zs (snd p)) ->
    (forall o, Zs o -> Zmod.unsigned (slot ctx o) mod 4 = 0) ->
    (forall p, In p L -> exists z, Memory.load_Z mem (slot ctx (snd p)) 4 = Some z) ->
    CodeAt mem pc (map (fun p => IInstruction (Lw (fst p) base (snd p))) L) ->
    XAt xa pc (length L) ->
    exists regs',
      Trip (length L) (St pc regs mem xa h) (St (adv pc (length L)) regs' mem xa h) /\
      getReg regs' base = ctx /\
      (forall r, (forall p, In p L -> fst p <> r) -> getReg regs' r = getReg regs r) /\
      (forall r o z, In (r, o) L -> Memory.load_Z mem (slot ctx o) 4 = Some z ->
         getReg regs' r = int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)).
  Proof.
    induction L as [|[r o] L IH]; intros pc regs mem xa h Hb Hnd Hr Hsub Hal Hrd Hcode Hxa.
    - exists regs. split; [|split; [exact Hb|split; [intros; reflexivity|intros r o z []]]].
      intros s Post HP Hs H. exists s. split; [exact Hs|exact H].
    - cbn [map length fst snd CodeAt] in *.
      destruct Hcode as (Hl & Hv & Hcode'). destruct Hxa as (Hx & Hxa').
      apply NoDup_cons_iff in Hnd as [Hnotin Hnd'].
      destruct (Hrd (r, o) (or_introl eq_refl)) as [z0 Hz0]. cbn [snd] in Hz0.
      assert (Hrr: 0 < r < 32 /\ r <> base) by (apply (Hr (r, o)); left; reflexivity).
      assert (Hoz: Zs o) by (apply (Hsub (r, o)); left; reflexivity).
      assert (Haddr: Utility.add (getReg regs base) (ZToReg o) = slot ctx o) by (rewrite Hb; reflexivity).
      assert (Tlw: Trip 1 (St pc regs mem xa h)
                     (St (Zmod.add pc 4) (setReg r (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z0)) regs) mem xa h)).
      { pose proof (Trip_lw (Hw := Hw) pc regs mem xa h r base o z0 (conj Hx (conj Hl Hv))) as T.
        rewrite Haddr in T. apply T; [apply Hal; exact Hoz|exact Hz0]. }
      set (regs1 := setReg r (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z0)) regs).
      assert (Hb1: getReg regs1 base = ctx)
        by (subst regs1; rewrite getReg_setReg_diff' by (exact (proj2 Hrr)); exact Hb).
      destruct (IH (Zmod.add pc 4) regs1 mem xa h Hb1 Hnd'
                  (fun p Hp => Hr p (or_intror Hp)) (fun p Hp => Hsub p (or_intror Hp)) Hal
                  (fun p Hp => Hrd p (or_intror Hp)) Hcode' Hxa')
        as (regs2 & T2 & Hb2 & Hother & Hval).
      exists regs2. split; [|split; [exact Hb2|split]].
      + exact (Trip_seq _ _ _ _ _ Tlw T2).
      + intros r' Hne. rewrite (Hother r'); [|intros p Hp; apply Hne; right; exact Hp].
        subst regs1. apply getReg_setReg_diff'. apply (Hne (r, o)). left. reflexivity.
      + intros r' o' z [Heq|Hin] Hz.
        * injection Heq as <- <-. rewrite (Hother r).
          -- subst regs1. rewrite getReg_setReg_same' by exact (proj1 Hrr).
             rewrite Hz0 in Hz. injection Hz as <-. reflexivity.
          -- intros p Hp. intros E. apply Hnotin. apply in_map_iff. exists p. split; [exact E|exact Hp].
        * exact (Hval r' o' z Hin Hz).
  Qed.
End KernelLoads.
