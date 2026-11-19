(** * Le pas de la spécification, mot de calcul : [exec_free (run1 RV32IM)]

    [spec_step_compute] : si [pmp_gate] accepte la lecture de l'instruction à [spc s], si [isXAddr4B] et si les quatre octets sont en mémoire (la valeur lue est celle d'un mot [w] de
    [fam_compute]), alors [exec_free (run1 RV32IM) s] rend [ONormal tt s5] ; sur le chemin, l'état [s3] à l'entrée de [execute] ne diffère de [s] que par les métriques et la trace ([same5]),
    [exec_free (execute (decode RV32IM (uint w))) s3 = ONormal tt s4] avec [same5 s3 s4], et [s5] est le résultat de [endCycleNormal] sur [s4] : mêmes registres, mêmes CSR, même mode,
    même mémoire, [pc] = [nextPc] de [s4] et [nextPc] = ce [nextPc] + 4.

    Axiomes : ceux de [SailStepSpec] et de [SailFetchLink] (aucun hors [functional_extensionality_dep]). *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Memory coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.FreeMonad riscv.Utility.Monads riscv.Spec.Decode riscv.Spec.Execute riscv.Spec.Machine riscv.Spec.Primitives.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.Run.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailDecExecA Aizelin.Sail.SailStepSpec Aizelin.Sail.SailFetchLink.
Local Open Scope Z_scope.

Ltac nwfi := repeat first [ exact I | split | intro | match goal with |- context [if ?c then _ else _] => destruct c end ].

Section S.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

  Lemma nwf_leak (i: Instruction) : spec_compute_inst i ->
    nwf (free.bind (LeakageOfInstr.instr_leakage (fun a : Z => free.act (id, GetRegister a) free.ret) i)
                   (fun l => free.ret (option_map (LeakageOfInstr.executeInstr i) l))).
  Proof.
    intros H. destruct i; cbn in H; try contradiction.
    - destruct iInstruction; try contradiction; cbn; nwfi.
    - destruct mInstruction; try contradiction; cbn; nwfi.
  Qed.

  Lemma exec_aprim_fetch (s: MPrivMachine) (addr: W) (v: ZmodDef.bits (8 * Z.of_nat 4)) :
    pmp_gate Fetch (mpcsrs s) (mpmode s) (ld_access Fetch) (regToZ_unsigned addr) 4 = true ->
    isXAddr4B addr (getXAddrs (MetricRiscvMachine.getMachine (mpbase s))) = true ->
    Memory.load_bytes 4 (getMem (MetricRiscvMachine.getMachine (mpbase s))) addr = Some v ->
    exists s2, exec_aprim (addMetricLoads 1, LoadWord Fetch addr) s = ONormal v s2 /\ same5 s s2.
  Proof.
    intros Hg Hx Hl. destruct (exec_fetchw s addr v Hg Hx Hl) as [m1 E].
    cbn in E.
    cbn [exec_free] in E. destruct (exec_aprim (addMetricLoads 1, LoadWord Fetch addr) s) as [r1 s1 | s1 | w] eqn:E1; try discriminate.
    cbn [exec_free] in E. injection E as Hr Hs. subst r1. exists s1. split; [reflexivity|].
    rewrite Hs. unfold same5, sregs, spc, snpc. cbn. repeat split; reflexivity.
  Qed.

  Lemma exec_endcycle (m: free action result unit) (s4: MPrivMachine) :
    m = free.act (addMetricInstructions 1, EndCycleNormal) free.ret ->
    exists s5, exec_free m s4 = ONormal tt s5
      /\ sregs s5 = sregs s4 /\ spc s5 = snpc s4 /\ snpc s5 = Zmod.add (snpc s4) 4
      /\ mpcsrs s5 = mpcsrs s4 /\ mpmode s5 = mpmode s4
      /\ getMem (MetricRiscvMachine.getMachine (mpbase s5)) = getMem (MetricRiscvMachine.getMachine (mpbase s4)).
  Proof.
    intros ->. destruct s4 as [mb c md]; destruct mb as [m mm]; destruct m as [regs pc npc mem xa log tr].
    cbn [exec_free]. unfold exec_aprim, exec_priv. cbn. eexists. split; [reflexivity|].
    unfold sregs, spc, snpc. cbn. repeat split; reflexivity.
  Qed.

  Lemma exec_getpc (m: free action result W) (s: MPrivMachine) :
    m = free.act (id, GetPC) free.ret -> exists s1, exec_free m s = ONormal (spc s) s1 /\ same5 s s1 /\ sregs s1 = sregs s.
  Proof.
    intros ->. destruct s as [mb c md]; destruct mb as [m mm]; destruct m as [regs pc npc mem xa log tr].
    cbn [exec_free]. unfold exec_aprim, exec_priv. cbn. eexists. split; [reflexivity|].
    unfold same5, sregs, spc, snpc. cbn. repeat split; reflexivity.
  Qed.

  Lemma exec_leak (m: free action result unit) (e: option LeakageOfInstr.LeakageEvent) (s: MPrivMachine) :
    m = free.act (id, LeakEvent e) free.ret -> exists s1, exec_free m s = ONormal tt s1 /\ same5 s s1 /\ sregs s1 = sregs s.
  Proof.
    intros ->. destruct s as [mb c md]; destruct mb as [m mm]; destruct m as [regs pc npc mem xa log tr].
    cbn [exec_free]. unfold exec_aprim, exec_priv. cbn. eexists. split; [reflexivity|].
    unfold same5, sregs, spc, snpc. cbn. repeat split; reflexivity.
  Qed.

  Lemma exec_free_fetch (s: MPrivMachine) (addr: W) (v: ZmodDef.bits (8 * Z.of_nat 4)) :
    pmp_gate Fetch (mpcsrs s) (mpmode s) (ld_access Fetch) (regToZ_unsigned addr) 4 = true ->
    isXAddr4B addr (getXAddrs (MetricRiscvMachine.getMachine (mpbase s))) = true ->
    Memory.load_bytes 4 (getMem (MetricRiscvMachine.getMachine (mpbase s))) addr = Some v ->
    forall m: free action result (ZmodDef.bits (8 * Z.of_nat 4)), m = loadWord Fetch addr ->
    exists s2, exec_free m s = ONormal v s2 /\ same5 s s2 /\ sregs s2 = sregs s.
  Proof.
    intros Hg Hx Hl m ->. destruct (exec_fetchw s addr v Hg Hx Hl) as [m1 E]. eexists. split; [exact E|].
    unfold same5, sregs, spc, snpc. cbn. repeat split; reflexivity.
  Qed.

  Lemma nwf_leak2 (i: Instruction) : spec_compute_inst i -> nwfr (LeakageOfInstr.leakage_of_instr getRegister i).
  Proof.
    intros H. destruct i; cbn in H; try contradiction.
    - destruct iInstruction; try contradiction; cbn; nwfi.
    - destruct mInstruction; try contradiction; cbn; nwfi.
  Qed.

  Lemma spec_step_gen (s: MPrivMachine) (w: mword 32) :
    nwfr (LeakageOfInstr.leakage_of_instr getRegister (decode RV32IM (uint w))) ->
    (forall s3: MPrivMachine, exists s4, exec_free (Execute.execute (decode RV32IM (uint w))) s3 = ONormal tt s4 /\ same5 s3 s4) ->
    pmp_gate Fetch (mpcsrs s) (mpmode s) (ld_access Fetch) (regToZ_unsigned (spc s)) 4 = true ->
    isXAddr4B (spc s) (getXAddrs (MetricRiscvMachine.getMachine (mpbase s))) = true ->
    Memory.load_Z (width := 32) (getMem (MetricRiscvMachine.getMachine (mpbase s))) (spc s) 4 = Some (uint w) ->
    exists s3 s4 s5, same5 s s3 /\ sregs s3 = sregs s /\ exec_free (Execute.execute (decode RV32IM (uint w))) s3 = ONormal tt s4 /\ same5 s3 s4 /\
      exec_free (run1 RV32IM) s = ONormal tt s5 /\ sregs s5 = sregs s4 /\ spc s5 = snpc s4 /\ snpc s5 = Zmod.add (snpc s4) 4 /\
      mpcsrs s5 = mpcsrs s4 /\ mpmode s5 = mpmode s4 /\
      getMem (MetricRiscvMachine.getMachine (mpbase s5)) = getMem (MetricRiscvMachine.getMachine (mpbase s4)).
  Proof.
    intros Hleak Hex Hg Hx Hl.
    pose proof (uint_range32 w) as Rw.
    set (v := Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) (uint w) : ZmodDef.bits (8 * Z.of_nat 4)).
    assert (Hv: Zmod.unsigned v = uint w).
    { unfold v. rewrite Zmod.unsigned_of_Z. change (2 ^ (8 * Z.of_nat 4)) with 4294967296. apply Z.mod_small. change (2 ^ 32) with 4294967296 in Rw. lia. }
    assert (Hlb: Memory.load_bytes 4 (getMem (MetricRiscvMachine.getMachine (mpbase s))) (spc s) = Some v) by (unfold v; cbv beta; rewrite Hl; reflexivity).
    unfold run1. cbn [bind Return]. unfold Monads.Bind.
    rewrite exec_free_bind.
    match goal with |- context [match exec_free ?m s with _ => _ end] => destruct (exec_getpc m s eq_refl) as (s1 & E1 & S1 & G1); rewrite E1 end.
    rewrite exec_free_bind.
    match goal with |- context [match exec_free ?m s1 with _ => _ end] => destruct (exec_leak m (Some (LeakageOfInstr.fetchInstr (spc s))) s1 eq_refl) as (s1b & E1b & S1b & G1b); rewrite E1b end.
    rewrite exec_free_bind.
    destruct (same5_trans _ _ _ S1 S1b) as (A1 & A2 & A3 & A4 & A5 & A6).
    match goal with |- context [match exec_free ?m s1b with _ => _ end] =>
      destruct (exec_free_fetch s1b (spc s) v ltac:(rewrite A3, A4; exact Hg) ltac:(rewrite A6; exact Hx) ltac:(rewrite A5; exact Hlb) m eq_refl) as (s2 & E2 & S2 & G2); assert (E2': exec_free m s1b = ONormal v s2) by exact E2; rewrite E2' end.
    match goal with |- context [decode RV32IM (@Zmod.unsigned ?mm ?x)] => assert (HvX: @Zmod.unsigned mm x = uint w) by exact Hv; rewrite HvX end.
    rewrite exec_free_bind.
    match goal with |- context [match exec_free ?m s2 with _ => _ end] =>
      destruct (nwfr_exec_ok m s2 ltac:(exact Hleak)) as (lk & s2b & E3 & S3 & G3); rewrite E3 end.
    cbv beta. rewrite exec_free_bind.
    match goal with |- context [match exec_free ?m s2b with _ => _ end] =>
      destruct (exec_leak m lk s2b eq_refl) as (s3 & E4 & S4 & G4); rewrite E4 end.
    cbv beta. rewrite exec_free_bind.
    match goal with |- context [match exec_free ?m s3 with _ => _ end] =>
      destruct (Hex s3) as (s4 & E5 & S5); assert (E5': exec_free m s3 = ONormal tt s4) by exact E5; rewrite E5' end.
    cbv beta.
    match goal with |- context [exec_free ?m s4] =>
      destruct (exec_endcycle m s4 eq_refl) as (s5 & E6 & R1 & R2 & R3 & R4 & R5 & R6); rewrite E6 end.
    exists s3, s4, s5.
    refine (conj _ (conj _ (conj _ (conj S5 (conj eq_refl (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 R6)))))))))).
    - exact (same5_trans _ _ _ S1 (same5_trans _ _ _ S1b (same5_trans _ _ _ S2 (same5_trans _ _ _ S3 S4)))).
    - rewrite G4, G3, G2, G1b. exact G1.
    - exact E5.
  Qed.

  Lemma spec_step_gen2 (s: MPrivMachine) (w: mword 32) :
    nwfr (LeakageOfInstr.leakage_of_instr getRegister (decode RV32IM (uint w))) ->
    (forall s3: MPrivMachine, same5 s s3 -> sregs s3 = sregs s -> exists s4, exec_free (Execute.execute (decode RV32IM (uint w))) s3 = ONormal tt s4) ->
    pmp_gate Fetch (mpcsrs s) (mpmode s) (ld_access Fetch) (regToZ_unsigned (spc s)) 4 = true ->
    isXAddr4B (spc s) (getXAddrs (MetricRiscvMachine.getMachine (mpbase s))) = true ->
    Memory.load_Z (width := 32) (getMem (MetricRiscvMachine.getMachine (mpbase s))) (spc s) 4 = Some (uint w) ->
    exists s3 s4 s5, same5 s s3 /\ sregs s3 = sregs s /\ exec_free (Execute.execute (decode RV32IM (uint w))) s3 = ONormal tt s4 /\
      exec_free (run1 RV32IM) s = ONormal tt s5 /\ sregs s5 = sregs s4 /\ spc s5 = snpc s4 /\ snpc s5 = Zmod.add (snpc s4) 4 /\
      mpcsrs s5 = mpcsrs s4 /\ mpmode s5 = mpmode s4 /\
      getMem (MetricRiscvMachine.getMachine (mpbase s5)) = getMem (MetricRiscvMachine.getMachine (mpbase s4)).
  Proof.
    intros Hleak Hex Hg Hx Hl.
    pose proof (uint_range32 w) as Rw.
    set (v := Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) (uint w) : ZmodDef.bits (8 * Z.of_nat 4)).
    assert (Hv: Zmod.unsigned v = uint w).
    { unfold v. rewrite Zmod.unsigned_of_Z. change (2 ^ (8 * Z.of_nat 4)) with 4294967296. apply Z.mod_small. change (2 ^ 32) with 4294967296 in Rw. lia. }
    assert (Hlb: Memory.load_bytes 4 (getMem (MetricRiscvMachine.getMachine (mpbase s))) (spc s) = Some v) by (unfold v; cbv beta; rewrite Hl; reflexivity).
    unfold run1. cbn [bind Return]. unfold Monads.Bind.
    rewrite exec_free_bind.
    match goal with |- context [match exec_free ?m s with _ => _ end] => destruct (exec_getpc m s eq_refl) as (s1 & E1 & S1 & G1); rewrite E1 end.
    rewrite exec_free_bind.
    match goal with |- context [match exec_free ?m s1 with _ => _ end] => destruct (exec_leak m (Some (LeakageOfInstr.fetchInstr (spc s))) s1 eq_refl) as (s1b & E1b & S1b & G1b); rewrite E1b end.
    rewrite exec_free_bind.
    destruct (same5_trans _ _ _ S1 S1b) as (A1 & A2 & A3 & A4 & A5 & A6).
    match goal with |- context [match exec_free ?m s1b with _ => _ end] =>
      destruct (exec_free_fetch s1b (spc s) v ltac:(rewrite A3, A4; exact Hg) ltac:(rewrite A6; exact Hx) ltac:(rewrite A5; exact Hlb) m eq_refl) as (s2 & E2 & S2 & G2); assert (E2': exec_free m s1b = ONormal v s2) by exact E2; rewrite E2' end.
    match goal with |- context [decode RV32IM (@Zmod.unsigned ?mm ?x)] => assert (HvX: @Zmod.unsigned mm x = uint w) by exact Hv; rewrite HvX end.
    rewrite exec_free_bind.
    match goal with |- context [match exec_free ?m s2 with _ => _ end] =>
      destruct (nwfr_exec_ok m s2 ltac:(exact Hleak)) as (lk & s2b & E3 & S3 & G3); rewrite E3 end.
    cbv beta. rewrite exec_free_bind.
    match goal with |- context [match exec_free ?m s2b with _ => _ end] =>
      destruct (exec_leak m lk s2b eq_refl) as (s3 & E4 & S4 & G4); rewrite E4 end.
    cbv beta. rewrite exec_free_bind.
    match goal with |- context [match exec_free ?m s3 with _ => _ end] =>
      assert (SS3: same5 s s3) by exact (same5_trans _ _ _ S1 (same5_trans _ _ _ S1b (same5_trans _ _ _ S2 (same5_trans _ _ _ S3 S4))));
      assert (GG3: sregs s3 = sregs s) by (rewrite G4, G3, G2, G1b; exact G1);
      destruct (Hex s3 SS3 GG3) as (s4 & E5); assert (E5': exec_free m s3 = ONormal tt s4) by exact E5; rewrite E5' end.
    cbv beta.
    match goal with |- context [exec_free ?m s4] =>
      destruct (exec_endcycle m s4 eq_refl) as (s5 & E6 & R1 & R2 & R3 & R4 & R5 & R6); rewrite E6 end.
    exists s3, s4, s5.
    refine (conj _ (conj _ (conj _ (conj eq_refl (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 R6))))))))).
    - exact (same5_trans _ _ _ S1 (same5_trans _ _ _ S1b (same5_trans _ _ _ S2 (same5_trans _ _ _ S3 S4)))).
    - rewrite G4, G3, G2, G1b. exact G1.
    - exact E5.
  Qed.

  Lemma spec_step_gen_early (s: MPrivMachine) (w: mword 32) :
    nwfr (LeakageOfInstr.leakage_of_instr getRegister (decode RV32IM (uint w))) ->
    (forall s3: MPrivMachine, same5 s s3 -> sregs s3 = sregs s -> exists s4, exec_free (Execute.execute (decode RV32IM (uint w))) s3 = OEarly s4) ->
    pmp_gate Fetch (mpcsrs s) (mpmode s) (ld_access Fetch) (regToZ_unsigned (spc s)) 4 = true ->
    isXAddr4B (spc s) (getXAddrs (MetricRiscvMachine.getMachine (mpbase s))) = true ->
    Memory.load_Z (width := 32) (getMem (MetricRiscvMachine.getMachine (mpbase s))) (spc s) 4 = Some (uint w) ->
    exists s3 s4, same5 s s3 /\ sregs s3 = sregs s /\ exec_free (Execute.execute (decode RV32IM (uint w))) s3 = OEarly s4 /\
      exec_free (run1 RV32IM) s = OEarly s4.
  Proof.
    intros Hleak Hex Hg Hx Hl.
    pose proof (uint_range32 w) as Rw.
    set (v := Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) (uint w) : ZmodDef.bits (8 * Z.of_nat 4)).
    assert (Hv: Zmod.unsigned v = uint w).
    { unfold v. rewrite Zmod.unsigned_of_Z. change (2 ^ (8 * Z.of_nat 4)) with 4294967296. apply Z.mod_small. change (2 ^ 32) with 4294967296 in Rw. lia. }
    assert (Hlb: Memory.load_bytes 4 (getMem (MetricRiscvMachine.getMachine (mpbase s))) (spc s) = Some v) by (unfold v; cbv beta; rewrite Hl; reflexivity).
    unfold run1. cbn [bind Return]. unfold Monads.Bind.
    rewrite exec_free_bind.
    match goal with |- context [match exec_free ?m s with _ => _ end] => destruct (exec_getpc m s eq_refl) as (s1 & E1 & S1 & G1); rewrite E1 end.
    rewrite exec_free_bind.
    match goal with |- context [match exec_free ?m s1 with _ => _ end] => destruct (exec_leak m (Some (LeakageOfInstr.fetchInstr (spc s))) s1 eq_refl) as (s1b & E1b & S1b & G1b); rewrite E1b end.
    rewrite exec_free_bind.
    destruct (same5_trans _ _ _ S1 S1b) as (A1 & A2 & A3 & A4 & A5 & A6).
    match goal with |- context [match exec_free ?m s1b with _ => _ end] =>
      destruct (exec_free_fetch s1b (spc s) v ltac:(rewrite A3, A4; exact Hg) ltac:(rewrite A6; exact Hx) ltac:(rewrite A5; exact Hlb) m eq_refl) as (s2 & E2 & S2 & G2); assert (E2': exec_free m s1b = ONormal v s2) by exact E2; rewrite E2' end.
    match goal with |- context [decode RV32IM (@Zmod.unsigned ?mm ?x)] => assert (HvX: @Zmod.unsigned mm x = uint w) by exact Hv; rewrite HvX end.
    rewrite exec_free_bind.
    match goal with |- context [match exec_free ?m s2 with _ => _ end] =>
      destruct (nwfr_exec_ok m s2 ltac:(exact Hleak)) as (lk & s2b & E3 & S3 & G3); rewrite E3 end.
    cbv beta. rewrite exec_free_bind.
    match goal with |- context [match exec_free ?m s2b with _ => _ end] =>
      destruct (exec_leak m lk s2b eq_refl) as (s3 & E4 & S4 & G4); rewrite E4 end.
    cbv beta. rewrite exec_free_bind.
    match goal with |- context [match exec_free ?m s3 with _ => _ end] =>
      assert (SS3: same5 s s3) by exact (same5_trans _ _ _ S1 (same5_trans _ _ _ S1b (same5_trans _ _ _ S2 (same5_trans _ _ _ S3 S4))));
      assert (GG3: sregs s3 = sregs s) by (rewrite G4, G3, G2, G1b; exact G1);
      destruct (Hex s3 SS3 GG3) as (s4 & E5); assert (E5': exec_free m s3 = OEarly s4) by exact E5; rewrite E5' end.
    cbv beta.
    exists s3, s4.
    refine (conj _ (conj _ (conj _ eq_refl))).
    - exact (same5_trans _ _ _ S1 (same5_trans _ _ _ S1b (same5_trans _ _ _ S2 (same5_trans _ _ _ S3 S4)))).
    - rewrite G4, G3, G2, G1b. exact G1.
    - exact E5.
  Qed.

  Lemma spec_step_compute (s: MPrivMachine) (w: mword 32) :
    fam_compute w ->
    pmp_gate Fetch (mpcsrs s) (mpmode s) (ld_access Fetch) (regToZ_unsigned (spc s)) 4 = true ->
    isXAddr4B (spc s) (getXAddrs (MetricRiscvMachine.getMachine (mpbase s))) = true ->
    Memory.load_Z (width := 32) (getMem (MetricRiscvMachine.getMachine (mpbase s))) (spc s) 4 = Some (uint w) ->
    exists s3 s4 s5, same5 s s3 /\ sregs s3 = sregs s /\ exec_free (Execute.execute (decode RV32IM (uint w))) s3 = ONormal tt s4 /\ same5 s3 s4 /\
      exec_free (run1 RV32IM) s = ONormal tt s5 /\ sregs s5 = sregs s4 /\ spc s5 = snpc s4 /\ snpc s5 = Zmod.add (snpc s4) 4 /\
      mpcsrs s5 = mpcsrs s4 /\ mpmode s5 = mpmode s4 /\
      getMem (MetricRiscvMachine.getMachine (mpbase s5)) = getMem (MetricRiscvMachine.getMachine (mpbase s4)).
  Proof.
    intros Hw Hg Hx Hl. pose proof (fam_compute_spec w Hw) as Hi.
    refine (spec_step_gen s w (nwf_leak2 _ Hi) _ Hg Hx Hl).
    intros s3. destruct (nwf_exec_ok (Execute.execute (decode RV32IM (uint w))) s3 (nwf_compute_inst _ Hi)) as ([] & s4 & E & S).
    exists s4. split; [exact E | exact S].
  Qed.
End S.
