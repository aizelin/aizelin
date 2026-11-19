(** * Cadre côté spécification : une instruction de calcul ne touche ni [pc], ni [nextPc], ni les CSR, ni la mémoire

    [nwf m] : les seules actions de [m] (monade libre de la spécification) sont [GetRegister], [SetRegister], [GetPC] et [LeakEvent].  [exec_free_nwf] : si [nwf m] et
    [exec_free m s = ONormal r s'], alors [pc], [nextPc], [mpcsrs], [mpmode] et la mémoire de [s'] sont ceux de [s].  [spec_compute_frame] : pour tout mot
    de [fam_compute], l'exécution par la spécification de l'instruction décodée conserve ces cinq composants.

    Sert à [SailStepA] : le [nextPc] de la spécification avant [execute] est celui que lit [endCycleNormal] après.

    Axiomes : ceux de [fam_compute_spec] (aucun hors [functional_extensionality_dep]). *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.FreeMonad riscv.Utility.Monads riscv.Spec.Decode riscv.Spec.Execute riscv.Spec.Machine riscv.Spec.Primitives.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging riscv.Platform.MetricMaterializeRiscvProgram.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailDecExecA.
Import Defs.
Local Open Scope Z_scope.

Definition reg_prim (p: riscv_primitive) : Prop :=
  match p with GetRegister _ | SetRegister _ _ | GetPC | LeakEvent _ => True | _ => False end.

Fixpoint nwf {T} (m: free action result T) : Prop :=
  match m with
  | free.ret _ => True
  | free.act a k => reg_prim (snd a) /\ forall r, nwf (k r)
  end.

Section S.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

Definition reg_prim_r (p: riscv_primitive) : Prop :=
  match p with GetRegister _ | GetPC | LeakEvent _ => True | _ => False end.

Fixpoint nwfr {T} (m: free action result T) : Prop :=
  match m with
  | free.ret _ => True
  | free.act a k => reg_prim_r (snd a) /\ forall r, nwfr (k r)
  end.

Definition same5 (s s': MPrivMachine) : Prop :=
  spc s' = spc s /\ snpc s' = snpc s /\ mpcsrs s' = mpcsrs s /\ mpmode s' = mpmode s
  /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase s))
  /\ getXAddrs (MetricRiscvMachine.getMachine (mpbase s')) = getXAddrs (MetricRiscvMachine.getMachine (mpbase s)).

Lemma same5_refl s : same5 s s.
Proof. repeat split; reflexivity. Qed.

Lemma same5_trans s1 s2 s3 : same5 s1 s2 -> same5 s2 s3 -> same5 s1 s3.
Proof.
  intros (A1 & A2 & A3 & A4 & A5 & A6) (B1 & B2 & B3 & B4 & B5 & B6). unfold same5.
  repeat split; [rewrite B1; exact A1 | rewrite B2; exact A2 | rewrite B3; exact A3 | rewrite B4; exact A4 | rewrite B5; exact A5 | rewrite B6; exact A6].
Qed.

Lemma exec_aprim_reg (a: action) (s: MPrivMachine) r s' :
  reg_prim (snd a) -> exec_aprim a s = ONormal r s' -> same5 s s'.
Proof.
  destruct a as [f p]. cbn [snd]. destruct p; cbn [reg_prim]; try contradiction; intros _ H;
    destruct s as [mb c md]; destruct mb as [m mm]; destruct m as [regs pc npc mem xa log tr];
    unfold exec_aprim, exec_priv in H; cbn in H; injection H as _ <-; unfold same5, spc, snpc; cbn; repeat split; reflexivity.
Qed.

Lemma exec_free_nwf {T} (m: free action result T) (s: MPrivMachine) r s' :
  nwf m -> exec_free m s = ONormal r s' -> same5 s s'.
Proof.
  revert s. induction m as [a k IH | x]; intros s Hn H.
  - cbn [exec_free nwf] in *. destruct Hn as [Hp Hk]. destruct (exec_aprim a s) as [r1 s1 | s1 | w] eqn:E; try discriminate.
    exact (same5_trans _ _ _ (exec_aprim_reg a s r1 s1 Hp E) (IH _ _ (Hk r1) H)).
  - cbn [exec_free] in H. injection H as _ <-. apply same5_refl.
Qed.

Ltac nwfi := repeat first [ exact I | split | intro | match goal with |- context [if ?c then _ else _] => destruct c end ].

Lemma exec_free_bind {T U} (m: free action result T) (f: T -> free action result U) (s: MPrivMachine) :
  exec_free (free.bind m f) s =
    match exec_free m s with
    | ONormal a s1 => exec_free (f a) s1
    | OEarly s1 => OEarly s1
    | OStuck w => OStuck w
    end.
Proof.
  revert s. induction m as [a k IH | x]; intros s.
  - cbn [free.bind exec_free]. destruct (exec_aprim a s) as [r s1 | s1 | w]; [apply IH | reflexivity | reflexivity].
  - reflexivity.
Qed.

Lemma nwf_bind {T U} (m: free action result T) (f: T -> free action result U) :
  nwf m -> (forall a, nwf (f a)) -> nwf (free.bind m f).
Proof.
  induction m as [a k IH | x]; intros Hm Hf.
  - cbn [free.bind nwf] in *. destruct Hm as [Hp Hk]. split; [exact Hp | intros r; apply IH; [apply Hk | exact Hf]].
  - cbn [free.bind]. apply Hf.
Qed.

Lemma exec_aprim_reg_ok (a: action) (s: MPrivMachine) :
  reg_prim (snd a) -> exists r s', exec_aprim a s = ONormal r s' /\ same5 s s'.
Proof.
  destruct a as [f p]. cbn [snd]. destruct p; cbn [reg_prim]; try contradiction; intros _;
    destruct s as [mb c md]; destruct mb as [m mm]; destruct m as [regs pc npc mem xa log tr];
    unfold exec_aprim, exec_priv; cbn; eexists; eexists; split; try reflexivity; unfold same5, spc, snpc; cbn; repeat split; reflexivity.
Qed.

Lemma nwf_exec_ok {T} (m: free action result T) (s: MPrivMachine) :
  nwf m -> exists r s', exec_free m s = ONormal r s' /\ same5 s s'.
Proof.
  revert s. induction m as [a k IH | x]; intros s Hn.
  - cbn [nwf] in Hn. destruct Hn as [Hp Hk]. destruct (exec_aprim_reg_ok a s Hp) as (r1 & s1 & E1 & S1).
    destruct (IH r1 s1 (Hk r1)) as (r & s2 & E2 & S2). exists r, s2. split; [|exact (same5_trans _ _ _ S1 S2)].
    cbn [exec_free]. rewrite E1. exact E2.
  - exists x, s. split; [reflexivity | apply same5_refl].
Qed.

  Lemma exec_aprim_reg_ok_r (a: action) (s: MPrivMachine) :
    reg_prim_r (snd a) -> exists r s', exec_aprim a s = ONormal r s' /\ same5 s s' /\ sregs s' = sregs s.
  Proof.
    destruct a as [f p]. cbn [snd]. destruct p; cbn [reg_prim_r]; try contradiction; intros _;
      destruct s as [mb c md]; destruct mb as [m mm]; destruct m as [regs pc npc mem xa log tr];
      unfold exec_aprim, exec_priv; cbn; eexists; eexists; split; try reflexivity; unfold same5, sregs, spc, snpc; cbn; repeat split; reflexivity.
  Qed.

  Lemma nwfr_exec_ok {T} (m: free action result T) (s: MPrivMachine) :
    nwfr m -> exists r s', exec_free m s = ONormal r s' /\ same5 s s' /\ sregs s' = sregs s.
  Proof.
    revert s. induction m as [a k IH | x]; intros s Hn.
    - cbn [nwfr] in Hn. destruct Hn as [Hp Hk]. destruct (exec_aprim_reg_ok_r a s Hp) as (r1 & s1 & E1 & S1 & G1).
      destruct (IH r1 s1 (Hk r1)) as (r & s2 & E2 & S2 & G2). exists r, s2. split; [|split; [exact (same5_trans _ _ _ S1 S2) | rewrite G2; exact G1]].
      cbn [exec_free]. rewrite E1. exact E2.
    - exists x, s. split; [reflexivity | split; [apply same5_refl | reflexivity]].
  Qed.

Lemma nwf_compute_inst (i: Instruction) : spec_compute_inst i -> nwf (Execute.execute i).
Proof.
  intros H. destruct i; cbn in H; try contradiction.
  - destruct iInstruction; try contradiction; cbn; nwfi.
  - destruct mInstruction; try contradiction; cbn; nwfi.
Qed.

Lemma spec_compute_frame (w: mword 32) (s s': MPrivMachine) :
  fam_compute w -> exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s' -> same5 s s'.
Proof.
  intros Hw E. exact (exec_free_nwf _ s tt s' (nwf_compute_inst _ (fam_compute_spec w Hw)) E).
Qed.

End S.
