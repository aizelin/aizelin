(** * Cadre côté spécification pour les chargements : [pc], [nextPc], CSR, mode et mémoire inchangés

    [nwfm m] : les seules actions de [m] sont [GetRegister], [SetRegister], [GetPC], [LeakEvent] et les chargements ([LoadByte], [LoadHalf], [LoadWord], [LoadDouble]).
    [exec_free_nwfm] : si [nwfm m] et [exec_free m s = ONormal r s'], alors [pc], [nextPc], [mpcsrs], [mpmode], la mémoire et les adresses exécutables de [s'] sont celles de [s]
    (un chargement qui réussit ne change pas la machine ; un chargement refusé par la PMP rend [OEarly], pas [ONormal]).
    [nwfm_lw] : c'est le cas de l'exécution de [Lw] ; [nwfr_leak_lw] : la fuite de [Lw] ne lit que des registres.

    Axiomes : aucun hors [functional_extensionality_dep]. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.FreeMonad riscv.Utility.Monads riscv.Spec.Decode riscv.Spec.Execute riscv.Spec.Machine riscv.Spec.Primitives.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.Memory.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailStepSpec.
Local Open Scope Z_scope.

Ltac nwfi := repeat first [ exact I | split | intro | match goal with |- context [if ?c then _ else _] => destruct c end ].

Definition reg_prim_m (p: riscv_primitive) : Prop :=
  match p with
  | GetRegister _ | SetRegister _ _ | GetPC | LeakEvent _ | LoadByte _ _ | LoadHalf _ _ | LoadWord _ _ | LoadDouble _ _ => True
  | _ => False
  end.

Fixpoint nwfm {T} (m: free action result T) : Prop :=
  match m with
  | free.ret _ => True
  | free.act a k => reg_prim_m (snd a) /\ forall r, nwfm (k r)
  end.

Section S.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

  Definition samem (s s': MPrivMachine) : Prop :=
    same5 s s'.

  Lemma exec_aprim_m (a: action) (s: MPrivMachine) r s' :
    reg_prim_m (snd a) -> exec_aprim a s = ONormal r s' -> same5 s s'.
  Proof.
    destruct a as [f p]. cbn [snd]. destruct p; cbn [reg_prim_m]; try contradiction; intros _ H;
      destruct s as [mb c md]; destruct mb as [m mm]; destruct m as [regs pc npc mem xa log tr];
      unfold exec_aprim, exec_priv in H; cbn in H.
    all: try (injection H as _ <-; unfold same5, spc, snpc; cbn; repeat split; reflexivity).
    all: (destruct s0; unfold lift, exec_load in H; cbn in H;
      repeat (match goal with
        | H0: context [if ?c then _ else _] |- _ => destruct c eqn:?; cbn in H0; try discriminate H0
        | H0: context [match Memory.load_Z ?m ?a ?n with _ => _ end] |- _ => destruct (Memory.load_Z m a n) eqn:?; cbn in H0; try discriminate H0
        end);
      injection H as _ <-; unfold same5, spc, snpc; cbn; repeat split; reflexivity).
  Qed.

  Lemma exec_free_nwfm {T} (m: free action result T) (s: MPrivMachine) r s' :
    nwfm m -> exec_free m s = ONormal r s' -> same5 s s'.
  Proof.
    revert s. induction m as [a k IH | x]; intros s Hn H.
    - cbn [exec_free nwfm] in *. destruct Hn as [Hp Hk]. destruct (exec_aprim a s) as [r1 s1 | s1 | w] eqn:E; try discriminate.
      exact (same5_trans _ _ _ (exec_aprim_m a s r1 s1 Hp E) (IH _ _ (Hk r1) H)).
    - cbn [exec_free] in H. injection H as _ <-. apply same5_refl.
  Qed.

  Lemma nwfm_lw (rd rs1 imm: Z) : nwfm (Execute.execute (IInstruction (Lw rd rs1 imm))).
  Proof. cbn; nwfi. Qed.

  Lemma nwfr_leak_lw (rd rs1 imm: Z) : nwfr (LeakageOfInstr.leakage_of_instr getRegister (IInstruction (Lw rd rs1 imm))).
  Proof. cbn; nwfi. Qed.
End S.

Definition reg_prim_s (p: riscv_primitive) : Prop :=
  match p with
  | GetRegister _ | GetPC | LeakEvent _ | StoreByte _ _ _ | StoreHalf _ _ _ | StoreWord _ _ _ | StoreDouble _ _ _ => True
  | _ => False
  end.

Fixpoint nwfs {T} (m: free action result T) : Prop :=
  match m with
  | free.ret _ => True
  | free.act a k => reg_prim_s (snd a) /\ forall r, nwfs (k r)
  end.

Definition same4 {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W} (s s': MPrivMachine) : Prop :=
  spc s' = spc s /\ snpc s' = snpc s /\ mpcsrs s' = mpcsrs s /\ mpmode s' = mpmode s.

Section S2.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

  Lemma exec_aprim_s (a: action) (s: MPrivMachine) r s' :
    reg_prim_s (snd a) -> exec_aprim a s = ONormal r s' -> same4 s s' /\ sregs s' = sregs s.
  Proof.
    destruct a as [f p]. cbn [snd]. destruct p; cbn [reg_prim_s]; try contradiction; intros _ H;
      destruct s as [mb c md]; destruct mb as [m mm]; destruct m as [regs pc npc mem xa log tr];
      unfold exec_aprim, exec_priv in H; cbn in H.
    all: try (injection H as _ <-; unfold same4, sregs, spc, snpc; cbn; repeat split; reflexivity).
    all: (destruct s0; unfold lift, exec_store in H; cbn in H;
      repeat (match goal with
        | H0: context [if ?c then _ else _] |- _ => destruct c eqn:?; cbn in H0; try discriminate H0
        | H0: context [match Memory.store_bytes ?n ?m ?a ?v with _ => _ end] |- _ => destruct (Memory.store_bytes n m a v) eqn:?; cbn in H0; try discriminate H0
        end);
      injection H as _ <-; unfold same4, sregs, spc, snpc; cbn; repeat split; reflexivity).
  Qed.

  Lemma exec_free_nwfs {T} (m: free action result T) (s: MPrivMachine) r s' :
    nwfs m -> exec_free m s = ONormal r s' -> same4 s s'.
  Proof.
    revert s. induction m as [a k IH | x]; intros s Hn H.
    - cbn [exec_free nwfs] in *. destruct Hn as [Hp Hk]. destruct (exec_aprim a s) as [r1 s1 | s1 | w] eqn:E; try discriminate.
      destruct (exec_aprim_s a s r1 s1 Hp E) as [(A1 & A2 & A3 & A4) _]. specialize (IH _ _ (Hk r1) H) as (B1 & B2 & B3 & B4).
      unfold same4. repeat split; [rewrite B1; exact A1 | rewrite B2; exact A2 | rewrite B3; exact A3 | rewrite B4; exact A4].
    - cbn [exec_free] in H. injection H as _ <-. unfold same4. repeat split; reflexivity.
  Qed.

  Lemma nwfs_sw (rs1 rs2 imm: Z) : nwfs (Execute.execute (IInstruction (Sw rs1 rs2 imm))).
  Proof. cbn; nwfi. Qed.

  Lemma nwfr_leak_sw (rs1 rs2 imm: Z) : nwfr (LeakageOfInstr.leakage_of_instr getRegister (IInstruction (Sw rs1 rs2 imm))).
  Proof. cbn; nwfi. Qed.
End S2.
