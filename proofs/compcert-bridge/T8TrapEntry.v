(** * T8 : l'état de trappe [t] atteint par un chemin déterministe depuis un état utilisateur satisfait la postcondition de [UT]

    [UT s Q] est [runsTo UStep s Q], où [UStep s mid] n'a de pas que depuis un état en mode [User] ([KernelPhase.UStep]),
    et [KernelPhase.UT_machine] : un état en mode [Machine] vérifie [Q].

    DÉMONTRÉ.
    - [ustep_of_xs_det] : si le pas [XS] de [s] est déterministe vers [s'] et si [s] est en mode [User], alors [UStep s post <-> post s'].
    - [DetSteps_user] : sur un chemin déterministe de [UStep], tout état strictement avant le dernier est en mode [User].
    - [trap_entry_phase] : si [UT mp Q], si [mp] mène en [n] pas déterministes de [UStep] à [u], si le pas de [u] est
      l'entrée de trappe [t] (mode [Machine]) et si [Q] ne tient que sur des états en mode [Machine], alors [Q t] : la
      machine de trappe de la conclusion de [phaseS] est celle de [t] (sans passer par un [runsTo] opaque). *)
From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Byte coqutil.Word.Bitwidth.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine riscv.Platform.MinimalMMIO.
Require Import riscv.Spec.CSRField riscv.Spec.Machine.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelPhase.
Require Import riscv.Utility.runsToNonDet riscv.Platform.Run riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Platform.MaterializeRiscvProgram riscv.Platform.MetricMaterializeRiscvProgram.
Require Import t8.T8Validate t8.T8Sim t8.T8RunsToDet.
Local Open Scope Z_scope.

Section TE.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  Lemma ustep_of_xs_det s s' (post : MPrivMachine -> Prop) :
    mpmode s = User ->
    (forall post, sat_step (run1 RV32IM : Mt unit) s post <-> post s') ->
    UStep s post <-> post s'.
  Proof.
    intros Hu Hx. unfold UStep. split.
    - intros (_ & H). exact (proj1 (Hx post) H).
    - intros H. split; [exact Hu | exact (proj2 (Hx post) H)].
  Qed.

  Lemma ustep_mode s s' : (forall post, UStep s post <-> post s') -> mpmode s = User.
  Proof. intros H. exact (proj1 (proj2 (H (fun x => x = s')) eq_refl)). Qed.

  Lemma DetSteps_user n s s'' :
    DetSteps UStep n s s'' -> forall k v, (k < n)%nat -> DetSteps UStep k s v -> mpmode v = User.
  Proof.
    intros D. induction D as [s | n s s' s'' Hd D IH]; intros k v Hk Dk.
    - lia.
    - destruct k as [|k].
      + inversion Dk; subst. exact (ustep_mode _ _ Hd).
      + inversion Dk as [|n0 s0 s1 s2 Hd' D0]; subst.
        assert (E : s' = s1).
        { exact (proj1 (Hd (fun x => x = s1)) (proj2 (Hd' (fun x => x = s1)) eq_refl)). }
        subst. exact (IH k v ltac:(lia) D0).
  Qed.

  Theorem trap_entry_phase (Q : MPrivMachine -> Prop) n mp u t :
    UT mp Q -> DetSteps UStep n mp u -> (forall post, UStep u post <-> post t) ->
    mpmode t = Machine -> (forall v, Q v -> mpmode v = Machine) -> Q t.
  Proof.
    intros HUT D Hu Hmt HQ.
    destruct (runsTo_det_exact_next UStep n mp u t Q D) as [HQu | R].
    - intros k v Hk Dk HQv. pose proof (DetSteps_user n mp u D k v Hk Dk) as Hm.
      rewrite (HQ v HQv) in Hm. discriminate Hm.
    - exact HUT.
    - exact Hu.
    - exfalso. pose proof (ustep_mode u t Hu) as Hmu. rewrite (HQ u HQu) in Hmu. discriminate Hmu.
    - exact (UT_machine t Q Hmt R).
  Qed.
End TE.

Print Assumptions trap_entry_phase.
