(** * T14 lot 5.2 (compilé contre ~/final-main3) : une trace de [p4mm] est une simulation par pas de la spécification.

    Pour une exécution [os], [us], [ls] de [p4mm] (suite d'états, de mises à jour et d'étiquettes) dont le programme est
    chargé, [RR i s] dit que la machine de spécification [s] représente l'état [os i] (relation [PipeRel] de T14.3 puis
    [prelated] de T-priv, chargement terminé : [MuIs km 0]).  [p4mm_hwsimR] : [KernelHwSim.HwSimR pstep RR ret] pour [ret i]
    = « l'étiquette [ls i] est celle d'une règle retirante de T14.4 » : à un pas retirant, la spécification fait un pas
    (jamais un bégaiement : la mesure du chargement ne peut pas décroître depuis 0) ; aux autres pas elle bégaie ou
    avance, au choix pour chaque majorant des issues.

    Hypothèse nommée [Hloaded_stable] : « chargé reste chargé » (aucune règle d'exécution n'écrit [pinit] ni
    [pinitOfs]) ; à démontrer (lecture des corps de règles, ou induction sur [step_cases]).  Les pas [pstep] avec
    interruptions : le lien avec les pas [XS] sans interruption passe par la machine ombre ([KHwSimN.liveI_evN]). *)

Require Import Coq.micromega.Lia.
From Coq Require Import String.
Require Import Coq.ZArith.ZArith.
Require Import coqutil.Z.Lia.
Require Import Coq.Lists.List. Import ListNotations.
Require Import Kami.Lib.Word.
Require Import Kami.Ex.IsaRv32 riscv.Spec.Decode.
Require Import coqutil.Map.Interface.
Require Import coqutil.Tactics.Tactics.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Primitives.
Require Import riscv.Spec.MetricPrimitives.
Require Import riscv.Spec.Machine.
Require Import riscv.Platform.Run.
Require Import riscv.Utility.MkMachineWidth.
Require Import riscv.Utility.Monads. Import MonadNotations.
Require Import coqutil.Datatypes.PropSet.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.FE310ExtSpec.

Require Import Kami.Lib.Struct Kami.Lib.FMap.
Require Import Kami.Syntax Kami.Semantics Kami.Tactics Kami.SemFacts.
Require Import Kami.Ex.MemTypes Kami.Ex.SC Kami.Ex.SCMMInl Kami.Ex.SCMMInv.

Require Import processor.KamiProc.
Require Import processor.KamiRiscvStep.
Require Import processor.Consistency.
Require Import processor.KamiRiscv.
Require Import processor.CsrSpec processor.PrivPlatform.
Require Import processor.KamiPrivEnd.
Require processor.KamiPipeRel processor.KamiPipeRelD processor.KamiPipeProg.
Require processor.KamiHwProg processor.KernelHwSim processor.KernelCount.

Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Notation nwidth := (Z.to_nat width).
#[local] Existing Instance BW.

Section HwSim52.
  Context {Registers: map.map Z word}
          {mem: map.map word byte}.

  Variable (instrMemSizeLg memSizeLg: Z).
  Hypotheses (Hinstr1: 3 <= instrMemSizeLg)
             (Hinstr2: instrMemSizeLg <= width - 2)
             (Hkmem1: 2 + instrMemSizeLg <= memSizeLg)
             (Hkmem2: memSizeLg <= width)
             (Hkmemdisj: memSizeLg <= 16).
  Local Notation Hinstr := (conj Hinstr1 Hinstr2).

  Variable (memInit: Vec (ConstT (Bit BitsPerByte)) (Z.to_nat memSizeLg)).

  Context (Registers_ok: map.ok Registers)
          (mem_ok: map.ok mem).

  Local Notation PM := (@MPrivMachine _ _ mem Registers).
  Local Notation kamiProc := (KamiRiscvStep.kamiProc instrMemSizeLg memSizeLg Hinstr1 Hinstr2 memInit).
  Local Notation kmi := (KamiRiscvStep.kamiMemInit memSizeLg memInit).
  Local Notation ammio := (kami_AbsMMIO (Z.to_N memSizeLg)).
  Local Notation p4mmK := (KamiRiscv.p4mm instrMemSizeLg memSizeLg Hinstr1 Hinstr2 memInit).
  Local Notation PR := (KamiPipeRelD.PipeRel Hinstr kmi ammio).
  Local Notation prelated := (@KamiPrivEnd.prelated Registers mem instrMemSizeLg memSizeLg Hinstr1 Hinstr2 memInit).
  Local Notation eqseq := (equivalentLabelSeq (liftToMap1 (idElementwise (A:={x : SignatureT & SignT x})))).
  Local Notation ofsK := (SyntaxKind (Bit (Z.to_nat instrMemSizeLg))).

  Local Notation MuIs := (KamiHwProg.MuIs instrMemSizeLg).
  Local Notation PSC := (KamiHwProg.proc_step_class instrMemSizeLg memSizeLg Hinstr1 Hinstr2 Hkmem1 Hkmem2 Hkmemdisj memInit Registers_ok mem_ok).

  Definition LoadedStable : Prop := forall (km u: RegsT) (l: LabelT),
    Kami.Semantics.reachable km kamiProc -> Step kamiProc km u l -> MuIs km 0%nat -> MuIs (FMap.M.union u km) 0%nat.

  Hypothesis Hloaded_stable : LoadedStable.

  Definition retb (l: LabelT) : bool :=
    match annot l with Some (Some r) => KamiPipeProg.retiring r | _ => false end.

  Section Run.
    Variables (os us: nat -> RegsT) (ls: nat -> LabelT).
    Hypotheses (Hstep: forall i, Step p4mmK (os i) (us i) (ls i))
               (Hnext: forall i, os (S i) = FMap.M.union (us i) (os i))
               (Hre0: Kami.Semantics.reachable (os 0) p4mmK).

    Lemma run_reach : forall i, Kami.Semantics.reachable (os i) p4mmK.
    Proof.
      induction i as [|i IH]; [exact Hre0|].
      rewrite Hnext. exact (KamiPipeProg.reachable_step Hinstr kmi ammio (os i) (us i) (ls i) IH (Hstep i)).
    Qed.

    Definition RR (i: nat) (s: PM) : Prop :=
      exists km tk, PR (os i) km /\ prelated (km, tk) s /\ MuIs km 0%nat.

    Theorem p4mm_hwsimR :
      KernelHwSim.HwSimR (fun (s: PM) (P: PM -> Prop) => pstep s P) RR (fun i => retb (ls i)).
    Proof.
      intros c s (km & tk & HPR & Hrel & HMu). split.
      - (* un pas retirant : la spécification fait un pas *)
        intros Hret mid HP.
        destruct (annot (ls c)) as [[r|]|] eqn:Ha; unfold retb in Hret; rewrite Ha in Hret; try discriminate.
        destruct (KamiPipeRelD.p4mm_step_rel HPR (Hstep c)) as (u' & l' & Hs' & Heqv & HPR' & Hm).
        rewrite Ha in Hm. destruct Hm as (sr & Ha' & Hin).
        destruct (KamiPipeProg.retiring_spec Hinstr r sr Hret Hin) as [Hin' Hne].
        pose proof (KamiHwProg.prelated_reach instrMemSizeLg memSizeLg Hinstr1 Hinstr2 memInit km tk s Hrel) as Hrk.
        destruct (PSC km tk s _ 0%nat u' l' Hrel HP HMu Hs')
          as [(s' & Hr' & Hm') | (Hst & m' & HM' & Hle & Hlt)].
        + exists s'. split; [exact Hm'|]. exists (FMap.M.union u' km), (l' :: tk).
          rewrite Hnext. split; [exact HPR'|]. split; [exact Hr'|].
          exact (Hloaded_stable km u' l' Hrk Hs' HMu).
        + exfalso. destruct sr as [r'|]; [|contradiction].
          pose proof (Hlt r' Ha' (KamiHwProg.retiring_final r r' Hret Hin')) as H0. lia.
      - (* autres pas : bégaiement ou pas *)
        intros Hnret mid HP.
        destruct (KamiPipeRelD.p4mm_step_rel HPR (Hstep c)) as (u' & l' & Hs' & Heqv & HPR' & Hm).
        pose proof (KamiHwProg.prelated_reach instrMemSizeLg memSizeLg Hinstr1 Hinstr2 memInit km tk s Hrel) as Hrk.
        destruct (PSC km tk s _ 0%nat u' l' Hrel HP HMu Hs')
          as [(s' & Hr' & Hm') | (Hst & m' & HM' & Hle & Hlt)].
        + right. exists s'. split; [exact Hm'|]. exists (FMap.M.union u' km), (l' :: tk).
          rewrite Hnext. split; [exact HPR'|]. split; [exact Hr'|].
          exact (Hloaded_stable km u' l' Hrk Hs' HMu).
        + left. exists (FMap.M.union u' km), (l' :: tk). rewrite Hnext.
          split; [exact HPR'|]. split; [exact Hst|].
          assert (m' = 0%nat) by lia. subst m'. exact HM'.
    Qed.

    (** ** Avec l'horloge (lot 5.3) : [cyc i] est le cycle d'horloge du pas [i] de Kami (plusieurs pas par cycle : les
        règles d'un cycle de Verilog, dans l'ordre de l'ordonnanceur de [bsc], T3).  [Hgap_K] : toute fenêtre de 9 cycles
        contient un cycle où tire une règle retirante de T14.4 (la propriété matérielle, à aligner sur les règles de Kami :
        [f_retire] de [top_gap_props.v] n'est pas la liste [retiring], voir docs/t14-borne-cycles.md §4). *)
    Variable cyc : nat -> nat.
    Hypothesis Hcyc_mono : forall i j, (i <= j)%nat -> (cyc i <= cyc j)%nat.
    (** [c0] : cycle à partir duquel le chargement du programme est terminé (la propriété matérielle remet son compteur
        à zéro tant que [pinit] est faux : elle ne vaut qu'après) ; [Hgap_K] ne porte que sur les fenêtres qui commencent
        à partir de [c0]. *)
    Variable c0 : nat.
    Hypothesis Hgap_K : forall c, (c0 <= c)%nat -> exists j, (c <= cyc j)%nat /\ (cyc j <= c + 8)%nat /\ retb (ls j) = true.

    (** Le cycle auquel l'état avant le pas [i] est disponible. *)
    Definition time (i: nat) : nat := match i with O => O | S k => S (cyc k) end.

    Lemma time_mono : forall i j, (i <= j)%nat -> (time i <= time j)%nat.
    Proof.
      intros i j H. destruct i as [|i]; [simpl; lia|]. destruct j as [|j]; [lia|].
      simpl. pose proof (Hcyc_mono i j ltac:(lia)). lia.
    Qed.

    Lemma gap_idx : forall i, (c0 <= time i)%nat -> exists j, (i <= j)%nat /\ retb (ls j) = true /\ (time (S j) <= time i + 9)%nat.
    Proof.
      intros i Hc. destruct (Hgap_K (time i) Hc) as (j & H1 & H2 & H3).
      exists j. split; [|split; [exact H3|]].
      - destruct i as [|k]; [lia|]. simpl in H1.
        destruct (Nat.le_gt_cases j k) as [H|H]; [|lia].
        pose proof (Hcyc_mono j k H). lia.
      - simpl. lia.
    Qed.

    Theorem p4mm_cycles_bound (P: PM -> Prop) (n: nat) (i: nat) (s: PM) :
      (c0 <= time i)%nat -> RR i s -> KernelCount.runsToN (fun (s0: PM) (P0: PM -> Prop) => pstep s0 P0) n s P ->
      exists d s', (i <= d)%nat /\ (time d <= time i + 9 * n)%nat /\ RR d s' /\ P s'.
    Proof.
      intros Hc HR Hr.
      exact (KernelHwSim.cycles_bound_T (fun (s0: PM) (P0: PM -> Prop) => pstep s0 P0) RR (fun i => retb (ls i)) time
               (fun i => (c0 <= time i)%nat) P
               p4mm_hwsimR time_mono (fun i j Hij Hi => Nat.le_trans _ _ _ Hi (time_mono i j Hij)) gap_idx n i s Hc HR Hr).
    Qed.
  End Run.
End HwSim52.
