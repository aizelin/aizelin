(** * T14 lot 5.2 : « chargé reste chargé » ([KamiHwSim.LoadedStable]) démontré.

    Un pas de [proc] depuis un état atteignable où [pinit] vaut [true] laisse [pinit] à [true] : [pgmInit] et
    [pgmInitEnd] ne tirent que si [pinit] vaut [false] (leurs lemmes d'effet de [KamiHwProg]) ; les sept règles
    d'exécution et [irqSample] ne changent pas [pinit] (lecture de l'inversion de chaque règle). *)

Require Import Coq.micromega.Lia.
From Coq Require Import String.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List. Import ListNotations.
Require Import Kami.Lib.Word.
Require Import Kami.Ex.IsaRv32.
Require Import Kami.Lib.Struct Kami.Lib.FMap.
Require Import Kami.Syntax Kami.Semantics Kami.Tactics Kami.SemFacts.
Require Import Kami.Ex.MemTypes Kami.Ex.SC Kami.Ex.SCMMInl Kami.Ex.SCMMInv.
Require Import processor.KamiProc.
Require Import processor.KamiRiscvStep.
Require Import processor.KamiPrivEnd.
Require Import processor.KamiHwProg.
Require processor.KamiHwSim.

Local Open Scope Z_scope.
Local Open Scope list_scope.

Section HwLoaded.
  Variable (instrMemSizeLg memSizeLg: Z).
  Hypotheses (Hinstr1: 3 <= instrMemSizeLg)
             (Hinstr2: instrMemSizeLg <= width - 2).
  Variable (memInit: Vec (ConstT (Bit BitsPerByte)) (Z.to_nat memSizeLg)).

  Local Notation kamiProc := (KamiRiscvStep.kamiProc instrMemSizeLg memSizeLg Hinstr1 Hinstr2 memInit).

  Lemma nonload_effect km1 kupd r cs :
    In r (exec_rules ++ ["irqSample"%string]) ->
    Step kamiProc km1 kupd {| annot := Some (Some r); defs := FMap.M.empty _; calls := cs |} ->
    FMap.M.find "pinit"%string (FMap.M.union kupd km1) = FMap.M.find "pinit"%string km1.
  Proof.
    intros Hr Hs. unfold exec_rules in Hr; simpl in Hr.
    repeat (destruct Hr as [E | Hr]; [subst r; kinvert_more; kinv_action_dest_nosimpl; subst; mfind_red; first [assumption | reflexivity] | ]).
    destruct Hr.
  Qed.

  Theorem loaded_stable : KamiHwSim.LoadedStable instrMemSizeLg memSizeLg Hinstr1 Hinstr2 memInit.
  Proof.
    intros km u l _ Hs HMu.
    assert (Ht: FMap.M.find "pinit"%string km = Some (existT _ (SyntaxKind Bool) true)).
    { destruct HMu as [[Ht _] | (o & _ & _ & Hm)]; [exact Ht | discriminate Hm]. }
    destruct (step_cases _ _ _ _ _ km u l Hs) as [Hd [[Hann Hu] | (r & Hann & Hin)]].
    - subst u. rewrite FMap.M.union_empty_L. exact HMu.
    - destruct l as [la ld lc]. simpl in Hd, Hann. subst la ld.
      destruct (string_dec r "pgmInit") as [-> | N1].
      + destruct (pgmInit_effect _ _ _ _ _ km u lc Hs) as (ofsv & Hf0 & _). rewrite Ht in Hf0. apply some_inj in Hf0. discriminate Hf0.
      + destruct (string_dec r "pgmInitEnd") as [-> | N2].
        * destruct (pgmInitEnd_effect _ _ _ _ _ km u lc Hs) as (Hf0 & _). rewrite Ht in Hf0. apply some_inj in Hf0. discriminate Hf0.
        * assert (Hr: In r (exec_rules ++ ["irqSample"%string])).
          { unfold proc_rules in Hin. apply in_app_or in Hin. destruct Hin as [H | H]; [|exact H].
            simpl in H. destruct H as [H | [H | [ ] ] ]; subst r; congruence. }
          pose proof (nonload_effect km u r lc Hr Hs) as E.
          left. split; [|reflexivity]. rewrite E. exact Ht.
  Qed.
End HwLoaded.
