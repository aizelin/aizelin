(** T3, palier 15 : composition « trace de Kami ⇒ sorties du module » pour [irqSample], la seule règle qui lit une
    valeur non déterministe (l'échantillon de l'oracle du timer, écrit dans [mtip]).

    [FidCompose.rule_fidelity] passe par [FidGlue.rule_conv], qui exclut [ReadNondet] ([NoNDrule]) : la valeur lue
    n'est pas enregistrée dans la trace d'un [SemAction]. Pour [irqSample], [FidIrq.conv_irq] donne directement une
    valuation ([rho_v v], [nd0] = la valeur que la trace écrit dans [mtip]) sous laquelle les effets de l'évaluateur
    symbolique sont ceux de la trace ; on la compose ici avec [FidModAll.asm_rule_sound], comme au palier 12. *)

From Coq Require Import String List ZArith Bool.
Require Import Kami.Syntax Kami.Lib.FMap Kami.Lib.Word Kami.Semantics.
Require Kami.Lib.Struct.
Require Import fid.FidSym fid.FidSound fid.FidSV fid.FidSVK fid.FidSVTree fid.FidFlat fid.FidPrint fid.FidMerge
  fid.FidMergeN fid.FidMod fid.FidModAll fid.FidRun fid.FidAR fid.FidConv fid.FidRho fid.FidGlue fid.FidFresh
  fid.FidIrq fid.FidCompose fid.FidArgs fid.FidComposeA.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope string_scope.

(** Même conclusion que [FidComposeA.rule_fidelity_args] : sortie de garde à 1, sorties d'écriture conformes aux
    écritures de la trace (ici le seul registre [mtip], avec la valeur échantillonnée), sorties de condition et
    d'argument d'appel conformes aux appels (aucun). Hypothèse : le contrôle exécuté [forallb rule_full (getRules flat) = true] (écrit tel quel). *)
Theorem fidelity_irqSample r (Hr: rule_of "irqSample" = Some r)
  (Hchk: forallb rule_full (getRules flat) = true)
  oldRegs upd calls rv (Sm: SemAction oldRegs (Kami.Lib.Struct.attrType r type) upd calls rv) :
  exists (env: string -> Z) (rs: list sv) (ws: list (nat * sv)) (rg: sv) (rw rc rn: list sv),
    mk_mod (kd_rule (symRule r)) (rule_outs (symRule r)) = Some (rs, ws) /\
    rs = rg :: (rw ++ (rc ++ rn)) /\
    (let M := fun r0 => evs (env_total env (evprog env ws)) r0 in
     M rg = 1 /\ ents_upd M upd (rev (merge_writes (e_writes (symRule r)) nil)) rw /\
     calls_trace M calls (call_pairs (e_calls (symRule r)) rc) /\
     calls_args M calls (call_trips (e_calls (symRule r)) rc)).
Proof.
  assert (Hin: In r (getRules flat)).
  { unfold rule_of in Hr. apply find_some in Hr as [Hr _]. rewrite <- rl_eq. exact Hr. }
  assert (Hf: rule_full r = true) by (rewrite forallb_forall in Hchk; exact (Hchk _ Hin)).
  unfold rule_full in Hf. apply andb_true_iff in Hf as [Hok Htr].
  destruct (rule_translated_mk_mod r Htr) as (rs & ws & Hm).
  destruct (rule_ok_hyps r Hok) as [HK Hfr].
  pose proof irq_is_rule as Ei. rewrite Hr in Ei. destruct Ei as [ES ET].
  rewrite ET in Sm.
  destruct (conv_irq oldRegs upd calls rv Sm) as (rho & G & ND & NDc & Rv & Upd & Cl).
  (* La règle n'appelle aucune méthode : la trace non plus, et la conclusion sur les arguments est vide. *)
  assert (HA: ArgsOK rho calls (e_calls (runE irqS eTrue 0))).
  { destruct irq_eff as (_ & Ec & _). intros m s a v Hf. exfalso.
    pose proof (proj2 (Cl m)) as Hn. rewrite Ec in Hn. cbn in Hn. rewrite (Hn (fun H => H)) in Hf. discriminate. }
  assert (Es: symRule r = runE irqS eTrue 0) by (rewrite symRule_runE, ES; reflexivity).
  rewrite <- Es in G, ND, Upd, Cl, HA.
  destruct (henv_kd_sat rho (kd_rule (symRule r))) as [env Henv].
  pose proof (asm_rule_sound (kd_rule (symRule r)) rho env Henv (symRule r) rs ws HK Hm Hfr)
    as (rg & rw & rc & rn & Hrs & Hg & Hw & Hc & Hn).
  cbn zeta in Hg, Hw.
  exists env, rs, ws, rg, rw, rc, rn. split; [exact Hm|]. split; [exact Hrs|]. cbn zeta. split; [|split; [|split]].
  - rewrite Hg, G. reflexivity.
  - exact (ents_upd_of rho _ (e_writes (symRule r)) upd Upd ND _ _ Hw).
  - exact (calls_trace_of rho _ calls (e_calls (symRule r)) rc Hc Cl).
  - exact (calls_args_of rho _ calls (e_calls (symRule r)) rc Hc HA).
Qed.

Print Assumptions fidelity_irqSample.
