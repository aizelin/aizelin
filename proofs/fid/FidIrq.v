(** T3, étape 3 : raccord du sens réciproque pour la règle [irqSample] (seule règle à lire une valeur non
    déterministe : l'échantillon de l'oracle du timer, écrit dans [mtip]). *)

From Coq Require Import String List.
Require Import Kami.Syntax Kami.Lib.FMap Kami.Semantics.
Require Kami.Lib.Struct.
Require Import fid.FidSym fid.FidSound fid.FidRun fid.FidAR fid.FidKind fid.FidRho.
Local Open Scope string_scope.

Definition irqS : ActionT SE Void := ltac:(
  let x := eval vm_compute in (match rule_of "irqSample" with
                               | Some r => Kami.Lib.Struct.attrType r SE
                               | None => Return (Const SE (getDefaultConst Void)) end) in exact x).
Definition irqT : ActionT type Void := ltac:(
  let x := eval vm_compute in (match rule_of "irqSample" with
                               | Some r => Kami.Lib.Struct.attrType r type
                               | None => Return (Const type (getDefaultConst Void)) end) in exact x).

Import ListNotations.
Local Open Scope list_scope.

Lemma irq_eff : e_writes (runE irqS eTrue 0) = ((eTrue, "mtip", existT _ Bool (SVar Bool "nd0")) :: nil) /\
                e_calls (runE irqS eTrue 0) = nil /\ e_guard (runE irqS eTrue 0) = e_guard eff0.
Proof. unfold runE, irqS. cbn [symA]. cbn. repeat split; reflexivity. Qed.

Definition rho_v (v: bool) : forall k, string -> type k := fun k n =>
  if String.eqb n "nd0" then (match castK (k1 := Bool) (k2 := k) v with Some x => x | None => getDefaultConstNative k end)
  else getDefaultConstNative k.

Theorem conv_irq oldRegs upd calls rv (Sm: SemAction oldRegs irqT upd calls rv) :
  exists rho: forall k, string -> type k,
    den rho (e_guard (runE irqS eTrue 0)) = true /\
    NoDup (map fst (enW rho (e_writes (runE irqS eTrue 0)))) /\
    NoDup (map fst (enC rho (e_calls (runE irqS eTrue 0)))) /\
    rv = den rho (runV irqS eTrue 0) /\
    (forall r, M.find r upd = lkW r (enW rho (e_writes (runE irqS eTrue 0)))) /\
    (forall m, M.find m calls = None <-> ~ In m (map fst (enC rho (e_calls (runE irqS eTrue 0))))).
Proof.
  unfold irqT in Sm. pose proof (inversionSemAction Sm) as I1. cbn in I1.
  destruct I1 as (v & S1). pose proof (inversionSemAction S1) as I2. cbn in I2.
  destruct I2 as (pn & Hnone & S2 & Hup). pose proof (inversionSemAction S2) as I3. cbn in I3.
  destruct I3 as (Hrv & Hpn & Hc). subst.
  exists (rho_v v). destruct irq_eff as (Ew & Ec & Eg). rewrite Ew, Ec, Eg.
  assert (Hr: rho_v v Bool "nd0" = v) by (unfold rho_v; rewrite String.eqb_refl; exact (castK_refl_some Bool v)).
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - reflexivity.
  - cbn. constructor.
    + intro H. destruct H.
    + constructor.
  - constructor.
  - reflexivity.
  - intro r'. cbn [enW den eTrue evalConstT lkW]. try rewrite Hr. destruct (String.eqb r' "mtip") eqn:E.
    + apply String.eqb_eq in E. subst. rewrite M.find_add_1. reflexivity.
    + assert (Hn: r' <> "mtip") by (intro; subst; rewrite String.eqb_refl in E; discriminate).
      rewrite M.find_add_2 by exact Hn. rewrite M.find_empty. reflexivity.
  - intro m. rewrite M.find_empty. cbn. split; [intros _ HI; exact HI|intros _; reflexivity].
Qed.

(** [irqS] et [irqT] sont bien les deux instanciations de la règle [irqSample] du processeur aplati. *)
Lemma irq_is_rule : match rule_of "irqSample" with
                    | Some r => Kami.Lib.Struct.attrType r SE = irqS /\ Kami.Lib.Struct.attrType r type = irqT
                    | None => False end.
Proof. unfold irqS, irqT. vm_compute. split; reflexivity. Qed.

