(** * J6 : le cadre séparant se transporte le long d'un calcul qui ne touche pas à son empreinte.

    [frame_transport] : si [(Fk * R) m] et si [m'] a les mêmes octets que [m] partout où une carte
    satisfaisant [Fk] peut avoir une adresse (l'empreinte « sur-approchée » de [Fk]), alors
    [(Fk * R') m'] pour un certain [R'] : c'est le reste de la mémoire qui a pu changer.  C'est le lemme
    qui relie le confinement ([BC], octets de [K] inchangés) à l'invariant séparant du noyau. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import coqutil.Map.Interface coqutil.Map.Properties.
Require Import bedrock2.Lift1Prop bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.footpr.
Require Import riscv.Utility.Utility.
Require Import KCompile.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.

Section Frame.
  Local Notation word := (bits 32).
  Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

  Lemma frame_transport (Fk R : mem32 -> Prop) (m m' : mem32) :
    (Fk * R)%sep m ->
    (forall x, footprint_overapprox Fk x -> map.get m' x = map.get m x) ->
    exists mQ, (Fk * eq mQ)%sep m' /\
      (forall x, map.get mQ x <> None -> map.get mQ x = map.get m' x) /\
      (forall x, ~ footprint_overapprox Fk x -> map.get m' x <> None -> map.get mQ x <> None).
  Proof.
    intros (m1 & m2 & (Hm & Hd) & HF & HR) Hagree.
    assert (Hall: map.forall_keys (fun k : word => map.get m1 k <> None \/ map.get m1 k = None) m').
    { intros k v Hk. destruct (map.get m1 k); [left; discriminate | right; reflexivity]. }
    destruct (map.split_by_or (fun k : word => map.get m1 k <> None) (fun k : word => map.get m1 k = None) m' Hall) as (mP & mQ & Hm' & HdPQ & HP & HQ).
    assert (HmP: mP = m1).
    { apply map.map_ext. intros k.
      destruct (map.get m1 k) as [v|] eqn:E1.
      - assert (HgQ: map.get mQ k = None).
        { destruct (map.get mQ k) as [w|] eqn:E2; [|reflexivity].
          exfalso. pose proof (HQ k w E2) as Hq. cbv beta in Hq. congruence. }
        assert (Hk: footprint_overapprox Fk k) by (exists m1, v; split; [exact HF | exact E1]).
        pose proof (Hagree k Hk) as Ha.
        assert (Hgm: map.get m k = Some v).
        { rewrite Hm, map.get_putmany_dec. destruct (map.get m2 k) as [w|] eqn:E2; [|exact E1].
          exfalso. exact (Hd k v w E1 E2). }
        rewrite Hm', map.get_putmany_dec, HgQ in Ha. rewrite Hgm in Ha. rewrite <- Ha. reflexivity.
      - destruct (map.get mP k) as [w|] eqn:E2; [|reflexivity].
        exfalso. pose proof (HP k w E2) as Hp. cbv beta in Hp. congruence. }
    subst mP. exists mQ. split; [exists m1, mQ; split; [exact (conj Hm' HdPQ) | split; [exact HF | reflexivity]]|].
    split.
    - intros x Hx. rewrite Hm', map.get_putmany_dec. destruct (map.get mQ x) as [w|] eqn:E; [reflexivity|exfalso; exact (Hx eq_refl)].
    - intros x Hx Hn Hq. rewrite Hm', map.get_putmany_dec, Hq in Hn.
      destruct (map.get m1 x) as [v|] eqn:E1; [exfalso; apply Hx; exists m1, v; split; [exact HF | exact E1]|].
      exact (Hn eq_refl).
  Qed.
End Frame.
