(** T3, étape 3 (§5.10), palier 4a : aplatissement d'un arbre SV en programme de fils (un fil par nœud, comme
    l'imprimeur) et préservation de la valeur.  Les références aux fils sont des variables de nom [#xxx] (un
    caractère [x] par rang), disjointes des entrées. *)

From Coq Require Import String Ascii List ZArith Arith Lia.
Require Import fid.FidSym fid.FidSV fid.FidSVUp fid.FidSVTree.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Fixpoint rep (n: nat) : string := match n with O => EmptyString | S m => String "x"%char (rep m) end.
Lemma rep_length n : String.length (rep n) = n. Proof. induction n; cbn; auto. Qed.

Definition wn (n: nat) : string := String "#"%char (rep n).
Definition unwn (s: string) : option nat :=
  match s with
  | EmptyString => None
  | String c r => if Ascii.ascii_dec c "#"%char then Some (String.length r) else None
  end.
Lemma unwn_wn n : unwn (wn n) = Some n.
Proof. unfold wn, unwn. cbn [String.length]. destruct (Ascii.ascii_dec "#"%char "#"%char) as [_|N]; [|exfalso; apply N; reflexivity].
  rewrite rep_length. reflexivity. Qed.

(** Environnement total : les noms de fils lisent la liste de valeurs, les autres noms l'entrée. *)
Definition env_total (env: string -> Z) (vals: list Z) : string -> Z :=
  fun x => match unwn x with Some n => nth n vals 0 | None => env x end.

(** Un fil : sa largeur et son nœud (dont les fils sont des références [VVar (wn k) w] ou des feuilles). *)
Definition emit (w: nat) (node: sv) (ws: list (nat * sv)) : sv * list (nat * sv) :=
  (VVar (wn (List.length ws)) w, ws ++ [(w, node)]).

Definition evprog (env: string -> Z) (ws: list (nat * sv)) : list Z :=
  fold_left (fun vals p => vals ++ [evs (env_total env vals) (snd p)]) ws [].

Lemma evprog_app env ws1 ws2 :
  evprog env (ws1 ++ ws2) =
  fold_left (fun vals p => vals ++ [evs (env_total env vals) (snd p)]) ws2 (evprog env ws1).
Proof. unfold evprog. rewrite fold_left_app. reflexivity. Qed.

Lemma evprog_length env ws : List.length (evprog env ws) = List.length ws.
Proof.
  unfold evprog.
  assert (H: forall (ws0: list (nat * sv)) (acc: list Z),
    List.length (fold_left (fun vals p => vals ++ [evs (env_total env vals) (snd p)]) ws0 acc) =
    (List.length acc + List.length ws0)%nat).
  { induction ws0 as [|p r IH]; intros acc; cbn [fold_left List.length]; [lia|].
    rewrite IH. rewrite length_app. cbn [List.length]. lia. }
  rewrite H. cbn [List.length]. lia.
Qed.

Definition ref_ok (n: nat) (r: sv) : Prop :=
  match r with
  | VVar x _ => match unwn x with Some k => (k < n)%nat | None => True end
  | VLit _ _ => True
  | _ => False
  end.

Lemma ref_ok_mono n m r : ref_ok n r -> (n <= m)%nat -> ref_ok m r.
Proof. intros H Hn. destruct r; cbn [ref_ok] in *; try contradiction; [|exact I]. destruct (unwn x); [lia|exact I]. Qed.

Lemma fold_prefix env (ws: list (nat * sv)) acc :
  exists more, fold_left (fun vals p => vals ++ [evs (env_total env vals) (snd p)]) ws acc = acc ++ more.
Proof.
  revert acc. induction ws as [|p r IH]; intros acc; cbn [fold_left].
  - exists []. rewrite app_nil_r. reflexivity.
  - destruct (IH (acc ++ [evs (env_total env acc) (snd p)])) as [more E]. rewrite E.
    exists (evs (env_total env acc) (snd p) :: more). rewrite <- app_assoc. reflexivity.
Qed.

Lemma evprog_prefix env ws ex : exists more, evprog env (ws ++ ex) = evprog env ws ++ more.
Proof. rewrite evprog_app. apply fold_prefix. Qed.

Lemma ref_stable env r n vals more :
  ref_ok n r -> (List.length vals = n)%nat ->
  evs (env_total env (vals ++ more)) r = evs (env_total env vals) r.
Proof.
  intros Hr Hl. destruct r; cbn [ref_ok] in Hr; cbn [evs]; try contradiction; [|reflexivity].
  unfold env_total. destruct (unwn x) as [k|]; [|reflexivity].
  rewrite app_nth1 by lia. reflexivity.
Qed.

Lemma emit_val env ws w node :
  evs (env_total env (evprog env (ws ++ [(w, node)]))) (VVar (wn (List.length ws)) w) =
  evs (env_total env (evprog env ws)) node.
Proof.
  cbn [evs]. unfold env_total at 1. rewrite unwn_wn. rewrite evprog_app. cbn [fold_left snd].
  rewrite app_nth2 by (rewrite evprog_length; lia). rewrite evprog_length. replace (List.length ws - List.length ws)%nat with 0%nat by lia.
  cbn [nth]. reflexivity.
Qed.

Definition post env v (ws0: list (nat * sv)) r ws' : Prop :=
  (exists ex, ws' = ws0 ++ ex) /\ ref_ok (List.length ws') r /\
  evs (env_total env (evprog env ws')) r = evs env v.

Lemma post_emit env v ws ws2 w node ex :
  ws2 = ws ++ ex -> evs (env_total env (evprog env ws2)) node = evs env v ->
  post env v ws (fst (emit w node ws2)) (snd (emit w node ws2)).
Proof.
  intros E Hval. cbn [emit fst snd]. refine (conj _ (conj _ _)).
  - exists (ex ++ [(w, node)]). rewrite E, app_assoc. reflexivity.
  - cbn [ref_ok]. rewrite unwn_wn. rewrite length_app. cbn [List.length]. lia.
  - rewrite emit_val. exact Hval.
Qed.

Lemma stable_at env ws1 ws2 ex r :
  ws2 = ws1 ++ ex -> ref_ok (List.length ws1) r ->
  evs (env_total env (evprog env ws2)) r = evs (env_total env (evprog env ws1)) r.
Proof.
  intros E Hr. subst ws2. destruct (evprog_prefix env ws1 ex) as [more Em]. rewrite Em.
  apply (ref_stable env r (List.length ws1)); [exact Hr|apply evprog_length].
Qed.

Lemma un_ok env (mk: sv -> sv) (opz: Z -> Z) v a ws ra ws1 w :
  (forall e r0, evs e (mk r0) = opz (evs e r0)) -> evs env v = opz (evs env a) ->
  post env a ws ra ws1 ->
  post env v ws (fst (emit w (mk ra) ws1)) (snd (emit w (mk ra) ws1)).
Proof.
  intros Hmk Hv [[ex1 E1] [R1 V1]]. apply (post_emit env v ws ws1 w (mk ra) ex1 E1).
  rewrite Hmk, V1, Hv. reflexivity.
Qed.

Lemma bin_ok env (mk: sv -> sv -> sv) (opz: Z -> Z -> Z) v a b ws ra rb ws1 ws2 w :
  (forall e r1 r2, evs e (mk r1 r2) = opz (evs e r1) (evs e r2)) -> evs env v = opz (evs env a) (evs env b) ->
  post env a ws ra ws1 -> post env b ws1 rb ws2 ->
  post env v ws (fst (emit w (mk ra rb) ws2)) (snd (emit w (mk ra rb) ws2)).
Proof.
  intros Hmk Hv [[ex1 E1] [R1 V1]] [[ex2 E2] [R2 V2]].
  apply (post_emit env v ws ws2 w (mk ra rb) (ex1 ++ ex2)); [rewrite E2, E1, app_assoc; reflexivity|].
  rewrite Hmk, Hv. f_equal.
  - rewrite (stable_at env ws1 ws2 ex2 ra E2 R1). exact V1.
  - exact V2.
Qed.

Lemma tri_ok env (mk: sv -> sv -> sv -> sv) (opz: Z -> Z -> Z -> Z) v a b c ws ra rb rc ws1 ws2 ws3 w :
  (forall e r1 r2 r3, evs e (mk r1 r2 r3) = opz (evs e r1) (evs e r2) (evs e r3)) ->
  evs env v = opz (evs env a) (evs env b) (evs env c) ->
  post env a ws ra ws1 -> post env b ws1 rb ws2 -> post env c ws2 rc ws3 ->
  post env v ws (fst (emit w (mk ra rb rc) ws3)) (snd (emit w (mk ra rb rc) ws3)).
Proof.
  intros Hmk Hv [[ex1 E1] [R1 V1]] [[ex2 E2] [R2 V2]] [[ex3 E3] [R3 V3]].
  apply (post_emit env v ws ws3 w (mk ra rb rc) (ex1 ++ ex2 ++ ex3)); [rewrite E3, E2, E1, !app_assoc; reflexivity|].
  assert (L12: (List.length ws1 <= List.length ws2)%nat) by (rewrite E2, length_app; lia).
  rewrite Hmk, Hv. f_equal.
  - rewrite (stable_at env ws2 ws3 ex3 ra E3 (ref_ok_mono (List.length ws1) (List.length ws2) ra R1 L12)).
    rewrite (stable_at env ws1 ws2 ex2 ra E2 R1). exact V1.
  - rewrite (stable_at env ws2 ws3 ex3 rb E3 R2). exact V2.
  - exact V3.
Qed.
Fixpoint svw (v: sv) : nat :=
  match v with
  | VVar _ w => w | VLit w _ => w
  | VNotB a => 1
  | VAndB a b => 1
  | VOrB a b => 1
  | VInv w a => w
  | VNeg w a => w
  | VAdd w a b => w
  | VSub w a b => w
  | VAnd a b => svw a
  | VOr a b => svw a
  | VXor a b => svw a
  | VSll w a b => w
  | VSrl a b => svw a
  | VSra w a b => w
  | VConcat w2 a b => (svw a + w2)%nat
  | VSlice w lo a => w
  | VZext w a => w
  | VSext w1 w2 a => w2
  | VIndex w a b => w
  | VUpdV w a b c => svw a
  | VIndexC w sz a b => w
  | VUpdC w sz a b c => svw a
  | VMux a b c => svw b
  | VEq a b => 1
  | VLt a b => 1
  | VSlt w a b => 1
  | VMul w a b => w
  | VUdiv w a b => w
  | VUmod a b => svw a
  | VSquot w a b => w
  | VSrem w a b => w
  end.

Fixpoint fresh (v: sv) : Prop :=
  match v with
  | VVar x _ => unwn x = None | VLit _ _ => True
  | VNotB a => fresh a
  | VAndB a b => fresh a /\ fresh b
  | VOrB a b => fresh a /\ fresh b
  | VInv w a => fresh a
  | VNeg w a => fresh a
  | VAdd w a b => fresh a /\ fresh b
  | VSub w a b => fresh a /\ fresh b
  | VAnd a b => fresh a /\ fresh b
  | VOr a b => fresh a /\ fresh b
  | VXor a b => fresh a /\ fresh b
  | VSll w a b => fresh a /\ fresh b
  | VSrl a b => fresh a /\ fresh b
  | VSra w a b => fresh a /\ fresh b
  | VConcat w2 a b => fresh a /\ fresh b
  | VSlice w lo a => fresh a
  | VZext w a => fresh a
  | VSext w1 w2 a => fresh a
  | VIndex w a b => fresh a /\ fresh b
  | VUpdV w a b c => fresh a /\ fresh b /\ fresh c
  | VIndexC w sz a b => fresh a /\ fresh b
  | VUpdC w sz a b c => fresh a /\ fresh b /\ fresh c
  | VMux a b c => fresh a /\ fresh b /\ fresh c
  | VEq a b => fresh a /\ fresh b
  | VLt a b => fresh a /\ fresh b
  | VSlt w a b => fresh a /\ fresh b
  | VMul w a b => fresh a /\ fresh b
  | VUdiv w a b => fresh a /\ fresh b
  | VUmod a b => fresh a /\ fresh b
  | VSquot w a b => fresh a /\ fresh b
  | VSrem w a b => fresh a /\ fresh b
  end.

Fixpoint flat (v: sv) (ws: list (nat * sv)) : sv * list (nat * sv) :=
  match v with
  | VVar _ _ => (v, ws) | VLit _ _ => (v, ws)
  | VNotB a => let '(ra, s1) := flat a ws in emit (svw (VNotB a)) (VNotB ra) s1
  | VAndB a b => let '(ra, s1) := flat a ws in let '(rb, s2) := flat b s1 in emit (svw (VAndB a b)) (VAndB ra rb) s2
  | VOrB a b => let '(ra, s1) := flat a ws in let '(rb, s2) := flat b s1 in emit (svw (VOrB a b)) (VOrB ra rb) s2
  | VInv w a => let '(ra, s1) := flat a ws in emit (svw (VInv w a)) (VInv w ra) s1
  | VNeg w a => let '(ra, s1) := flat a ws in emit (svw (VNeg w a)) (VNeg w ra) s1
  | VAdd w a b => let '(ra, s1) := flat a ws in let '(rb, s2) := flat b s1 in emit (svw (VAdd w a b)) (VAdd w ra rb) s2
  | VSub w a b => let '(ra, s1) := flat a ws in let '(rb, s2) := flat b s1 in emit (svw (VSub w a b)) (VSub w ra rb) s2
  | VAnd a b => let '(ra, s1) := flat a ws in let '(rb, s2) := flat b s1 in emit (svw (VAnd a b)) (VAnd ra rb) s2
  | VOr a b => let '(ra, s1) := flat a ws in let '(rb, s2) := flat b s1 in emit (svw (VOr a b)) (VOr ra rb) s2
  | VXor a b => let '(ra, s1) := flat a ws in let '(rb, s2) := flat b s1 in emit (svw (VXor a b)) (VXor ra rb) s2
  | VSll w a b => let '(ra, s1) := flat a ws in let '(rb, s2) := flat b s1 in emit (svw (VSll w a b)) (VSll w ra rb) s2
  | VSrl a b => let '(ra, s1) := flat a ws in let '(rb, s2) := flat b s1 in emit (svw (VSrl a b)) (VSrl ra rb) s2
  | VSra w a b => let '(ra, s1) := flat a ws in let '(rb, s2) := flat b s1 in emit (svw (VSra w a b)) (VSra w ra rb) s2
  | VConcat w2 a b => let '(ra, s1) := flat a ws in let '(rb, s2) := flat b s1 in emit (svw (VConcat w2 a b)) (VConcat w2 ra rb) s2
  | VSlice w lo a => let '(ra, s1) := flat a ws in emit (svw (VSlice w lo a)) (VSlice w lo ra) s1
  | VZext w a => let '(ra, s1) := flat a ws in emit (svw (VZext w a)) (VZext w ra) s1
  | VSext w1 w2 a => let '(ra, s1) := flat a ws in emit (svw (VSext w1 w2 a)) (VSext w1 w2 ra) s1
  | VIndex w a b => let '(ra, s1) := flat a ws in let '(rb, s2) := flat b s1 in emit (svw (VIndex w a b)) (VIndex w ra rb) s2
  | VUpdV w a b c => let '(ra, s1) := flat a ws in let '(rb, s2) := flat b s1 in let '(rc, s3) := flat c s2 in emit (svw (VUpdV w a b c)) (VUpdV w ra rb rc) s3
  | VIndexC w sz a b => let '(ra, s1) := flat a ws in let '(rb, s2) := flat b s1 in emit (svw (VIndexC w sz a b)) (VIndexC w sz ra rb) s2
  | VUpdC w sz a b c => let '(ra, s1) := flat a ws in let '(rb, s2) := flat b s1 in let '(rc, s3) := flat c s2 in emit (svw (VUpdC w sz a b c)) (VUpdC w sz ra rb rc) s3
  | VMux a b c => let '(ra, s1) := flat a ws in let '(rb, s2) := flat b s1 in let '(rc, s3) := flat c s2 in emit (svw (VMux a b c)) (VMux ra rb rc) s3
  | VEq a b => let '(ra, s1) := flat a ws in let '(rb, s2) := flat b s1 in emit (svw (VEq a b)) (VEq ra rb) s2
  | VLt a b => let '(ra, s1) := flat a ws in let '(rb, s2) := flat b s1 in emit (svw (VLt a b)) (VLt ra rb) s2
  | VSlt w a b => let '(ra, s1) := flat a ws in let '(rb, s2) := flat b s1 in emit (svw (VSlt w a b)) (VSlt w ra rb) s2
  | VMul w a b => let '(ra, s1) := flat a ws in let '(rb, s2) := flat b s1 in emit (svw (VMul w a b)) (VMul w ra rb) s2
  | VUdiv w a b => let '(ra, s1) := flat a ws in let '(rb, s2) := flat b s1 in emit (svw (VUdiv w a b)) (VUdiv w ra rb) s2
  | VUmod a b => let '(ra, s1) := flat a ws in let '(rb, s2) := flat b s1 in emit (svw (VUmod a b)) (VUmod ra rb) s2
  | VSquot w a b => let '(ra, s1) := flat a ws in let '(rb, s2) := flat b s1 in emit (svw (VSquot w a b)) (VSquot w ra rb) s2
  | VSrem w a b => let '(ra, s1) := flat a ws in let '(rb, s2) := flat b s1 in emit (svw (VSrem w a b)) (VSrem w ra rb) s2
  end.

Theorem flat_sound env (v: sv) : forall ws, fresh v -> post env v ws (fst (flat v ws)) (snd (flat v ws)).
Proof.
  induction v as [x w | w z | a IHa | a IHa b IHb | a IHa b IHb | w a IHa | w a IHa | w a IHa b IHb | w a IHa b IHb | a IHa b IHb | a IHa b IHb | a IHa b IHb | w a IHa b IHb | a IHa b IHb | w a IHa b IHb | w2 a IHa b IHb | w lo a IHa | w a IHa | w1 w2 a IHa | w a IHa b IHb | w a IHa b IHb c IHc | w sz a IHa b IHb | w sz a IHa b IHb c IHc | a IHa b IHb c IHc | a IHa b IHb | a IHa b IHb | w a IHa b IHb | w a IHa b IHb | w a IHa b IHb | a IHa b IHb | w a IHa b IHb | w a IHa b IHb]; intros ws Hfr; cbn [flat].
  - cbn [fresh] in Hfr. refine (conj (ex_intro _ [] (eq_sym (app_nil_r ws))) (conj _ _)).
    + cbn [fst snd ref_ok]. rewrite Hfr. exact I.
    + cbn [fst snd evs]. unfold env_total. rewrite Hfr. reflexivity.
  - refine (conj (ex_intro _ [] (eq_sym (app_nil_r ws))) (conj _ _)); cbn [fst snd ref_ok evs]; [exact I|reflexivity].
  - (* VNotB *)
    cbn [fresh] in Hfr.
    pose proof Hfr as Fra.
    destruct (flat a ws) as [ra s1] eqn:E1.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    exact (un_ok env (fun q0 => VNotB q0) (sv_notb) (VNotB a) a ws ra s1 _ ltac:(intros e r0; reflexivity) eq_refl P1).
  - (* VAndB *)
    cbn [fresh] in Hfr.
    destruct Hfr as [Fra Frb].
    destruct (flat a ws) as [ra s1] eqn:E1.
    destruct (flat b s1) as [rb s2] eqn:E2.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    pose proof (IHb s1 Frb) as P2. rewrite E2 in P2. cbn [fst snd] in P2.
    exact (bin_ok env (fun q0 q1 => VAndB q0 q1) (sv_andb) (VAndB a b) a b ws ra rb s1 s2 _ ltac:(intros e r1 r2; reflexivity) eq_refl P1 P2).
  - (* VOrB *)
    cbn [fresh] in Hfr.
    destruct Hfr as [Fra Frb].
    destruct (flat a ws) as [ra s1] eqn:E1.
    destruct (flat b s1) as [rb s2] eqn:E2.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    pose proof (IHb s1 Frb) as P2. rewrite E2 in P2. cbn [fst snd] in P2.
    exact (bin_ok env (fun q0 q1 => VOrB q0 q1) (sv_orb) (VOrB a b) a b ws ra rb s1 s2 _ ltac:(intros e r1 r2; reflexivity) eq_refl P1 P2).
  - (* VInv *)
    cbn [fresh] in Hfr.
    pose proof Hfr as Fra.
    destruct (flat a ws) as [ra s1] eqn:E1.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    exact (un_ok env (fun q0 => VInv w q0) (sv_inv w) (VInv w a) a ws ra s1 _ ltac:(intros e r0; reflexivity) eq_refl P1).
  - (* VNeg *)
    cbn [fresh] in Hfr.
    pose proof Hfr as Fra.
    destruct (flat a ws) as [ra s1] eqn:E1.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    exact (un_ok env (fun q0 => VNeg w q0) (sv_neg w) (VNeg w a) a ws ra s1 _ ltac:(intros e r0; reflexivity) eq_refl P1).
  - (* VAdd *)
    cbn [fresh] in Hfr.
    destruct Hfr as [Fra Frb].
    destruct (flat a ws) as [ra s1] eqn:E1.
    destruct (flat b s1) as [rb s2] eqn:E2.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    pose proof (IHb s1 Frb) as P2. rewrite E2 in P2. cbn [fst snd] in P2.
    exact (bin_ok env (fun q0 q1 => VAdd w q0 q1) (sv_add w) (VAdd w a b) a b ws ra rb s1 s2 _ ltac:(intros e r1 r2; reflexivity) eq_refl P1 P2).
  - (* VSub *)
    cbn [fresh] in Hfr.
    destruct Hfr as [Fra Frb].
    destruct (flat a ws) as [ra s1] eqn:E1.
    destruct (flat b s1) as [rb s2] eqn:E2.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    pose proof (IHb s1 Frb) as P2. rewrite E2 in P2. cbn [fst snd] in P2.
    exact (bin_ok env (fun q0 q1 => VSub w q0 q1) (sv_sub w) (VSub w a b) a b ws ra rb s1 s2 _ ltac:(intros e r1 r2; reflexivity) eq_refl P1 P2).
  - (* VAnd *)
    cbn [fresh] in Hfr.
    destruct Hfr as [Fra Frb].
    destruct (flat a ws) as [ra s1] eqn:E1.
    destruct (flat b s1) as [rb s2] eqn:E2.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    pose proof (IHb s1 Frb) as P2. rewrite E2 in P2. cbn [fst snd] in P2.
    exact (bin_ok env (fun q0 q1 => VAnd q0 q1) (sv_and) (VAnd a b) a b ws ra rb s1 s2 _ ltac:(intros e r1 r2; reflexivity) eq_refl P1 P2).
  - (* VOr *)
    cbn [fresh] in Hfr.
    destruct Hfr as [Fra Frb].
    destruct (flat a ws) as [ra s1] eqn:E1.
    destruct (flat b s1) as [rb s2] eqn:E2.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    pose proof (IHb s1 Frb) as P2. rewrite E2 in P2. cbn [fst snd] in P2.
    exact (bin_ok env (fun q0 q1 => VOr q0 q1) (sv_or) (VOr a b) a b ws ra rb s1 s2 _ ltac:(intros e r1 r2; reflexivity) eq_refl P1 P2).
  - (* VXor *)
    cbn [fresh] in Hfr.
    destruct Hfr as [Fra Frb].
    destruct (flat a ws) as [ra s1] eqn:E1.
    destruct (flat b s1) as [rb s2] eqn:E2.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    pose proof (IHb s1 Frb) as P2. rewrite E2 in P2. cbn [fst snd] in P2.
    exact (bin_ok env (fun q0 q1 => VXor q0 q1) (sv_xor) (VXor a b) a b ws ra rb s1 s2 _ ltac:(intros e r1 r2; reflexivity) eq_refl P1 P2).
  - (* VSll *)
    cbn [fresh] in Hfr.
    destruct Hfr as [Fra Frb].
    destruct (flat a ws) as [ra s1] eqn:E1.
    destruct (flat b s1) as [rb s2] eqn:E2.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    pose proof (IHb s1 Frb) as P2. rewrite E2 in P2. cbn [fst snd] in P2.
    exact (bin_ok env (fun q0 q1 => VSll w q0 q1) (sv_sll w) (VSll w a b) a b ws ra rb s1 s2 _ ltac:(intros e r1 r2; reflexivity) eq_refl P1 P2).
  - (* VSrl *)
    cbn [fresh] in Hfr.
    destruct Hfr as [Fra Frb].
    destruct (flat a ws) as [ra s1] eqn:E1.
    destruct (flat b s1) as [rb s2] eqn:E2.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    pose proof (IHb s1 Frb) as P2. rewrite E2 in P2. cbn [fst snd] in P2.
    exact (bin_ok env (fun q0 q1 => VSrl q0 q1) (sv_srl) (VSrl a b) a b ws ra rb s1 s2 _ ltac:(intros e r1 r2; reflexivity) eq_refl P1 P2).
  - (* VSra *)
    cbn [fresh] in Hfr.
    destruct Hfr as [Fra Frb].
    destruct (flat a ws) as [ra s1] eqn:E1.
    destruct (flat b s1) as [rb s2] eqn:E2.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    pose proof (IHb s1 Frb) as P2. rewrite E2 in P2. cbn [fst snd] in P2.
    exact (bin_ok env (fun q0 q1 => VSra w q0 q1) (sv_sra w) (VSra w a b) a b ws ra rb s1 s2 _ ltac:(intros e r1 r2; reflexivity) eq_refl P1 P2).
  - (* VConcat *)
    cbn [fresh] in Hfr.
    destruct Hfr as [Fra Frb].
    destruct (flat a ws) as [ra s1] eqn:E1.
    destruct (flat b s1) as [rb s2] eqn:E2.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    pose proof (IHb s1 Frb) as P2. rewrite E2 in P2. cbn [fst snd] in P2.
    exact (bin_ok env (fun q0 q1 => VConcat w2 q0 q1) (sv_concat w2) (VConcat w2 a b) a b ws ra rb s1 s2 _ ltac:(intros e r1 r2; reflexivity) eq_refl P1 P2).
  - (* VSlice *)
    cbn [fresh] in Hfr.
    pose proof Hfr as Fra.
    destruct (flat a ws) as [ra s1] eqn:E1.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    exact (un_ok env (fun q0 => VSlice w lo q0) (sv_slice w lo) (VSlice w lo a) a ws ra s1 _ ltac:(intros e r0; reflexivity) eq_refl P1).
  - (* VZext *)
    cbn [fresh] in Hfr.
    pose proof Hfr as Fra.
    destruct (flat a ws) as [ra s1] eqn:E1.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    exact (un_ok env (fun q0 => VZext w q0) (sv_zext w) (VZext w a) a ws ra s1 _ ltac:(intros e r0; reflexivity) eq_refl P1).
  - (* VSext *)
    cbn [fresh] in Hfr.
    pose proof Hfr as Fra.
    destruct (flat a ws) as [ra s1] eqn:E1.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    exact (un_ok env (fun q0 => VSext w1 w2 q0) (sv_sext w1 w2) (VSext w1 w2 a) a ws ra s1 _ ltac:(intros e r0; reflexivity) eq_refl P1).
  - (* VIndex *)
    cbn [fresh] in Hfr.
    destruct Hfr as [Fra Frb].
    destruct (flat a ws) as [ra s1] eqn:E1.
    destruct (flat b s1) as [rb s2] eqn:E2.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    pose proof (IHb s1 Frb) as P2. rewrite E2 in P2. cbn [fst snd] in P2.
    exact (bin_ok env (fun q0 q1 => VIndex w q0 q1) (sv_index w) (VIndex w a b) a b ws ra rb s1 s2 _ ltac:(intros e r1 r2; reflexivity) eq_refl P1 P2).
  - (* VUpdV *)
    cbn [fresh] in Hfr.
    destruct Hfr as [Fra [Frb Frc]].
    destruct (flat a ws) as [ra s1] eqn:E1.
    destruct (flat b s1) as [rb s2] eqn:E2.
    destruct (flat c s2) as [rc s3] eqn:E3.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    pose proof (IHb s1 Frb) as P2. rewrite E2 in P2. cbn [fst snd] in P2.
    pose proof (IHc s2 Frc) as P3. rewrite E3 in P3. cbn [fst snd] in P3.
    exact (tri_ok env (fun q0 q1 q2 => VUpdV w q0 q1 q2) (sv_updv w) (VUpdV w a b c) a b c ws ra rb rc s1 s2 s3 _ ltac:(intros e r1 r2 r3; reflexivity) eq_refl P1 P2 P3).
  - (* VIndexC *)
    cbn [fresh] in Hfr.
    destruct Hfr as [Fra Frb].
    destruct (flat a ws) as [ra s1] eqn:E1.
    destruct (flat b s1) as [rb s2] eqn:E2.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    pose proof (IHb s1 Frb) as P2. rewrite E2 in P2. cbn [fst snd] in P2.
    exact (bin_ok env (fun q0 q1 => VIndexC w sz q0 q1) ((fun y z => sv_index w y (Z.min z (Z.of_nat sz)))) (VIndexC w sz a b) a b ws ra rb s1 s2 _ ltac:(intros e r1 r2; reflexivity) eq_refl P1 P2).
  - (* VUpdC *)
    cbn [fresh] in Hfr.
    destruct Hfr as [Fra [Frb Frc]].
    destruct (flat a ws) as [ra s1] eqn:E1.
    destruct (flat b s1) as [rb s2] eqn:E2.
    destruct (flat c s2) as [rc s3] eqn:E3.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    pose proof (IHb s1 Frb) as P2. rewrite E2 in P2. cbn [fst snd] in P2.
    pose proof (IHc s2 Frc) as P3. rewrite E3 in P3. cbn [fst snd] in P3.
    exact (tri_ok env (fun q0 q1 q2 => VUpdC w sz q0 q1 q2) ((fun y z x => sv_updv w y (Z.min z (Z.of_nat sz)) x)) (VUpdC w sz a b c) a b c ws ra rb rc s1 s2 s3 _ ltac:(intros e r1 r2 r3; reflexivity) eq_refl P1 P2 P3).
  - (* VMux *)
    cbn [fresh] in Hfr.
    destruct Hfr as [Fra [Frb Frc]].
    destruct (flat a ws) as [ra s1] eqn:E1.
    destruct (flat b s1) as [rb s2] eqn:E2.
    destruct (flat c s2) as [rc s3] eqn:E3.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    pose proof (IHb s1 Frb) as P2. rewrite E2 in P2. cbn [fst snd] in P2.
    pose proof (IHc s2 Frc) as P3. rewrite E3 in P3. cbn [fst snd] in P3.
    exact (tri_ok env (fun q0 q1 q2 => VMux q0 q1 q2) ((fun c a b => if Z.eqb c 0 then b else a)) (VMux a b c) a b c ws ra rb rc s1 s2 s3 _ ltac:(intros e r1 r2 r3; reflexivity) eq_refl P1 P2 P3).
  - (* VEq *)
    cbn [fresh] in Hfr.
    destruct Hfr as [Fra Frb].
    destruct (flat a ws) as [ra s1] eqn:E1.
    destruct (flat b s1) as [rb s2] eqn:E2.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    pose proof (IHb s1 Frb) as P2. rewrite E2 in P2. cbn [fst snd] in P2.
    exact (bin_ok env (fun q0 q1 => VEq q0 q1) ((fun x y => Z.b2z (Z.eqb x y))) (VEq a b) a b ws ra rb s1 s2 _ ltac:(intros e r1 r2; reflexivity) eq_refl P1 P2).
  - (* VLt *)
    cbn [fresh] in Hfr.
    destruct Hfr as [Fra Frb].
    destruct (flat a ws) as [ra s1] eqn:E1.
    destruct (flat b s1) as [rb s2] eqn:E2.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    pose proof (IHb s1 Frb) as P2. rewrite E2 in P2. cbn [fst snd] in P2.
    exact (bin_ok env (fun q0 q1 => VLt q0 q1) ((fun x y => Z.b2z (sv_lt x y))) (VLt a b) a b ws ra rb s1 s2 _ ltac:(intros e r1 r2; reflexivity) eq_refl P1 P2).
  - (* VSlt *)
    cbn [fresh] in Hfr.
    destruct Hfr as [Fra Frb].
    destruct (flat a ws) as [ra s1] eqn:E1.
    destruct (flat b s1) as [rb s2] eqn:E2.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    pose proof (IHb s1 Frb) as P2. rewrite E2 in P2. cbn [fst snd] in P2.
    exact (bin_ok env (fun q0 q1 => VSlt w q0 q1) ((fun x y => Z.b2z (sv_slt w x y))) (VSlt w a b) a b ws ra rb s1 s2 _ ltac:(intros e r1 r2; reflexivity) eq_refl P1 P2).
  - (* VMul *)
    cbn [fresh] in Hfr.
    destruct Hfr as [Fra Frb].
    destruct (flat a ws) as [ra s1] eqn:E1.
    destruct (flat b s1) as [rb s2] eqn:E2.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    pose proof (IHb s1 Frb) as P2. rewrite E2 in P2. cbn [fst snd] in P2.
    exact (bin_ok env (fun q0 q1 => VMul w q0 q1) (fun x y => sv_mul w x y) (VMul w a b) a b ws ra rb s1 s2 _ ltac:(intros e r1 r2; reflexivity) eq_refl P1 P2).
  - (* VUdiv *)
    cbn [fresh] in Hfr.
    destruct Hfr as [Fra Frb].
    destruct (flat a ws) as [ra s1] eqn:E1.
    destruct (flat b s1) as [rb s2] eqn:E2.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    pose proof (IHb s1 Frb) as P2. rewrite E2 in P2. cbn [fst snd] in P2.
    exact (bin_ok env (fun q0 q1 => VUdiv w q0 q1) (fun x y => sv_udiv w x y) (VUdiv w a b) a b ws ra rb s1 s2 _ ltac:(intros e r1 r2; reflexivity) eq_refl P1 P2).
  - (* VUmod *)
    cbn [fresh] in Hfr.
    destruct Hfr as [Fra Frb].
    destruct (flat a ws) as [ra s1] eqn:E1.
    destruct (flat b s1) as [rb s2] eqn:E2.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    pose proof (IHb s1 Frb) as P2. rewrite E2 in P2. cbn [fst snd] in P2.
    exact (bin_ok env (fun q0 q1 => VUmod q0 q1) (fun x y => sv_umod x y) (VUmod a b) a b ws ra rb s1 s2 _ ltac:(intros e r1 r2; reflexivity) eq_refl P1 P2).
  - (* VSquot *)
    cbn [fresh] in Hfr.
    destruct Hfr as [Fra Frb].
    destruct (flat a ws) as [ra s1] eqn:E1.
    destruct (flat b s1) as [rb s2] eqn:E2.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    pose proof (IHb s1 Frb) as P2. rewrite E2 in P2. cbn [fst snd] in P2.
    exact (bin_ok env (fun q0 q1 => VSquot w q0 q1) (fun x y => sv_squot w x y) (VSquot w a b) a b ws ra rb s1 s2 _ ltac:(intros e r1 r2; reflexivity) eq_refl P1 P2).
  - (* VSrem *)
    cbn [fresh] in Hfr.
    destruct Hfr as [Fra Frb].
    destruct (flat a ws) as [ra s1] eqn:E1.
    destruct (flat b s1) as [rb s2] eqn:E2.
    pose proof (IHa ws Fra) as P1. rewrite E1 in P1. cbn [fst snd] in P1.
    pose proof (IHb s1 Frb) as P2. rewrite E2 in P2. cbn [fst snd] in P2.
    exact (bin_ok env (fun q0 q1 => VSrem w q0 q1) (fun x y => sv_srem w x y) (VSrem w a b) a b ws ra rb s1 s2 _ ltac:(intros e r1 r2; reflexivity) eq_refl P1 P2).
Qed.
