(** * T8 : une instance concrète et légitime de [external_functions_sem] pour [sys_send], [sys_recv], [sys_yield].

    [Events.external_functions_sem] est un [Parameter] de CompCert : les énoncés de T8Prod.v et T8Cons.v prennent donc
    l'hypothèse « [external_call] = mémoire inchangée, résultat X » comme variable.  Ce fichier définit [sys_sem] et démontre
    [sys_sem_properties : forall name sg, extcall_properties (sys_sem name sg) sg] — la condition (axiome
    [external_functions_properties] de CompCert) qui rend une instanciation légitime — puis dérive ces hypothèses comme lemmes
    pour [sys_sem].

    Sémantique choisie :
    - [sys_send] (deux arguments entiers : endpoint dans a0, valeur dans a1) et [sys_yield] (aucun argument) : mémoire inchangée,
      résultat [Vundef], TRACE VIDE (l'effet d'un envoi sur le noyau n'est pas modélisé ici : la correspondance événements de
      CompCert ↔ messages du noyau n'est pas faite) ;
    - [sys_recv] (un argument entier, l'endpoint) : mémoire inchangée, résultat quelconque donné par l'événement
      [Event_syscall "sys_recv" [EVint a] res] ([eventval_match ge res Tint vres]), comme les entrées-sorties de CompCert : le
      résultat doit être déterminé par la trace (sinon [ec_determ] est faux) ;
    - tout autre couple (nom, signature) : relation vide (satisfait trivialement les propriétés).
    Les signatures sont fixées : un appel de ["sys_send"] avec une autre signature n'a aucune exécution.

    CE QUE CELA CHANGE : « relatif à une instance quelconque de [external_functions_sem] » devient « relatif à [sys_sem], qui
    satisfait [extcall_properties] ».  CE QUE CELA NE CHANGE PAS : [external_functions_sem] reste un [Parameter] dans CompCert
    (l'instanciation se fait à l'extraction : les énoncés ci-dessous supposent [external_functions_sem = sys_sem]) ; la
    correspondance entre événements et messages du noyau n'est pas faite. *)

From Coq Require Import ZArith List Lia String.
Require Import compcert.lib.Coqlib compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Memory
  compcert.common.Events compcert.common.Globalenvs.
Require t8.T8Prod t8.T8Cons.
Import ListNotations.
Local Open Scope Z_scope.
Open Scope string_scope.

Definition sg_send := mksignature [Xint; Xint] Xvoid cc_default.
Definition sg_recv := mksignature [Xint] Xint cc_default.
Definition sg_yield := mksignature [] Xvoid cc_default.

(** * Appels sans événement ni résultat : mémoire inchangée, résultat [Vundef], trace vide *)

Definition const_sem (P: list val -> Prop) : extcall_sem :=
  fun ge args m t res m' => P args /\ t = E0 /\ res = Vundef /\ m' = m.

Lemma inject_list_eq f args args' (HP: forall v, In v args -> exists n, v = Vint n) :
  Val.inject_list f args args' -> args' = args.
Proof.
  induction 1 as [|v v' vl vl' Hv Hl IH]; [reflexivity|].
  destruct (HP v (or_introl eq_refl)) as [n ->]. inversion Hv; subst.
  f_equal. apply IH. intros w Hw. apply HP. right. exact Hw.
Qed.

Lemma lessdef_list_eq args args' (HP: forall v, In v args -> exists n, v = Vint n) :
  Val.lessdef_list args args' -> args' = args.
Proof.
  intros H. destruct (Val.lessdef_list_inv _ _ H) as [E|Hu]; [symmetry; exact E|].
  destruct (HP _ Hu) as [n Hn]. discriminate.
Qed.

Lemma const_ok (P: list val -> Prop) sg (HP: forall args, P args -> forall v, In v args -> exists n, v = Vint n) :
  extcall_properties (const_sem P) sg.
Proof.
  constructor.
  - (* well typed *) intros ge vargs m1 t vres m2 (_ & _ & -> & _). destruct (sig_res sg); exact I.
  - (* symbols *) intros ge1 ge2 vargs m1 t vres m2 Heq H. exact H.
  - (* valid block *) intros ge vargs m1 t vres m2 b (_ & _ & _ & ->) H. exact H.
  - (* max perm *) intros ge vargs m1 t vres m2 b ofs p (_ & _ & _ & ->) _ H. exact H.
  - (* readonly *) intros ge vargs m1 t vres m2 b ofs n bytes (_ & _ & _ & ->) _ H _. exact H.
  - (* extends *)
    intros ge vargs m1 t vres m2 m1' vargs' (HPa & Ht & Hr & ->) Hext Hld.
    rewrite (lessdef_list_eq vargs vargs' (HP _ HPa) Hld) in *.
    exists vres, m1'. split; [repeat split; auto|].
    split; [apply Val.lessdef_refl|]. split; [exact Hext|]. apply Mem.unchanged_on_refl.
  - (* inject *)
    intros ge1 ge2 vargs m1 t vres m2 f m1' vargs' Hsi (HPa & Ht & Hr & ->) Hinj Hvi.
    rewrite (inject_list_eq f vargs vargs' (HP _ HPa) Hvi) in *.
    exists f, vres, m1'. subst vres.
    split; [repeat split; auto|]. split; [constructor|]. split; [exact Hinj|].
    split; [apply Mem.unchanged_on_refl|]. split; [apply Mem.unchanged_on_refl|]. split; [apply inject_incr_refl|].
    intros b1 b2 delta H1 H2. rewrite H1 in H2. discriminate.
  - (* trace length *) intros ge vargs m t vres m' (_ & -> & _). simpl. lia.
  - (* receptive *)
    intros ge vargs m t1 vres1 m1 t2 (HPa & -> & Hr & ->) Hm. inversion Hm; subst.
    exists Vundef, m. repeat split; auto.
  - (* determ *)
    intros ge vargs m t1 vres1 m1 t2 vres2 m2 (_ & -> & -> & ->) (_ & -> & -> & ->).
    split; [constructor | auto].
Qed.

Definition P_send (args: list val) : Prop := exists a v, args = [Vint a; Vint v].
Definition P_yield (args: list val) : Prop := args = [].

Lemma P_send_int args : P_send args -> forall v, In v args -> exists n, v = Vint n.
Proof. intros (a & w & ->) v Hv. simpl in Hv. destruct Hv as [<-|[<-|[]]]; eauto. Qed.
Lemma P_yield_int args : P_yield args -> forall v, In v args -> exists n, v = Vint n.
Proof. intros -> v Hv. destruct Hv. Qed.

Lemma send_ok : extcall_properties (const_sem P_send) sg_send. Proof. apply const_ok. exact P_send_int. Qed.
Lemma yield_ok : extcall_properties (const_sem P_yield) sg_yield. Proof. apply const_ok. exact P_yield_int. Qed.

(** * [sys_recv] : résultat donné par l'événement (comme les entrées de CompCert) *)

Inductive recv_sem (ge: Senv.t) : list val -> mem -> trace -> val -> mem -> Prop :=
  | recv_sem_intro: forall a m res vres,
      eventval_match ge res Tint vres ->
      recv_sem ge [Vint a] m [Event_syscall "sys_recv" [EVint a] res] vres m.

Lemma recv_ok : extcall_properties recv_sem sg_recv.
Proof.
  constructor.
  - (* well typed *)
    intros ge vargs m1 t vres m2 H. inversion H; subst.
    apply (Val.has_inj_type vres Tint). eapply eventval_match_type; eauto.
  - (* symbols *)
    intros ge1 ge2 vargs m1 t vres m2 Heq H. destruct Heq as (A & B & C). inversion H; subst.
    constructor. eapply eventval_match_preserved; eauto.
  - intros ge vargs m1 t vres m2 b H. inversion H; subst. auto.
  - intros ge vargs m1 t vres m2 b ofs p H. inversion H; subst. auto.
  - intros ge vargs m1 t vres m2 b ofs n bytes H. inversion H; subst. auto.
  - (* extends *)
    intros ge vargs m1 t vres m2 m1' vargs' H Hext Hld. inversion H; subst.
    assert (E: vargs' = [Vint a]) by (apply lessdef_list_eq; [intros v [<-|[]]; eauto | exact Hld]). subst vargs'.
    exists vres, m1'. split; [constructor; exact H0|].
    split; [apply Val.lessdef_refl|]. split; [exact Hext|]. apply Mem.unchanged_on_refl.
  - (* inject *)
    intros ge1 ge2 vargs m1 t vres m2 f m1' vargs' Hsi H Hinj Hvi. inversion H; subst.
    assert (E: vargs' = [Vint a]) by (apply (inject_list_eq f); [intros v [<-|[]]; eauto | exact Hvi]). subst vargs'.
    destruct (eventval_match_inject_2 Hsi H0) as (v2 & Hm2 & Hv2).
    exists f, v2, m1'.
    split; [constructor; exact Hm2|]. split; [exact Hv2|]. split; [exact Hinj|].
    split; [apply Mem.unchanged_on_refl|]. split; [apply Mem.unchanged_on_refl|]. split; [apply inject_incr_refl|].
    intros b1 b2 delta H1 H2. rewrite H1 in H2. discriminate.
  - (* trace length *) intros ge vargs m t vres m' H. inversion H; subst. simpl. lia.
  - (* receptive *)
    intros ge vargs m t1 vres1 m1 t2 H Hm. inversion H; subst. inversion Hm; subst.
    exploit eventval_match_receptive; eauto. intros (v2 & Hv2).
    exists v2. eexists. constructor. exact Hv2.
  - (* determ *)
    intros ge vargs m t1 vres1 m1 t2 vres2 m2 H1 H2. inversion H1; subst. inversion H2; subst.
    split.
    + constructor; eauto using eventval_match_valid, eventval_match_same_type.
    + intros E. inversion E; subst.
      assert (vres1 = vres2) by (eapply eventval_match_determ_1; eauto). subst. auto.
Qed.

(** * Combinaison : [sys_sem] *)

Definition empty_sem : extcall_sem := fun _ _ _ _ _ _ => False.

Lemma empty_ok sg : extcall_properties empty_sem sg.
Proof. constructor; intros; unfold empty_sem in *; contradiction. Qed.

Definition sys_sem (name: string) (sg: signature) : extcall_sem :=
  if string_dec name "sys_send" then (if signature_eq sg sg_send then const_sem P_send else empty_sem)
  else if string_dec name "sys_recv" then (if signature_eq sg sg_recv then recv_sem else empty_sem)
  else if string_dec name "sys_yield" then (if signature_eq sg sg_yield then const_sem P_yield else empty_sem)
  else empty_sem.

Theorem sys_sem_properties : forall name sg, extcall_properties (sys_sem name sg) sg.
Proof.
  intros name sg. unfold sys_sem.
  destruct (string_dec name "sys_send") as [_|_].
  { destruct (signature_eq sg sg_send) as [->|_]; [exact send_ok | apply empty_ok]. }
  destruct (string_dec name "sys_recv") as [_|_].
  { destruct (signature_eq sg sg_recv) as [->|_]; [exact recv_ok | apply empty_ok]. }
  destruct (string_dec name "sys_yield") as [_|_].
  { destruct (signature_eq sg sg_yield) as [->|_]; [exact yield_ok | apply empty_ok]. }
  apply empty_ok.
Qed.

(** * Les hypothèses de T8Prod / T8Cons, comme lemmes pour [sys_sem] *)

Section Hext.
Hypothesis Hinst : external_functions_sem = sys_sem.

Lemma send_call (ge: Senv.t) a v m :
  external_call (EF_external "sys_send" sg_send) ge [Vint a; Vint v] m E0 Vundef m.
Proof.
  cbn [external_call]. rewrite Hinst. change (sys_sem "sys_send" sg_send ge [Vint a; Vint v] m E0 Vundef m).
  assert (E: sys_sem "sys_send" sg_send = const_sem P_send) by reflexivity. rewrite E.
  repeat split; exists a, v; reflexivity.
Qed.

Lemma yield_call (ge: Senv.t) m : external_call (EF_external "sys_yield" sg_yield) ge [] m E0 Vundef m.
Proof.
  cbn [external_call]. rewrite Hinst.
  assert (E: sys_sem "sys_yield" sg_yield = const_sem P_yield) by reflexivity.
  change (sys_sem "sys_yield" sg_yield ge [] m E0 Vundef m). rewrite E. repeat split; reflexivity.
Qed.

Lemma recv_call (ge: Senv.t) a n m :
  external_call (EF_external "sys_recv" sg_recv) ge [Vint a] m [Event_syscall "sys_recv" [EVint a] (EVint n)] (Vint n) m.
Proof.
  cbn [external_call]. rewrite Hinst.
  assert (E: sys_sem "sys_recv" sg_recv = recv_sem) by reflexivity.
  change (sys_sem "sys_recv" sg_recv ge [Vint a] m [Event_syscall "sys_recv" [EVint a] (EVint n)] (Vint n) m). rewrite E.
  constructor. constructor.
Qed.

(** Producteur : tous les tours, relativement à [sys_sem] seulement (plus d'hypothèse [external_call] à fournir). *)
Theorem producer_run_loop_sys (Hp: Archi.ptr64 = false) (m0: Memory.Mem.mem) (Hm0: Genv.init_mem (T8Prod.prog Hp) = Some m0)
  (wf: nat -> T8Sim.W) (k: nat) :
  exists (S': Asm.regset) (Ls: list T8Run2.seg), T8Prod.Inv (Z.of_nat k mod 20) S' /\
    T8Run2.runx_ok (T8Prod.ge Hp) (T8Prod.fmain Hp) T8Prod.bmain 8216 T8Producer.symtab T8Prod.symaddr T8Prod.stubv T8Prod.stubr
      T8Prod.rs0 m0 (6 + (k * 15 + 0)) S' (T8Prod.mD m0) /\
    T8Run2.stepsSegs (T8Link.laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr) Ls T8Prod.s0
      (fun s2 => T8Sim.srel (T8Link.laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr) S' s2 /\
                 T8Mem.mrel (T8Link.laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr) (T8Prod.mD m0) s2).
Proof.
  apply (T8Prod.producer_run_loop Hp m0 Hm0 wf).
  - intros i _. exists E0. exact (send_call _ _ _ _).
  - exists E0. exact (yield_call _ _).
Qed.

(** Consommateur (chemin sans message) : tous les tours, relativement à [sys_sem] seulement.  Le résultat de [sys_recv] est
    [Vint 0xFFFFFFFF], donné par l'événement [Event_syscall "sys_recv" [EVint 0] (EVint 0xFFFFFFFF)]. *)
Theorem consumer_run_loop_sys (Hp: Archi.ptr64 = false) (m0: Memory.Mem.mem) (Hm0: Genv.init_mem (T8Cons.prog Hp) = Some m0)
  (wf: nat -> T8Sim.W) (k: nat) :
  exists (R': Asm.regset) (Ls: list T8Run2.seg), R' Asm.PC = Values.Vptr T8Cons.bmain (Integers.Ptrofs.repr 4) /\
    T8Run2.runx_ok (T8Cons.ge Hp) (T8Cons.fmain Hp) T8Cons.bmain 12312 T8Consumer.symtab T8Cons.symaddr T8Cons.stubv T8Cons.stubr
      T8Cons.rs0 m0 (4 + (k * 8 + 0)) R' (T8Cons.mC m0) /\
    T8Run2.stepsSegs (T8Link.laddr T8Cons.bmain 12312 (T8Consumer.code_main Hp) T8Cons.symaddr) Ls T8Cons.s0
      (fun s2 => T8Sim.srel (T8Link.laddr T8Cons.bmain 12312 (T8Consumer.code_main Hp) T8Cons.symaddr) R' s2 /\
                 T8Mem.mrel (T8Link.laddr T8Cons.bmain 12312 (T8Consumer.code_main Hp) T8Cons.symaddr) (T8Cons.mC m0) s2).
Proof.
  exact (T8Cons.consumer_run_loop Hp m0 Hm0 wf (ex_intro _ [Event_syscall "sys_recv" [EVint T8Cons.n0] (EVint Int.mone)] (recv_call _ T8Cons.n0 Int.mone _)) (ex_intro _ E0 (yield_call _ _)) k).
Qed.

End Hext.
