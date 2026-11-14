(** * T8 : invariant du consommateur avec [NoWP] (lot b3 d'EcallLink)

    Même invariant que [T8ConsInv.InvC] plus [T8ConfW.NoWP_cons] : aucun octet du code de [main] ni des stubs
    [recv]/[yield] n'a la permission [Writable].  Avec [T8ConfW.wconfined_cons], tout store de CompCert le long de
    l'exécution vise la pile du processus.

    DÉMONTRÉ : [Hinv_consW] (chaque instruction de [code_main] conserve [InvC]) et [inv_retW] (étapes externes).  Cas de
    [T8ConsInv.Hinv_cons] : mémoire inchangée sauf [Psw] (indice 1 : [noWP_cons_store]) et [Pallocframe] ([noWP_cons_alloc2]
    puis [noWP_cons_store]) ; le [sw] de l'indice 11 n'a aucun pas [Next]. *)
From Coq Require Import ZArith List Lia.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem.
Require Import compcert.lib.Coqlib compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Memory
  compcert.common.Globalenvs compcert.riscV.Asm compcert.riscV.Conventions1 compcert.backend.Locations.
Require t8.T8Consumer t8.T8Cons t8.T8ConfW.
Import ListNotations.
Local Open Scope Z_scope.

Section CInv.
  Variable Hp : Archi.ptr64 = false.
  Local Notation ge := (T8Cons.ge Hp).
  Local Notation fmain := (T8Cons.fmain Hp).
  Local Notation bmain := T8Cons.bmain.

  Definition PCinv (rs: regset) (m: mem) : Prop :=
    (exists o, rs PC = Vptr bmain o /\ (Ptrofs.unsigned o = 0 -> Mem.nextblock m = 4%positive) /\
               (Ptrofs.unsigned o <> 0 -> Mem.nextblock m = 5%positive) /\
               (9 <= Ptrofs.unsigned o <= 11 -> exists n, rs (IR X11) = Vint n)) \/
    (exists bs, bs <> bmain /\ rs PC = Vptr bs Ptrofs.zero /\ Mem.nextblock m = 5%positive /\
                exists o1, rs (IR X1) = Vptr bmain o1 /\ Ptrofs.unsigned o1 <> 0 /\ ~ (9 <= Ptrofs.unsigned o1 <= 11)).

  Definition InvC (rs: regset) (m: mem) : Prop := T8Cons.Vinv m /\ PCinv rs m /\ T8ConfW.NoWP_cons m.

  Lemma fun_main_ne bs ef : Genv.find_funct_ptr ge bs = Some (External ef) -> bs <> bmain.
  Proof. intros H E. subst bs. rewrite (T8Cons.fun_main Hp) in H. discriminate. Qed.

  (** Étape externe : retour à [ra] (mémoire inchangée). *)
  Lemma inv_ret (rs R: regset) m bs ef o1 :
    rs PC = Vptr bs Ptrofs.zero -> Genv.find_funct_ptr ge bs = Some (External ef) -> rs (IR X1) = Vptr bmain o1 ->
    InvC rs m -> R PC = Vptr bmain o1 -> InvC R m.
  Proof.
    intros HPC Hf HX1 [V [P N]] HR. split; [exact V|]. split; [|exact N].
    destruct P as [(o & HP & _) | (bs' & _ & HP & Hnb & o2 & HX2 & Ho2 & Hn11)].
    - exfalso. rewrite HPC in HP. inversion HP. exact (fun_main_ne bs ef Hf H0).
    - rewrite HX1 in HX2. inversion HX2. subst o2.
      left. exists o1. split; [exact HR|]. split; [intros E; congruence | split; [intros _; exact Hnb | intros H; exfalso; exact (Hn11 H)]].
  Qed.

  Lemma nx_pc (R: regset) b o : R PC = Vptr b o -> (nextinstr R) PC = Vptr b (Ptrofs.add o Ptrofs.one).
  Proof. intros H. unfold nextinstr. rewrite Pregmap.gss, H. reflexivity. Qed.

  Lemma padd1 o : Ptrofs.unsigned o < 100 -> Ptrofs.unsigned (Ptrofs.add o Ptrofs.one) = Ptrofs.unsigned o + 1.
  Proof. intros H. apply (ptrofs_next_gen Hp o). unfold M32. lia. Qed.

  Lemma inv_next (R: regset) m1 o : T8Cons.Vinv m1 -> Mem.nextblock m1 = 5%positive -> R PC = Vptr bmain o ->
    Ptrofs.unsigned o < 100 -> (9 <= Ptrofs.unsigned o + 1 <= 11 -> exists n, (nextinstr R) (IR X11) = Vint n) ->
    T8ConfW.NoWP_cons m1 -> InvC (nextinstr R) m1.
  Proof.
    intros V Hnb HR Ho HX N. split; [exact V|]. split; [|exact N]. left. exists (Ptrofs.add o Ptrofs.one). split; [apply nx_pc; exact HR|].
    rewrite (padd1 o Ho). pose proof (Ptrofs.unsigned_range o). split; [intros E; lia | split; [intros _; exact Hnb | exact HX]].
  Qed.

  Lemma inv_jump (rs: regset) m1 o pos : T8Cons.Vinv m1 -> Mem.nextblock m1 = 5%positive -> rs PC = Vptr bmain o ->
    0 < pos < M32 -> (pos < 9 \/ 11 < pos) -> T8ConfW.NoWP_cons m1 -> InvC (rs # PC <- (Vptr bmain (Ptrofs.repr pos))) m1.
  Proof.
    intros V Hnb HR Hpos Hout N. split; [exact V|]. split; [|exact N]. left. exists (Ptrofs.repr pos). split; [apply Pregmap.gss|].
    rewrite (ptrofs_uns_repr Hp pos) by (unfold M32 in *; lia).
    split; [intros E; lia | split; [intros _; exact Hnb | intros Hc; exfalso; lia]].
  Qed.

  Lemma inv_call (R: regset) m1 o bs : T8Cons.Vinv m1 -> Mem.nextblock m1 = 5%positive -> bs <> bmain ->
    R PC = Vptr bs Ptrofs.zero -> R (IR X1) = Vptr bmain (Ptrofs.add o Ptrofs.one) -> Ptrofs.unsigned o < 100 ->
    ~ (9 <= Ptrofs.unsigned o + 1 <= 11) -> T8ConfW.NoWP_cons m1 -> InvC R m1.
  Proof.
    intros V Hnb Hbs HP HX Ho Hout N. split; [exact V|]. split; [|exact N]. right. exists bs. split; [exact Hbs|]. split; [exact HP|]. split; [exact Hnb|].
    exists (Ptrofs.add o Ptrofs.one). split; [exact HX|]. rewrite (padd1 o Ho). pose proof (Ptrofs.unsigned_range o).
    split; [lia | exact Hout].
  Qed.

  Ltac inst H := cbn in H; inversion H; clear H; subst.

  Ltac hx_none Ho := (let Hc := fresh "Hc" in intros Hc; exfalso; simpl in Ho; lia).

  Ltac pure_case Hex V H6 HPC Ho N :=
    cbn [exec_instr] in Hex; inversion Hex; subst; clear Hex;
    eapply inv_next; [ exact V | exact (H6 ltac:(simpl in Ho; lia)) | repeat (rewrite Pregmap.gso by discriminate); exact HPC | simpl in Ho; lia
                     | hx_none Ho | exact N ].

  Ltac load_case Hex V H6 HPC Ho N :=
    cbn [exec_instr] in Hex; unfold exec_load in Hex;
    match type of Hex with context [Mem.loadv ?c ?mm ?a] => destruct (Mem.loadv c mm a) as [?v|] eqn:?El end;
    [ | discriminate Hex ];
    inversion Hex; subst; clear Hex;
    eapply inv_next; [ exact V | exact (H6 ltac:(simpl in Ho; lia)) | repeat (rewrite Pregmap.gso by discriminate); exact HPC | simpl in Ho; lia
                     | hx_none Ho | exact N ].

  Ltac store_case Hex Es V H6 HPC Ho N :=
    cbn [exec_instr] in Hex; unfold exec_store in Hex;
    match type of Hex with context [Mem.storev ?c ?mm ?a ?v] => destruct (Mem.storev c mm a v) as [?m2|] eqn:Es end;
    [ | discriminate Hex ];
    inversion Hex; subst; clear Hex;
    match type of Es with Mem.storev _ _ ?a _ = _ => destruct a eqn:?Ea; cbn [Mem.storev] in Es; try discriminate Es end;
    try (match type of Es with context [if ?c then _ else None] => destruct c as [?Hz|?Hz]; cbn iota in Es; [|discriminate Es] end);
    eapply inv_next;
    [ exact (T8Cons.Vinv_store _ _ _ _ _ _ V Es)
    | rewrite (Mem.nextblock_store _ _ _ _ _ _ Es); exact (H6 ltac:(simpl in Ho; lia))
    | exact HPC | simpl in Ho; lia | hx_none Ho
    | exact (T8ConfW.noWP_cons_store _ _ _ _ _ _ N Es) ].

  Ltac branch_case Hex V H6 HPC Ho N lbl pos :=
    cbn [exec_instr] in Hex; unfold eval_branch in Hex;
    match type of Hex with context [Val.cmpu_bool ?vp ?c ?x ?y] => destruct (Val.cmpu_bool vp c x y) as [[|]|] end;
    [ unfold goto_label in Hex;
      assert (Hlp: label_pos lbl 0 (fn_code fmain) = Some pos) by (vm_compute; reflexivity);
      rewrite Hlp in Hex; rewrite HPC in Hex; inversion Hex; subst; clear Hex;
      eapply inv_jump; [ exact V | exact (H6 ltac:(simpl in Ho; lia)) | exact HPC | unfold M32; lia | lia | exact N ]
    | inversion Hex; subst; clear Hex;
      eapply inv_next; [ exact V | exact (H6 ltac:(simpl in Ho; lia)) | exact HPC | simpl in Ho; lia | hx_none Ho | exact N ]
    | discriminate Hex ].

  Ltac jump_case Hex V H6 HPC Ho N lbl pos :=
    cbn [exec_instr] in Hex; unfold goto_label in Hex;
    assert (Hlp: label_pos lbl 0 (fn_code fmain) = Some pos) by (vm_compute; reflexivity);
    rewrite Hlp in Hex; rewrite HPC in Hex; inversion Hex; subst; clear Hex;
    eapply inv_jump; [ exact V | exact (H6 ltac:(simpl in Ho; lia)) | exact HPC | unfold M32; lia | lia | exact N ].

  Ltac call_case Hex V H6 HPC Ho N sy :=
    cbn [exec_instr] in Hex; inversion Hex; subst; clear Hex;
    eapply inv_call with (bs := sy);
    [ exact V | exact (H6 ltac:(simpl in Ho; lia)) | (let E0 := fresh "E0" in intro E0; cbv in E0; discriminate E0)
    | rewrite Pregmap.gso by discriminate; rewrite Pregmap.gss; unfold Genv.symbol_address; first [rewrite (T8Cons.sym_recv Hp) | rewrite (T8Cons.sym_yield Hp)]; reflexivity
    | rewrite Pregmap.gss; rewrite HPC; reflexivity
    | simpl in Ho; lia
    | (let Hc := fresh "Hc" in intro Hc; simpl in Ho; lia)
    | exact N ].

  Theorem Hinv_consW o ins rs m rs1 m1 :
    rs PC = Vptr bmain o -> nth_error (fn_code fmain) (Z.to_nat (Ptrofs.unsigned o)) = Some ins ->
    InvC rs m -> exec_instr ge fmain ins rs m = Next rs1 m1 -> InvC rs1 m1.
  Proof.
    intros HPC Hn [V [P N]] Hex.
    destruct P as [(o' & HP & H0 & H5 & H11) | (bs & Hbs & HP & _)].
    2: { rewrite HPC in HP. inversion HP. congruence. }
    rewrite HPC in HP. inversion HP. subst o'. clear HP.
    pose proof (Ptrofs.unsigned_range o) as Hr.
    assert (Hmod: Ptrofs.modulus = 4294967296) by (apply ptrofs_modulus32; exact Hp).
    remember (Z.to_nat (Ptrofs.unsigned o)) as k eqn:Ek.
    assert (Ho: Ptrofs.unsigned o = Z.of_nat k) by (rewrite Ek; rewrite Z2Nat.id; lia).
    clear Ek.
    destruct k as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|k]]]]]]]]]]]]]]].
    (* 0 Pallocframe *)
    - inst Hn. cbn [exec_instr] in Hex. destruct (Mem.alloc m 0 16) as [mm stk] eqn:Ea.
      unfold Mptr in Hex. assert (EM: (if Archi.ptr64 then Mint64 else Mint32) = Mint32) by (rewrite Hp; reflexivity); rewrite EM in Hex.
      match type of Hex with context [Mem.storev ?c ?mm0 ?a0 ?v0] => destruct (Mem.storev c mm0 a0 v0) as [m2|] eqn:Es end; [|discriminate Hex].
      inversion Hex. subst. clear Hex. cbn [Val.offset_ptr Mem.storev] in Es. match type of Es with context [if ?c then _ else None] => destruct c as [Hz|Hz] end; cbn iota in Es; [|discriminate Es].
      assert (Hnb4: Mem.nextblock m = 4%positive) by (apply H0; simpl in Ho; lia).
      destruct (T8ConfW.noWP_cons_alloc2 m mm stk V Hnb4 N Ea) as (_ & Vm & Nm).
      eapply inv_next.
      + exact (T8Cons.Vinv_store _ _ _ _ _ _ Vm Es).
      + rewrite (Mem.nextblock_store _ _ _ _ _ _ Es).
        pose proof (Mem.nextblock_alloc _ _ _ _ _ Ea) as Hn1. rewrite Hnb4 in Hn1. rewrite Hn1. reflexivity.
      + repeat (rewrite Pregmap.gso by discriminate). exact HPC.
      + simpl in Ho. lia.
      + hx_none Ho.
      + exact (T8ConfW.noWP_cons_store _ _ _ _ _ _ Nm Es).
    - inst Hn; store_case Hex Es V H5 HPC Ho N.        (* 1 Psw *)
    - inst Hn; pure_case Hex V H5 HPC Ho N.         (* 2 Pcfi_rel_offset *)
    - inst Hn; pure_case Hex V H5 HPC Ho N.         (* 3 Plabel *)
    - inst Hn; pure_case Hex V H5 HPC Ho N.         (* 4 Paddiw *)
    - inst Hn; call_case Hex V H5 HPC Ho N T8Cons.brecv.   (* 5 Pjal_s recv *)
    - inst Hn; pure_case Hex V H5 HPC Ho N.         (* 6 Paddiw *)
    - inst Hn; branch_case Hex V H5 HPC Ho N 2%positive 13.   (* 7 Pbeqw *)
    - (* 8 Pluiw X11 *)
      inst Hn. cbn [exec_instr] in Hex. inversion Hex. subst. clear Hex.
      eapply inv_next; [ exact V | exact (H5 ltac:(simpl in Ho; lia)) | repeat (rewrite Pregmap.gso by discriminate); exact HPC | simpl in Ho; lia
                       | intros _; unfold nextinstr; rewrite Pregmap.gso by discriminate; rewrite Pregmap.gss; eexists; reflexivity
                       | exact N ].
    - (* 9 Paddiw X11 X11 *)
      inst Hn. cbn [exec_instr] in Hex. inversion Hex. subst. clear Hex.
      eapply inv_next; [ exact V | exact (H5 ltac:(simpl in Ho; lia)) | repeat (rewrite Pregmap.gso by discriminate); exact HPC | simpl in Ho; lia
                       | intros _; destruct (H11 ltac:(simpl in Ho; lia)) as [n Hn']; unfold nextinstr; rewrite Pregmap.gso by discriminate;
                         rewrite Pregmap.gss; cbn; rewrite Hn'; eexists; reflexivity
                       | exact N ].
    - (* 10 Pslliw X12 X10 *)
      inst Hn. cbn [exec_instr] in Hex. inversion Hex. subst. clear Hex.
      eapply inv_next; [ exact V | exact (H5 ltac:(simpl in Ho; lia)) | repeat (rewrite Pregmap.gso by discriminate); exact HPC | simpl in Ho; lia
                       | intros _; destruct (H11 ltac:(simpl in Ho; lia)) as [n Hn']; unfold nextinstr; rewrite Pregmap.gso by discriminate;
                         rewrite Pregmap.gso by discriminate; exists n; exact Hn'
                       | exact N ].
    - (* 11 Psw X12 X11 : adresse entière, bloqué *)
      inst Hn. destruct (H11 ltac:(simpl in Ho; lia)) as [n Hn'].
      cbn [exec_instr] in Hex. unfold exec_store in Hex. rewrite Hn' in Hex. cbn in Hex. discriminate Hex.
    - inst Hn; pure_case Hex V H5 HPC Ho N.         (* 12 Plabel *)
    - inst Hn; call_case Hex V H5 HPC Ho N T8Cons.byield.  (* 13 Pjal_s yield *)
    - inst Hn; jump_case Hex V H5 HPC Ho N 9%positive 4.     (* 14 Pj_l *)
    - cbn in Hn; destruct k; discriminate Hn.
  Qed.
End CInv.

Print Assumptions Hinv_consW.
Print Assumptions inv_ret.
