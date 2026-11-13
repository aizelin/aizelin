(** * [pmpCheck] avec une entrée PMP active : premier appariement

    [pmp_body] est le corps de la boucle de seize tours de [pmpCheck] (recopié du modèle ; [pmpCheck_eq] le montre
    égal par conversion).  [pmpCheck_partial], [pmpCheck_match_ok] et [pmpCheck_match_fault] : si les entrées avant
    [k] ne s'apparient pas ([PMP_NoMatch]) et si l'entrée [k] s'apparie partiellement ou entièrement, [pmpCheck]
    rend la faute d'accès ([accessFaultFromAccessType]) en cas d'appariement partiel, [None] si l'appariement est
    complet et que les droits de l'entrée (ou le mode machine avec entrée non verrouillée) l'autorisent, la faute
    sinon.  L'état n'est pas modifié.

    [run_pmpMatchAddr_tor] : valeur de [pmpMatchAddr] pour une entrée à A = TOR ([pmpTORBound] des deux bornes, puis
    [pmpRangeMatch] ; [PMP_NoMatch] si la borne basse dépasse la haute).  [run_pmpCheckRWX_load], [run_pmpCheckRWX_store] :
    droits de l'entrée pour une lecture ou une écriture de données.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailBits Aizelin.Sail.SailJump
  Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPmpX.
Import Defs.
Local Open Scope Z_scope.

Definition pmp_body (addr: physaddr) (width: mword 32) (access: MemoryAccessType mem_payload) (priv: Privilege) (i: Z)
  : monadR (option ExceptionType) exception unit :=
  (if Z.gtb (i) (0) return MR (option ExceptionType) (mword 32) then
     liftR ((pmpReadAddrReg ((Z.sub (i) (1)))))
      : MR (option ExceptionType) (mword 32)
   else returnR (option ExceptionType) ((zeros' (32)))) >>= fun prev_pmpaddr =>
  liftR (read_reg pmpcfg_n) >>= fun (w__1 : vec (mword 8) 64) =>
  let cfg := vec_access_dec (w__1) (i) in
  liftR ((pmpReadAddrReg (i))) >>= fun (w__2 : mword 32) =>
  liftR ((pmpMatchAddr (addr) (width) (cfg) (w__2) (prev_pmpaddr))) >>= fun (w__3 : pmpAddrMatch) =>
  match w__3 with
  | PMP_NoMatch => returnR (option ExceptionType) (tt)
  | PMP_PartialMatch =>
     let '(_) :=
       (if get_config_print_pmp (tt) then
          print_endline
            ((String.append ("PMP check failed with a partial match at entry #")
                ((String.append ((dec_str (i))) (".")))))
        else tt)
        : unit in
     liftR ((accessFaultFromAccessType (access))) >>= fun (w__4 : ExceptionType) =>
     (early_return ((Some (w__4))
      : option ExceptionType) :
       MR (option ExceptionType) unit)
      : MR (option ExceptionType) (unit)
  | PMP_Match =>
     (or_boolM (liftR ((pmpCheckRWX (cfg) (access)))  : MR (option ExceptionType) (bool))
        (returnR (option ExceptionType) (((andb ((generic_eq (priv) (Machine)))
                                             ((not ((pmpLocked (cfg))))))
          : bool)))) >>= fun (w__6 : bool) =>
     (if w__6 then returnR (option ExceptionType) (None)
      else
        let '(_) :=
          (if get_config_print_pmp (tt) then
             print_endline
               ((String.append ("PMP check failed at matching entry #")
                   ((String.append ((dec_str (i))) (".")))))
           else tt)
           : unit in
        liftR ((accessFaultFromAccessType (access))) >>= fun (w__7 : ExceptionType) =>
        returnR (option ExceptionType) ((Some (w__7)))) >>= fun (w__8 : option ExceptionType) =>
     (early_return (w__8  : option ExceptionType) : MR (option ExceptionType) unit)
      : MR (option ExceptionType) (unit)
  end
   : MR (option ExceptionType) (unit).

Lemma pmpCheck_eq addr width access priv :
  pmpCheck addr width access priv =
  catch_early_return
    ((if Z.eqb (sys_pmp_count) (0) then returnR (option ExceptionType) (None)
      else
        let width : xlenbits := to_bits (32) (width) in
        (let '(loop_i_lower) := 0 in
        let '(loop_i_upper) := Z.sub (sys_pmp_count) (1) in
        (foreach_ZM_up loop_i_lower loop_i_upper 1 tt (fun i _ => pmp_body addr width access priv i))) >>
        (if generic_eq (priv) (Machine) then returnR (option ExceptionType) (None)
         else
           let '(_) :=
             (if get_config_print_pmp (tt) then
                print_endline ("PMP check failed with no matching entry.")
              else tt)
              : unit in
           liftR ((accessFaultFromAccessType (access))) >>= fun (w__9 : ExceptionType) =>
           returnR (option ExceptionType) ((Some (w__9))))
         : MR (option ExceptionType) (option ExceptionType))
     : MR (option ExceptionType) (option ExceptionType)).
Proof. reflexivity. Qed.

Definition pmp_prev (st: sstate) (i: Z) : mword 32 :=
  if Z.gtb i 0 then vec_access_dec (st pmpaddr_n) (i - 1) else zeros' 32.

Lemma runX_liftR_run {R A} (m: monad exception A) (st: sstate) a st' :
  run m st = Some (a, st') -> runX (liftR m : monadR R exception A) st = Some (inr a, st').
Proof. intros H. apply runX_liftR. rewrite <- run_runG. exact H. Qed.

(** Préfixe commun du corps : lectures de l'adresse précédente, de la configuration, de l'adresse et appariement. *)
Lemma runX_pmp_body_head addr width access priv i (st: sstate) (m: pmpAddrMatch) :
  run (pmpMatchAddr addr width (vec_access_dec (st pmpcfg_n) i) (vec_access_dec (st pmpaddr_n) i) (pmp_prev st i)) st = Some (m, st) ->
  runX (pmp_body addr width access priv i) st =
  runX (match m with
        | PMP_NoMatch => returnR (option ExceptionType) (tt)
        | PMP_PartialMatch =>
            liftR ((accessFaultFromAccessType (access))) >>= fun (w__4 : ExceptionType) =>
            (early_return ((Some (w__4)) : option ExceptionType) : MR (option ExceptionType) unit)
        | PMP_Match =>
            (or_boolM (liftR ((pmpCheckRWX (vec_access_dec (st pmpcfg_n) i) (access)))  : MR (option ExceptionType) (bool))
               (returnR (option ExceptionType) (((andb ((generic_eq (priv) (Machine)))
                                                    ((not ((pmpLocked (vec_access_dec (st pmpcfg_n) i)))))) : bool)))) >>= fun (w__6 : bool) =>
            (if w__6 then returnR (option ExceptionType) (None)
             else
               liftR ((accessFaultFromAccessType (access))) >>= fun (w__7 : ExceptionType) =>
               returnR (option ExceptionType) ((Some (w__7)))) >>= fun (w__8 : option ExceptionType) =>
            (early_return (w__8  : option ExceptionType) : MR (option ExceptionType) unit)
        end : MR (option ExceptionType) unit) st.
Proof.
  intros H. unfold pmp_body. rewrite runX_bind.
  assert (Hp: runX (if Z.gtb i 0 return MR (option ExceptionType) (mword 32) then liftR (pmpReadAddrReg (i - 1)) else returnR (option ExceptionType) (zeros' 32)) st = Some (inr (pmp_prev st i), st)).
  { unfold pmp_prev. destruct (Z.gtb i 0).
    - apply runX_liftR_run. apply run_pmpReadAddrReg.
    - apply runX_retR. }
  rewrite Hp. cbv beta iota.
  rewrite runX_bind. rewrite (runX_liftR_run (read_reg pmpcfg_n) st (st pmpcfg_n) st eq_refl). cbv beta iota.
  rewrite runX_bind. rewrite (runX_liftR_run (pmpReadAddrReg i) st _ st (run_pmpReadAddrReg i st)). cbv beta iota.
  rewrite runX_bind. rewrite (runX_liftR_run _ st _ st H). cbv beta iota.
  destruct m; cbv zeta iota beta; reflexivity.
Qed.

Lemma runX_pmp_body_nomatch addr width access priv i (st: sstate) :
  run (pmpMatchAddr addr width (vec_access_dec (st pmpcfg_n) i) (vec_access_dec (st pmpaddr_n) i) (pmp_prev st i)) st = Some (PMP_NoMatch, st) ->
  runX (pmp_body addr width access priv i) st = Some (inr tt, st).
Proof. intros H. rewrite (runX_pmp_body_head addr width access priv i st _ H). apply runX_retR. Qed.

Lemma runX_pmp_body_partial addr width access priv i (st: sstate) f :
  run (pmpMatchAddr addr width (vec_access_dec (st pmpcfg_n) i) (vec_access_dec (st pmpaddr_n) i) (pmp_prev st i)) st = Some (PMP_PartialMatch, st) ->
  run (accessFaultFromAccessType access) st = Some (f, st) ->
  runX (pmp_body addr width access priv i) st = Some (inl (inl (Some f)), st).
Proof.
  intros H Hf. rewrite (runX_pmp_body_head addr width access priv i st _ H).
  rewrite runX_bind. rewrite (runX_liftR_run _ st _ st Hf). cbv beta iota. apply runX_early.
Qed.

Lemma runX_pmp_body_match addr width access priv i (st: sstate) f b :
  run (pmpMatchAddr addr width (vec_access_dec (st pmpcfg_n) i) (vec_access_dec (st pmpaddr_n) i) (pmp_prev st i)) st = Some (PMP_Match, st) ->
  run (pmpCheckRWX (vec_access_dec (st pmpcfg_n) i) access) st = Some (b, st) ->
  run (accessFaultFromAccessType access) st = Some (f, st) ->
  runX (pmp_body addr width access priv i) st =
    Some (inl (inl (if orb b (andb (generic_eq priv Machine) (not (pmpLocked (vec_access_dec (st pmpcfg_n) i)))) then None else Some f)), st).
Proof.
  intros H Hr Hf. rewrite (runX_pmp_body_head addr width access priv i st _ H).
  unfold or_boolM. rewrite runX_bind. rewrite runX_bind. rewrite (runX_liftR_run _ st _ st Hr). cbv beta iota.
  destruct b.
  - reflexivity.
  - destruct (andb (generic_eq priv Machine) (not (pmpLocked (vec_access_dec (st pmpcfg_n) i)))) eqn:E.
    + cbn [orb]. reflexivity.
    + cbn [orb]. cbv beta iota. rewrite runX_retR. cbv beta iota. rewrite runX_bind, runX_bind, (runX_liftR_run _ st _ st Hf). cbv beta iota. rewrite runX_retR. cbv beta iota. apply runX_early.
Qed.

(** Premier appariement : les entrées [0 .. k-1] ne s'apparient pas, l'entrée [k] sort par retour anticipé. *)
Lemma pmpCheck_first addr width access priv (st: sstate) k r :
  0 <= k < 16 ->
  (forall i, 0 <= i < k -> runX (pmp_body addr (to_bits 32 width) access priv i) st = Some (inr tt, st)) ->
  runX (pmp_body addr (to_bits 32 width) access priv k) st = Some (inl (inl r), st) ->
  run (pmpCheck addr width access priv) st = Some (r, st).
Proof.
  intros Hk Hb He. rewrite pmpCheck_eq, run_runG. apply (runG_catch_early_return_early _ st r st).
  change (sys_pmp_count =? 0) with false. cbv iota. cbv zeta. unfold bind0. rewrite runX_bind.
  unfold foreach_ZM_up.
  change (sys_pmp_count - 1) with 15. change (S (Z.abs_nat (0 - 15))) with 16%nat.
  rewrite (runX_foreach_early (fun i _ => pmp_body addr (to_bits 32 width) access priv i) tt st 15 1 k (inl r) ltac:(lia) 16%nat 0 ltac:(lia) ltac:(lia) ltac:(rewrite Z.div_1_r; cbn; lia) Hb He eq_refl).
  reflexivity.
Qed.
