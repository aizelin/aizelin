(** * Pont « aucune interruption, aucun trigger » entre [try_step] et [sail_step]

    [SailStepA.sail_step] omet, dans [try_step] et [run_hart_active] (step.sail l. 270, 273, 281, 130-137), [update_mip], les triggers et la prise d'une interruption
    ([dispatchInterrupt] est dans la sortie Rocq du modèle).  Ce fichier démontre que ces omissions sont sans effet SOUS DEUX HYPOTHÈSES écrites avec les fonctions du modèle :

    - [Hmip : run (update_mip tt) st = Some (tt, st)] : [mip] est déjà ce que la plateforme lui donne ;
    - [Hirq : forall b, run (dispatchInterrupt (st cur_privilege)) (supd st minstret_increment b) = Some (None, supd st minstret_increment b)] : aucune interruption n'est prise
      (au pas de [try_step], [minstret_increment] vient d'être écrit par [sail_pro], d'où le [supd]).

    Les triggers sont sans condition : [Ext_Sdtrig] n'est pas activée ([ce_Sdtrig]), [find_highest_priority_pending_trigger] et [match_memory_trigger_before] rendent [None].

    [try_pre] est le fragment de [try_step] / [run_hart_active] qui précède le fetch (état actif) ; [try_pre_reduit] : sous [Hmip] et [Hirq], [try_pre] rend « poursuivre » et laisse l'état
    d'après [sail_pro] ; donc [try_pre >>= fun go => if go then K else ...] se réduit à [sail_pro >> K], et [sail_step] (dont la queue est [K]) est le pas complet de [try_step] pour l'état actif.
    Un énoncé [sail_step_*] s'applique ainsi au pas de [try_step] exactement quand [Hmip] et [Hirq] valent à l'état de départ (et que le fetch, l'exécution et les omissions listées dans
    [SailStepA] se passent comme supposé).  [Hirq] s'écrit sans le modèle de plateforme en mode Machine quand [mstatus.MIE] = 0 : [no_irq_M_MIE0].

    Axiomes : ceux de [SailStepA]. *)

Set Default Timeout 600.
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.FreeMonad riscv.Utility.Monads.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailMret Aizelin.Sail.SailTrap Aizelin.Sail.SailStepA.
Import Defs.
Local Open Scope Z_scope.

Lemma run_find_trigger_none (p: Privilege) (st: sstate) : run (find_highest_priority_pending_trigger p) st = Some (None, st).
Proof. unfold find_highest_priority_pending_trigger. rewrite ce_Sdtrig. cbn. reflexivity. Qed.

Lemma run_match_trigger_before_none (p: Privilege) (pl: MemoryTriggerPayload) (st: sstate) :
  run (match_memory_trigger_before p pl) st = Some (None, st).
Proof. unfold match_memory_trigger_before. rewrite ce_Sdtrig. cbn. reflexivity. Qed.

(** Le fragment de [try_step] / [run_hart_active] avant le fetch : [update_mip], [minstret_increment], triggers, interruption, trigger de fetch.  [true] = poursuivre vers le fetch. *)
Definition try_pre : M bool :=
  update_mip tt >>
  (sail_pro >>
  (read_reg cur_privilege >>= fun p =>
   find_highest_priority_pending_trigger p >>= fun t =>
   match t with
   | Some _ => returnM false
   | None =>
       dispatchInterrupt p >>= fun d =>
       match d with
       | Some _ => returnM false
       | None =>
           read_reg PC >>= fun pc =>
           match_memory_trigger_before p (TriggerFetchAddr pc) >>= fun t2 =>
           match t2 with Some _ => returnM false | None => returnM true end
       end
   end)).

Lemma try_pre_reduit (st: sstate) :
  run (update_mip tt) st = Some (tt, st) ->
  (forall b, run (dispatchInterrupt (st cur_privilege)) (supd st minstret_increment b) = Some (None, supd st minstret_increment b)) ->
  exists b, run sail_pro st = Some (tt, supd st minstret_increment b) /\ run try_pre st = Some (true, supd st minstret_increment b).
Proof.
  intros Hmip Hirq. destruct (run_pro st) as (b & Hp). exists b. split; [exact Hp|].
  unfold try_pre. rewrite run_bind0, Hmip. cbv iota beta. rewrite run_bind0, Hp. cbv iota beta.
  rewrite run_bind, run_rd. cbv iota beta. rewrite run_bind, run_find_trigger_none. cbv iota beta.
  assert (Hc: supd st minstret_increment b cur_privilege = st cur_privilege) by (apply supd_other; discriminate).
  rewrite Hc. rewrite run_bind, (Hirq b). cbv iota beta.
  rewrite run_bind, run_rd. cbv iota beta. rewrite run_bind, run_match_trigger_before_none. cbv iota beta.
  rewrite run_ret. reflexivity.
Qed.

(** Corollaire : sous les deux hypothèses, [try_pre] suivi de la suite se réduit à [sail_pro] suivi de la suite. *)
Lemma try_pre_suite {A} (K: M A) (x: A) (st: sstate) :
  run (update_mip tt) st = Some (tt, st) ->
  (forall b, run (dispatchInterrupt (st cur_privilege)) (supd st minstret_increment b) = Some (None, supd st minstret_increment b)) ->
  run (try_pre >>= fun go => if go then K else returnM x) st = run (sail_pro >> K) st.
Proof.
  intros Hmip Hirq. destruct (try_pre_reduit st Hmip Hirq) as (b & Hp & Ht).
  rewrite run_bind, Ht. cbv iota beta. rewrite run_bind0, Hp. reflexivity.
Qed.

(** Condition explicite en mode Machine : [mstatus.MIE] = 0 suffit pour [Hirq] (aucun des trois niveaux d'interruption n'est ouvert), quel que soit l'état des lignes d'interruption de la plateforme. *)
Lemma ce_S_false : currentlyEnabled Ext_S = returnM false. Proof. reflexivity. Qed.
Lemma ce_Sscofpmf_false : currentlyEnabled Ext_Sscofpmf = returnM false. Proof. reflexivity. Qed.
Lemma ce_H_false : currentlyEnabled Ext_H = returnM false. Proof. reflexivity. Qed.

Lemma run_retm {A} (a: A) (st: sstate) : run (returnm a) st = Some (a, st). Proof. reflexivity. Qed.
Lemma run_rd_sig_meip (st: sstate) : run (read_reg sig_meip : M (mword 1)) st = Some (st sig_meip, st). Proof. reflexivity. Qed.
Lemma run_rd_sig_seip (st: sstate) : run (read_reg sig_seip : M (mword 1)) st = Some (st sig_seip, st). Proof. reflexivity. Qed.
Lemma run_rd_sig_ssip (st: sstate) : run (read_reg sig_ssip : M (mword 1)) st = Some (st sig_ssip, st). Proof. reflexivity. Qed.
Lemma run_rd_sig_hgeip (st: sstate) : run (read_reg sig_hgeip : M (mword 32)) st = Some (st sig_hgeip, st). Proof. reflexivity. Qed.

Lemma no_irq_M_MIE0 (st: sstate) (v: Arch.reg_type minstret_increment) :
  st cur_privilege = Machine -> eq_vec (_get_Mstatus_MIE (st mstatus)) (('b"1") : mword 1) = false ->
  run (dispatchInterrupt (st cur_privilege)) (supd st minstret_increment v) = Some (None, supd st minstret_increment v).
Proof.
  intros Hc Hm. rewrite Hc.
  set (st1 := supd st minstret_increment v).
  assert (Hms: st1 mstatus = st mstatus) by (unfold st1; apply supd_other; discriminate).
  unfold dispatchInterrupt, getPendingSet, read_mip, external_interrupts_pending, sig_external_interrupts_pending, supervisor_software_interrupt_pending, sig_supervisor_software_interrupt_pending, supported_interrupts_mask.
  rewrite ?ce_S_false, ?ce_Sscofpmf_false, ?ce_H_false.
  assert (Hm': eq_vec (_get_Mstatus_MIE (st mstatus)) (MachineWord.MachineWord.N_to_word 1 (1 + 0)) = false) by exact Hm.
  Ltac rr := repeat first [ rewrite run_bind | rewrite run_retm | rewrite run_ret | rewrite run_rd | rewrite run_rd32 | rewrite run_rd64 | rewrite run_rd64' | rewrite run_rd_sig_meip | rewrite run_rd_sig_seip | rewrite run_rd_sig_ssip | rewrite run_rd_sig_hgeip | rewrite run_ret_bind ]; cbv beta iota.
  Ltac gg := repeat match goal with
    | |- context [generic_eq ?a ?b] => let e := eval cbv in (generic_eq a b) in change (generic_eq a b) with e
    | |- context [generic_neq ?a ?b] => let e := eval cbv in (generic_neq a b) in change (generic_neq a b) with e end; cbv beta iota.
  Ltac rr2 := unfold or_boolM, and_boolM; rr; gg; rr.
  rr. destruct plat_have_sig; rr2; (rewrite Hms, Hm; cbv beta iota; rr2; rr2).
  all: (cbv beta iota delta [andb orb]; reflexivity).
Qed.
