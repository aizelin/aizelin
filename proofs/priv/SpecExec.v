(** * Spécification exécutable : le pas [run1] de la plateforme privilégiée, calculé

    La plateforme privilégiée ([PrivPlatform.v]) donne la sémantique d'un pas comme un transformateur de
    prédicats : [sat_step_irq b (run1 RV32IM) s P] dit que toute issue du pas depuis [s] vérifie [P].  Ce fichier
    en donne une version calculable, primitive par primitive ([exec_action] au niveau de [MinimalMMIO],
    [exec_priv] pour la plateforme privilégiée, [exec_aprim] avec les métriques), l'interprète de la monade libre
    ([exec_free]) et le pas complet, interruptions comprises ([exec_step]).

    Chaque niveau est relié à la spécification dans les deux sens :
    - [*_sound] : si le calcul rend un résultat, la spécification l'autorise et n'échoue pas (toute
      postcondition vraie de ce résultat est garantie par la spécification) ;
    - [*_outcome] : ce que la spécification garantit de toutes ses issues vaut pour le résultat calculé.
    Le calcul refuse ([OStuck]) ce qu'il ne sait pas faire : lecture MMIO (non déterministe), fetch hors des
    adresses exécutables, accès hors RAM et hors MMIO, primitive sans sémantique, trap que [trap_ok] refuse.

    Usage : rejouer une trace du processeur (Aizelin Lab) contre la spécification elle-même
    ([verif/spec/], [scripts/spec-check.sh]).  Axiomes : aucun attendu. *)

From Coq Require Import ZArith List String Bool.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.Primitives.
Require Import riscv.Spec.CSRField.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.Memory.
Require Import processor.DecodeValid processor.PmpSpec processor.PrivPlatform.

Local Open Scope Z_scope.
Local Open Scope bool_scope.

Inductive outcome {R S: Type} : Type :=
| ONormal (r: R) (s: S)
| OEarly (s: S)
| OStuck (why: string).
Arguments outcome : clear implicits.

(** [trap_ok] en booléen. *)
Definition trap_okb (r: PrivRegs) : bool :=
  (Z.eqb r.(r_mtval) 0 && (Z.eqb r.(r_mcc) 2 || Z.eqb r.(r_mcc) 3 || Z.eqb r.(r_mcc) 8 || Z.eqb r.(r_mcc) 11))
  || (Z.eqb r.(r_mcc) 0 && negb (Z.eqb (r.(r_mtval) mod 4) 0))
  || (Z.eqb r.(r_mcc) 2 && negb (memop r.(r_mtval))).

Lemma trap_okb_spec r : trap_okb r = true -> trap_ok r.
Proof.
  unfold trap_okb, trap_ok.
  destruct (Z.eqb_spec (r_mtval r) 0), (Z.eqb_spec (r_mcc r) 2), (Z.eqb_spec (r_mcc r) 3),
    (Z.eqb_spec (r_mcc r) 8), (Z.eqb_spec (r_mcc r) 11), (Z.eqb_spec (r_mcc r) 0),
    (Z.eqb_spec (r_mtval r mod 4) 0), (memop (r_mtval r)); cbn; intros H; try discriminate; intuition.
Qed.

Section Exec.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Registers: map.map Register word}.

  (** ** Niveau [MinimalMMIO] (plateforme FE310 : [FE310_mmio]) *)
  Definition isMMIOAddrB (a: word) : bool :=
    let z := Zmod.unsigned a in
    ((0x00020000 <=? z) && (z <? 0x00022000)) || ((0x10008000 <=? z) && (z <? 0x10010000)) ||
    ((0x10012000 <=? z) && (z <? 0x10013000)) || ((0x10013000 <=? z) && (z <? 0x10014000)) ||
    ((0x10024000 <=? z) && (z <? 0x10025000)).

  Lemma isMMIOAddrB_spec a : isMMIOAddrB a = true -> isMMIOAddr a.
  Proof.
    unfold isMMIOAddrB. intros H. cbv [isMMIOAddr FE310_mmio isOTP isPRCI isGPIO0 isUART0 isSPI1].
    repeat rewrite Bool.orb_true_iff in H. repeat rewrite Bool.andb_true_iff in H.
    rewrite !Z.leb_le, !Z.ltb_lt in H. tauto.
  Qed.

  Definition isMMIOAlignedB (n: nat) (a: word) : bool := Nat.eqb n 4 && Z.eqb (Zmod.unsigned a mod 4) 0.

  Lemma isMMIOAlignedB_spec n a : isMMIOAlignedB n a = true -> isMMIOAligned n a.
  Proof.
    unfold isMMIOAlignedB. intros H. apply Bool.andb_true_iff in H. destruct H as [H1 H2].
    cbv [isMMIOAligned FE310_mmio]. split; [apply Nat.eqb_eq; exact H1 | apply Z.eqb_eq; exact H2].
  Qed.

  Definition exec_load (n: nat) (c: SourceType) (a: word) (mach: RiscvMachine) :
      outcome (bits (8 * Z.of_nat n)) RiscvMachine :=
    if (match c with Fetch => negb (isXAddr4B a mach.(getXAddrs)) | _ => false end)
    then OStuck "lecture d'instruction hors des adresses exécutables"
    else match Memory.load_bytes n mach.(getMem) a with
         | Some v => ONormal v mach
         | None => OStuck "lecture hors de la RAM (MMIO, non déterministe)"
         end.

  Definition exec_store (n: nat) (c: SourceType) (a: word) (v: bits (8 * Z.of_nat n)) (mach: RiscvMachine) :
      outcome unit RiscvMachine :=
    match Memory.store_bytes n mach.(getMem) a v with
    | Some m => ONormal tt (RiscvMachine.withXAddrs (invalidateWrittenXAddrs n a mach.(getXAddrs)) (RiscvMachine.withMem m mach))
    | None =>
        if isMMIOAddrB a && isMMIOAlignedB n a
        then ONormal tt (RiscvMachine.withXAddrs (invalidateWrittenXAddrs n a mach.(getXAddrs))
                                    (RiscvMachine.withLogItem (@mmioStoreEvent _ _ _ a n v) mach))
        else OStuck "écriture hors de la RAM et hors des adresses MMIO"
    end.

  Definition exec_action (p: riscv_primitive) (mach: RiscvMachine) : outcome (primitive_result p) RiscvMachine :=
    match p as p0 return outcome (primitive_result p0) RiscvMachine with
    | GetRegister reg => ONormal (MinimalMMIO.getReg mach.(getRegs) reg) mach
    | SetRegister reg v => ONormal tt (RiscvMachine.withRegs (MinimalMMIO.setReg reg v mach.(getRegs)) mach)
    | GetPC => ONormal mach.(getPc) mach
    | SetPC newPC => ONormal tt (RiscvMachine.withNextPc newPC mach)
    | LoadByte c a => exec_load 1 c a mach
    | LoadHalf c a => exec_load 2 c a mach
    | LoadWord c a => exec_load 4 c a mach
    | LoadDouble c a => exec_load 8 c a mach
    | StoreByte c a v => exec_store 1 c a v mach
    | StoreHalf c a v => exec_store 2 c a v mach
    | StoreWord c a v => exec_store 4 c a v mach
    | StoreDouble c a v => exec_store 8 c a v mach
    | StartCycle => ONormal tt (RiscvMachine.withNextPc (Zmod.add mach.(getPc) 4) mach)
    | EndCycleNormal => ONormal tt (MinimalMMIO.updatePc mach)
    | EndCycleEarly _ => OEarly (MinimalMMIO.updatePc mach)
    | LeakEvent e => ONormal tt (RiscvMachine.withLeakageEvent e mach)
    | _ => OStuck "primitive sans sémantique dans MinimalMMIO"
    end.

  (** Le résultat d'un calcul, vu par une paire de postconditions. *)
  Definition holds {R S} (o: outcome R S) (postF: R -> S -> Prop) (postA: S -> Prop) : Prop :=
    match o with ONormal r s => postF r s | OEarly s => postA s | OStuck _ => False end.
  Definition holds_if {R S} (o: outcome R S) (postF: R -> S -> Prop) (postA: S -> Prop) : Prop :=
    match o with ONormal r s => postF r s | OEarly s => postA s | OStuck _ => True end.

  Ltac exec_cases :=
    repeat match goal with
      | c: SourceType |- _ => destruct c
      | |- context [isXAddr4B ?a ?x] => destruct (isXAddr4B a x) eqn:?
      | |- context [coqutil.Map.Memory.load_Z ?m ?a ?n] => destruct (coqutil.Map.Memory.load_Z m a n) eqn:?
      | |- context [Memory.store_bytes ?n ?m ?a ?v] => destruct (Memory.store_bytes n m a v) eqn:?
      | |- context [isMMIOAddrB ?a && isMMIOAlignedB ?n ?b] => destruct (isMMIOAddrB a && isMMIOAlignedB n b) eqn:?
      end.

  Lemma exec_action_sound p mach postF postA :
    holds (exec_action p mach) postF postA -> interpret_action p mach postF postA.
  Proof.
    destruct p; cbn [exec_action interpret_action holds]; try (intros H; exact H); try (intros [ ]);
      cbv [exec_load exec_store store nonmem_store holds]; exec_cases; cbn; intros H; try contradiction;
      try (split; [intros; first [discriminate | apply isXAddr4B_holds; assumption] | exact H]);
      try exact H;
      try (match goal with E: (isMMIOAddrB _ && isMMIOAlignedB _ _) = true |- _ =>
             apply Bool.andb_true_iff in E; destruct E as [E1 E2];
             split; [apply isMMIOAddrB_spec; exact E1 | split; [apply isMMIOAlignedB_spec; exact E2 | exact H]] end).
  Qed.

  Lemma exec_action_outcome p mach postF postA :
    interpret_action p mach postF postA -> holds_if (exec_action p mach) postF postA.
  Proof.
    destruct p; cbn [exec_action interpret_action holds_if]; try (intros H; exact H); try (intros _; exact I);
      cbv [exec_load exec_store store nonmem_store holds_if]; exec_cases; cbn; intros H; try exact I;
      try (destruct H as [_ H]; exact H); try exact H;
      try (destruct H as (_ & _ & H); exact H).
  Qed.

  (** ** Plateforme privilégiée *)
  Definition lift (s: PrivMachine) {R} (o: outcome R RiscvMachine) : outcome R PrivMachine :=
    match o with
    | ONormal r b => ONormal r (withBase b s)
    | OEarly b => OEarly (withBase b s)
    | OStuck w => OStuck w
    end.

  Definition exec_priv (p: riscv_primitive) (s: PrivMachine) : outcome (primitive_result p) PrivMachine :=
    match p as p0 return outcome (primitive_result p0) PrivMachine with
    | GetCSRField f =>
        match regs_get s.(pcsrs) f with Some v => ONormal v s | None => OStuck "champ de CSR inconnu" end
    | SetCSRField f v =>
        match regs_set s.(pcsrs) f v with
        | Some r => ONormal tt (mkPrivMachine s.(pbase) r s.(pmode))
        | None => OStuck "champ de CSR inconnu"
        end
    | GetPrivMode => ONormal s.(pmode) s
    | SetPrivMode m => ONormal tt (mkPrivMachine s.(pbase) s.(pcsrs) m)
    | EndCycleEarly _ => if trap_okb s.(pcsrs) then OEarly (finalize_trap s) else OStuck "trap refusé par trap_ok"
    | LoadByte src addr =>
        if pmp_gate src s.(pcsrs) s.(pmode) (ld_access src) (regToZ_unsigned addr) 1
        then lift s (exec_action (LoadByte src addr) s.(pbase)) else OEarly (pmp_fault s (ld_access src) addr)
    | LoadHalf src addr =>
        if pmp_gate src s.(pcsrs) s.(pmode) (ld_access src) (regToZ_unsigned addr) 2
        then lift s (exec_action (LoadHalf src addr) s.(pbase)) else OEarly (pmp_fault s (ld_access src) addr)
    | LoadWord src addr =>
        if pmp_gate src s.(pcsrs) s.(pmode) (ld_access src) (regToZ_unsigned addr) 4
        then lift s (exec_action (LoadWord src addr) s.(pbase)) else OEarly (pmp_fault s (ld_access src) addr)
    | StoreByte src addr v =>
        if pmp_gate src s.(pcsrs) s.(pmode) Store (regToZ_unsigned addr) 1
        then lift s (exec_action (StoreByte src addr v) s.(pbase)) else OEarly (pmp_fault s Store addr)
    | StoreHalf src addr v =>
        if pmp_gate src s.(pcsrs) s.(pmode) Store (regToZ_unsigned addr) 2
        then lift s (exec_action (StoreHalf src addr v) s.(pbase)) else OEarly (pmp_fault s Store addr)
    | StoreWord src addr v =>
        if pmp_gate src s.(pcsrs) s.(pmode) Store (regToZ_unsigned addr) 4
        then lift s (exec_action (StoreWord src addr v) s.(pbase)) else OEarly (pmp_fault s Store addr)
    | a0 => lift s (exec_action a0 s.(pbase))
    end.

  Lemma holds_lift s R (o: outcome R RiscvMachine) postF postA :
    holds (lift s o) postF postA <-> holds o (fun r b => postF r (withBase b s)) (fun b => postA (withBase b s)).
  Proof. destruct o; reflexivity. Qed.

  Lemma holds_if_lift s R (o: outcome R RiscvMachine) postF postA :
    holds_if (lift s o) postF postA <-> holds_if o (fun r b => postF r (withBase b s)) (fun b => postA (withBase b s)).
  Proof. destruct o; reflexivity. Qed.

  Lemma exec_priv_sound p s postF postA :
    holds (exec_priv p s) postF postA -> interpret_priv p s postF postA.
  Proof.
    destruct p; cbn [exec_priv interpret_priv];
      repeat match goal with
        | |- context [regs_get ?r ?f] => destruct (regs_get r f) eqn:?
        | |- context [regs_set ?r ?f ?v] => destruct (regs_set r f v) eqn:?
        | |- context [trap_okb ?r] => destruct (trap_okb r) eqn:?
        | |- context [pmp_gate ?a ?b ?c ?d ?e ?f] => destruct (pmp_gate a b c d e f) eqn:?
        end; cbn [holds]; intros H; try contradiction; try exact H;
      try (split; [apply trap_okb_spec; assumption | exact H]);
      try (apply exec_action_sound; apply holds_lift; exact H).
  Qed.

  Lemma exec_priv_outcome p s postF postA :
    interpret_priv p s postF postA -> holds_if (exec_priv p s) postF postA.
  Proof.
    destruct p; cbn [exec_priv interpret_priv];
      repeat match goal with
        | |- context [regs_get ?r ?f] => destruct (regs_get r f) eqn:?
        | |- context [regs_set ?r ?f ?v] => destruct (regs_set r f v) eqn:?
        | |- context [trap_okb ?r] => destruct (trap_okb r) eqn:?
        | |- context [pmp_gate ?a ?b ?c ?d ?e ?f] => destruct (pmp_gate a b c d e f) eqn:?
        end; cbn [holds_if]; intros H; try exact I; try exact H;
      try (destruct H as [_ H]; exact H);
      try (apply holds_if_lift; apply exec_action_outcome; exact H).
  Qed.

  (** ** Avec les métriques *)
  Definition exec_aprim (a: action) (s: MPrivMachine) : outcome (result a) MPrivMachine :=
    match exec_priv (snd a) (mkPrivMachine s.(mpbase).(MetricRiscvMachine.getMachine) s.(mpcsrs) s.(mpmode)) with
    | ONormal r p => ONormal r (rewrap a s p)
    | OEarly p => OEarly (rewrap a s p)
    | OStuck w => OStuck w
    end.

  Lemma exec_aprim_sound a s postF postA :
    holds (exec_aprim a s) postF postA -> interp_action_priv a s postF postA.
  Proof.
    unfold exec_aprim, interp_action_priv. intros H. apply exec_priv_sound.
    destruct (exec_priv (snd a) _); exact H.
  Qed.

  Lemma exec_aprim_outcome a s postF postA :
    interp_action_priv a s postF postA -> holds_if (exec_aprim a s) postF postA.
  Proof.
    unfold exec_aprim, interp_action_priv. intros H. apply exec_priv_outcome in H.
    destruct (exec_priv (snd a) _); exact H.
  Qed.

  (** ** La monade libre *)
  Fixpoint exec_free {T} (m: free action result T) (s: MPrivMachine) : outcome T MPrivMachine :=
    match m with
    | free.ret x => ONormal x s
    | free.act a k =>
        match exec_aprim a s with
        | ONormal r s' => exec_free (k r) s'
        | OEarly s' => OEarly s'
        | OStuck w => OStuck w
        end
    end.

  Lemma exec_free_sound {T} (m: free action result T) s postF postA :
    holds (exec_free m s) postF postA -> mcomp_sat_priv m s postF postA.
  Proof.
    revert s. induction m as [a k IH | x]; intros s H.
    - cbn [exec_free] in H. unfold mcomp_sat_priv. rewrite free.interpret_act.
      apply exec_aprim_sound.
      destruct (exec_aprim a s) as [r s' | s' | w]; cbn [holds] in *; [apply IH; exact H | exact H | exact H].
    - exact H.
  Qed.

  Lemma exec_free_outcome {T} (m: free action result T) s postF postA :
    mcomp_sat_priv m s postF postA -> holds_if (exec_free m s) postF postA.
  Proof.
    revert s. induction m as [a k IH | x]; intros s H.
    - unfold mcomp_sat_priv in H. rewrite free.interpret_act in H. apply exec_aprim_outcome in H.
      cbn [exec_free]. destruct (exec_aprim a s) as [r s' | s' | w]; cbn [holds_if] in *; [apply IH; exact H | exact H | exact I].
    - exact H.
  Qed.

  (** ** Le pas complet, interruptions comprises (fil du timer [b]) *)
  Definition irq_takenB (b: bool) (s: MPrivMachine) : bool :=
    irq_pend s.(mpcsrs) b &&
    match s.(mpmode) with User => true | Machine => Z.eqb s.(mpcsrs).(r_mie) 1 | _ => false end.

  Lemma irq_takenB_spec b s : irq_takenB b s = true <-> irq_taken b s.
  Proof.
    unfold irq_takenB, irq_taken, irq_takenR. rewrite Bool.andb_true_iff.
    destruct (mpmode s); [ | | ]; split; intros [H1 H2]; split; auto;
      try (destruct H2 as [H2 | [H2 H3] ]; discriminate); try (left; reflexivity); try discriminate.
    - right. split; [reflexivity | apply Z.eqb_eq; exact H2].
    - destruct H2 as [H2 | [_ H3] ]; [discriminate | apply Z.eqb_eq; exact H3].
  Qed.

  Definition exec_step (b: bool) (s: MPrivMachine) : option MPrivMachine :=
    if irq_takenB b s
    then (if Z.eqb s.(mpcsrs).(r_mtvm) 0 then Some (irq_entry s) else None)
    else match exec_free (run1 RV32IM) s with
         | ONormal _ s' => Some s'
         | OEarly s' => Some s'
         | OStuck _ => None
         end.

  (** Le calcul est une issue du pas : ce que la spécification garantit de toutes les issues vaut pour lui. *)
  Theorem exec_step_outcome b s s' (P: MPrivMachine -> Prop) :
    sat_step_irq b (run1 RV32IM) s P -> exec_step b s = Some s' -> P s'.
  Proof.
    intros [Hirq Hstep] E. unfold exec_step in E.
    destruct (irq_takenB b s) eqn:Ht.
    - destruct (Z.eqb (r_mtvm (mpcsrs s)) 0); [|discriminate]. injection E as <-.
      apply Hirq. apply irq_takenB_spec. exact Ht.
    - unfold sat_step in Hstep. apply exec_free_outcome in Hstep.
      destruct (exec_free (run1 RV32IM) s) as [r s1 | s1 | w]; [injection E as <- | injection E as <- | discriminate];
        exact Hstep.
  Qed.

  (** Sans interruption prise, le calcul est la seule issue du pas, et la spécification n'échoue pas. *)
  Theorem exec_step_sound b s s' :
    exec_step b s = Some s' -> irq_takenB b s = false -> sat_step (run1 RV32IM) s (fun t => t = s').
  Proof.
    intros E Ht. unfold exec_step in E. rewrite Ht in E. unfold sat_step. apply exec_free_sound.
    destruct (exec_free (run1 RV32IM) s) as [r s1 | s1 | w]; [injection E as <- | injection E as <- | discriminate];
      reflexivity.
  Qed.

  (** Les deux issues séparément.  Quand une interruption est en attente, [sat_step_irq] couvre à la fois sa
      prise et l'exécution normale de l'instruction (le matériel peut la prendre plus tard, par exemple après un
      chargement) : pour rejouer un matériel, on choisit l'issue qu'il a prise, et chacune est une issue de la
      spécification. *)
  Definition exec_normal (s: MPrivMachine) : option MPrivMachine :=
    match exec_free (run1 RV32IM) s with
    | ONormal _ s' => Some s'
    | OEarly s' => Some s'
    | OStuck _ => None
    end.

  Definition exec_irq (b: bool) (s: MPrivMachine) : option MPrivMachine :=
    if irq_takenB b s && Z.eqb s.(mpcsrs).(r_mtvm) 0 then Some (irq_entry s) else None.

  Theorem exec_normal_outcome b s s' (P: MPrivMachine -> Prop) :
    sat_step_irq b (run1 RV32IM) s P -> exec_normal s = Some s' -> P s'.
  Proof.
    intros [_ Hstep] E. unfold exec_normal in E. unfold sat_step in Hstep. apply exec_free_outcome in Hstep.
    destruct (exec_free (run1 RV32IM) s) as [r s1 | s1 | w]; [injection E as <- | injection E as <- | discriminate];
      exact Hstep.
  Qed.

  Theorem exec_normal_sound s s' :
    exec_normal s = Some s' -> sat_step (run1 RV32IM) s (fun t => t = s').
  Proof.
    intros E. unfold exec_normal in E. unfold sat_step. apply exec_free_sound.
    destruct (exec_free (run1 RV32IM) s) as [r s1 | s1 | w]; [injection E as <- | injection E as <- | discriminate];
      reflexivity.
  Qed.

  Theorem exec_irq_outcome b s s' (P: MPrivMachine -> Prop) :
    sat_step_irq b (run1 RV32IM) s P -> exec_irq b s = Some s' -> P s'.
  Proof.
    intros [Hirq _] E. unfold exec_irq in E.
    destruct (irq_takenB b s) eqn:Ht; [|discriminate].
    destruct (Z.eqb (r_mtvm (mpcsrs s)) 0); [|discriminate]. cbn in E. injection E as <-.
    apply Hirq. apply irq_takenB_spec. exact Ht.
  Qed.

  (** [exec_step] est l'une des deux. *)
  Lemma exec_step_choice b s :
    exec_step b s = (if irq_takenB b s then exec_irq b s else exec_normal s).
  Proof.
    unfold exec_step, exec_irq, exec_normal. destruct (irq_takenB b s); reflexivity.
  Qed.

  (** Pas répétés. *)
  Fixpoint exec_steps (n: nat) (b: bool) (s: MPrivMachine) : option MPrivMachine :=
    match n with
    | O => Some s
    | S n' => match exec_step b s with Some s1 => exec_steps n' b s1 | None => None end
    end.

  (** Tout invariant conservé par le pas de la spécification vaut le long du calcul. *)
  Theorem exec_steps_inv (inv: MPrivMachine -> Prop) b :
    (forall s, inv s -> sat_step_irq b (run1 RV32IM) s inv) ->
    forall n s s', inv s -> exec_steps n b s = Some s' -> inv s'.
  Proof.
    intros Hpres n. induction n as [|n IH]; intros s s' Hs E; cbn [exec_steps] in E.
    - injection E as <-. exact Hs.
    - destruct (exec_step b s) as [s1|] eqn:E1; [|discriminate].
      exact (IH s1 s' (exec_step_outcome b s s1 inv (Hpres s Hs) E1) E).
  Qed.
End Exec.




