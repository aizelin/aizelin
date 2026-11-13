(** * T8 : appel externe (routines système) contre l'étape externe de CompCert.

    CompCert exécute un appel à une fonction externe (ici [sys_send], [sys_recv], [sys_yield], déclarées [extern]) par la
    règle [Asm.exec_step_external] : les registres deviennent indéfinis ([undef_caller_save_regs]) sauf [sp] et les registres
    sauvegardés par l'appelé, le résultat va dans le registre de [loc_external_result], [PC] reprend la valeur de [RA], et la
    mémoire et la trace sont celles de [external_call] (paramètre [external_functions_sem], non instancié par CompCert).
    Le binaire réalise l'appel par les routines de [sw/user/sys.s] : [li a7,k ; ecall ; ret] (et [mv a0,a1] pour
    [sys_recv]).

    CE QUE C'EST : [sim_ext_void] (envoi, cession) et [sim_ext_recv] (réception) : si l'état de riscv-coq est en relation
    ([srel], [mrel]) avec celui de CompCert au point d'appel, alors, POUR TOUT état d'arrivée de l'[ecall] permis par le
    contrat [ecall_contract], l'exécution des trois (cinq) instructions de la routine mène à un état en relation avec l'état
    d'arrivée de l'étape externe de CompCert (registres, [pc] = adresse de retour, mémoire).
    Le contrat [ecall_contract] est l'interface avec le noyau (Kernel.ctxs_trap, KernelAbi, isolation C4) : à la reprise,
    seuls [a1] (valeur [w]) et le compteur changent, et la mémoire du programme est conservée.  Les exigences sur
    l'instance de [external_functions_sem] sont : la mémoire n'est pas modifiée ([m' = m]), le résultat de [sys_recv] est
    [Vint n] avec [w = n] (la valeur que le noyau dépose dans [a1]).  Aucune des deux n'est démontrée ici : ce sont les
    hypothèses [Hw], [rp] et l'identité de la mémoire dans l'énoncé.
    CE QUE CE N'EST PAS : une instance de [external_functions_sem] (c'est un [Parameter] de CompCert : elle ne peut être
    fournie qu'à l'extraction), ni la preuve que le noyau vérifie le contrat (elle est dans les preuves du noyau, avec leurs
    propres hypothèses), ni la correspondance entre les événements de CompCert et les messages du noyau. *)

From Coq Require Import ZArith List Lia Bool.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8Step t8.T8Run.
Require Import compcert.riscV.Machregs compcert.backend.Locations compcert.riscV.Conventions1.
Require Import compcert.lib.Coqlib compcert.lib.Integers compcert.common.AST compcert.common.Values
  compcert.common.Memdata compcert.common.Globalenvs compcert.common.Memory compcert.riscV.Asm.
Import ListNotations.
Local Open Scope Z_scope.

(** [and x (lnot 1)] ne change pas un mot pair : c'est le masquage de [jalr]. *)
Lemma land_even (X: Z) : 0 <= X < 4294967296 -> X mod 2 = 0 -> Z.land X 4294967294 = X.
Proof.
  intros R E.
  pose proof (Z.div_mod X 2 ltac:(lia)) as DM. rewrite E in DM.
  assert (HX: X = Z.shiftl (X / 2) 1).
  { rewrite (Z.shiftl_mul_pow2 (X / 2) 1 ltac:(lia)). change (2^1) with 2. lia. }
  assert (HY: 4294967294 = Z.shiftl (Z.ones 31) 1) by (vm_compute; reflexivity).
  rewrite HY. rewrite HX at 1. rewrite <- Z.shiftl_land. rewrite Z.land_ones by lia.
  rewrite (Z.mod_small (X / 2) (2^31)) by (change (2^31) with 2147483648; lia).
  symmetry. exact HX.
Qed.

Lemma and_lnot1 (x: W) : Zmod.unsigned x mod 2 = 0 -> Utility.and x (Utility.lnot (ZToReg 1)) = x.
Proof.
  intros Hev. apply Zmod.unsigned_inj.
  unfold Utility.and, Utility.lnot. simpl.
  rewrite Zmod.unsigned_and_small by lia.
  pose proof (Zmod.unsigned_range x) as R.
  assert (Hy: Zmod.unsigned (Zmod.xor (Zmod.of_Z (Z.pow_pos 2 32) 1) 4294967295) = 4294967294) by (vm_compute; reflexivity).
  rewrite Hy. apply land_even; [|exact Hev].
  destruct R as [R|[R|R]]; [change (Z.pow_pos 2 32) with 4294967296 in R; exact R | |].
  - exfalso. revert R. vm_compute. discriminate.
  - exfalso. revert R. change (Z.pow_pos 2 32) with 4294967296. intros [H1 H2]. lia.
Qed.

Lemma add_zero_r (x: W) : Utility.add x (ZToReg 0) = x.
Proof. exact (T8Mem.add_zero_r x). Qed.

Lemma step_jalr0 s rs1 P
  (Hal: Zmod.unsigned (getr s rs1) mod 4 = 0) :
  T8Sim.step (Jalr 0 rs1 0) s P = P (mkst (regs s) (getr s rs1) (getr s rs1)).
Proof.
  assert (Hev: Zmod.unsigned (getr s rs1) mod 2 = 0).
  { pose proof (Z.mod_divide (Zmod.unsigned (getr s rs1)) 4 ltac:(lia)) as D1.
    pose proof (Z.mod_divide (Zmod.unsigned (getr s rs1)) 2 ltac:(lia)) as D2.
    apply D2. apply D1 in Hal. destruct Hal as [k Hk]. exists (2 * k). lia. }
  unfold T8Sim.step, run. simpl.
  change (getr (start s) rs1) with (getr s rs1).
  lazymatch goal with |- context [Zmod.and ?a ?b] =>
    assert (Hm: Zmod.and a b = getr s rs1) by (change (Zmod.and a b) with (Utility.and (Utility.add (getr s rs1) (ZToReg 0)) (Utility.lnot (ZToReg 1)));
      rewrite add_zero_r; exact (and_lnot1 (getr s rs1) Hev));
    rewrite Hm end.
  assert (E4: Zmod.unsigned (4 : Zmod (Z.pow_pos 2 32)) = 4) by reflexivity.
  simpl in Hal. rewrite E4, Hal. simpl. reflexivity.
Qed.

(** * Appel externe sans résultat : [li a7,k ; ecall ; ret] contre l'étape externe de CompCert *)

(** Contrat du noyau à l'[ecall] (voir KernelAbi / Kernel.ctxs_trap) : les registres, hors [a1] qui reçoit [w], sont
    inchangés, le compteur reprend après l'[ecall], et la mémoire de ce programme (relation [mrel]) est conservée
    (isolation C4).
    DÉPASSÉ : ce contrat quantifie sur toute mémoire liée et le noyau ne le garantit pas pour une mémoire dont un bloc
    recouvre la mémoire du noyau. Le contrat que le noyau établit est [T8Kernel.ecall_contract_conf] ; le contrat par
    mémoire utilisé par [T8ExtConf.stepsEc] s'en déduit pour une mémoire confinée ([T8End.ecall_contract_at_of_conf]).
    Les théorèmes qui portent sur [stepsE] (ce fichier, [T8Run2], [T8Prod], [T8Cons], [T8Sem]) restent valides mais
    relatifs à ce contrat non confiné. *)
Definition ecall_contract (addr: block -> Z -> Z) (s: st) (w: W) (s': st) : Prop :=
  (forall x, 0 <= x < MB -> x <> 11 -> regs s' x = regs s x) /\ regs s' 11 = w /\
  pc s' = Utility.add (pc s) (ZToReg 4) /\
  (forall m, mrel addr m s -> mrel addr m s').

Fixpoint stepsE (addr: block -> Z -> Z) (w: W) (l: list Instruction) (s: st) (P: st -> Prop) : Prop :=
  match l with
  | [] => P s
  | IInstruction i :: r => T8Sim.step i s (fun s1 => stepsE addr w r s1 P)
  | CSRInstruction Ecall :: r => forall s1, ecall_contract addr s w s1 -> stepsE addr w r s1 P
  | _ => False
  end.

Lemma undef_dest_regs rs : forall r, (r = X10 \/ r = X11 \/ r = X17) -> undef_caller_save_regs rs (IR r) = Vundef.
Proof. intros r H; destruct H as [E|[E|E]]; subst r; reflexivity. Qed.

Lemma ext_void_inv rs rp x r v : v <> Vundef ->
  (((set_pair rp Vundef (undef_caller_save_regs rs)) # PC <- x) (IR r) = v) ->
  undef_caller_save_regs rs (IR r) = v /\ r <> X10 /\ r <> X11 /\ r <> X17.
Proof.
  intros Hv H. rewrite Pregmap.gso in H by discriminate.
  assert (HU: undef_caller_save_regs rs (IR r) = v).
  { destruct rp as [r0|rhi rlo]; simpl in H.
    - destruct (preg_eq (IR r) r0) as [E|N]; [rewrite E, Pregmap.gss in H; congruence | rewrite Pregmap.gso in H by congruence; exact H].
    - destruct (preg_eq (IR r) rlo) as [E|N]; [rewrite E, Pregmap.gss in H; simpl in H; congruence|].
      rewrite Pregmap.gso in H by congruence.
      destruct (preg_eq (IR r) rhi) as [E|N2]; [rewrite E, Pregmap.gss in H; simpl in H; congruence|].
      rewrite Pregmap.gso in H by congruence. exact H. }
  split; [exact HU|].
  repeat split; intros ->; rewrite undef_dest_regs in HU by auto; congruence.
Qed.

Lemma kept_val rs r v : v <> Vundef -> undef_caller_save_regs rs (IR r) = v -> rs (IR r) = v.
Proof.
  intros Hv H. unfold undef_caller_save_regs in H.
  destruct (preg_eq (IR r) SP || In_dec preg_eq (IR r) (List.map preg_of (List.filter is_callee_save all_mregs))) eqn:E;
    [exact H | congruence].
Qed.

Theorem sim_ext_void (addr: block -> Z -> Z) (k: Z) rs m s rp bs bf o1 w
  (S: srel addr rs s) (M: mrel addr m s)
  (HPC: rs PC = Vptr bs Ptrofs.zero) (HRA: rs (IR X1) = Vptr bf o1)
  (Hrng: 0 <= addr bf (Ptrofs.unsigned o1) < M32) (Hal: addr bf (Ptrofs.unsigned o1) mod 4 = 0) :
  forall P, (forall s2, srel addr ((set_pair rp Vundef (undef_caller_save_regs rs)) # PC <- (rs (IR X1))) s2 -> mrel addr m s2 -> P s2) ->
  stepsE addr w [IInstruction (Addi 17 0 k); CSRInstruction Ecall; IInstruction (Jalr 0 1 0)] s P.
Proof.
  intros P HP.
  pose proof S as S0. destruct S as (R & RP & Pr).
  cbn [stepsE]. rewrite step_addi. cbv beta.
  intros s2 (C1 & C2 & C3 & C4).
  set (s1 := adv (setr s 17 (Utility.add (getr s 0) (ZToReg k)))) in *.
  assert (G1: getr s2 1 = ZToReg (addr bf (Ptrofs.unsigned o1))).
  { assert (E: getr s2 1 = regs s2 1) by reflexivity. rewrite E.
    assert (H1: 0 <= 1 < MB) by (unfold MB; lia). assert (H2: 1 <> 11) by discriminate.
    rewrite (C1 1 H1 H2).
    assert (E2: regs s1 1 = getr s (rnum X1)) by reflexivity. rewrite E2.
    exact (RP X1 bf o1 HRA). }
  assert (Hal2: Zmod.unsigned (getr s2 1) mod 4 = 0).
  { rewrite G1, unsigned_zreg. rewrite (Z.mod_small (addr bf (Ptrofs.unsigned o1)) 4294967296) by (unfold M32 in Hrng; lia). exact Hal. }
  rewrite step_jalr0 by exact Hal2.
  assert (Gk: forall r, r <> X11 -> r <> X17 -> getr s2 (rnum r) = getr s (rnum r)).
  { intros r N11 N17.
    assert (E1: getr s2 (rnum r) = regs s2 (rnum r)) by (unfold getr; rewrite rnum_pos; reflexivity).
    assert (E2: getr s (rnum r) = regs s (rnum r)) by (unfold getr; rewrite rnum_pos; reflexivity).
    rewrite E1, E2.
    assert (H1: 0 <= rnum r < MB) by (pose proof (rnum_small r); unfold MB; lia).
    assert (H2: rnum r <> 11) by (intro E; apply N11; apply rnum_inj; exact E).
    rewrite (C1 (rnum r) H1 H2).
    change (regs s1 (rnum r)) with (if rnum r =? 17 then (Utility.add (getr s 0) (ZToReg k)) else regs s (rnum r)).
    destruct (rnum r =? 17) eqn:E17; [|reflexivity].
    apply Z.eqb_eq in E17. exfalso. apply N17. apply rnum_inj. exact E17. }
  apply HP.
  - split; [|split].
    + intros r n H. destruct (ext_void_inv rs rp (rs (IR X1)) r (Vint n) ltac:(discriminate) H) as (HU & N10 & N11 & N17).
      rewrite getr_pc_indep. rewrite (Gk r N11 N17). apply R. exact (kept_val rs r (Vint n) ltac:(discriminate) HU).
    + intros r b0 o0 H. destruct (ext_void_inv rs rp (rs (IR X1)) r (Vptr b0 o0) ltac:(discriminate) H) as (HU & N10 & N11 & N17).
      rewrite getr_pc_indep. rewrite (Gk r N11 N17). apply RP. exact (kept_val rs r (Vptr b0 o0) ltac:(discriminate) HU).
    + exists bf, o1. rewrite Pregmap.gss. split; [exact HRA|]. simpl. exact G1.
  - intros b o k0 Hl. rewrite rdb_mkst. apply (C4 m).
    + unfold s1. apply mrel_adv. apply mrel_setr; [unfold MB; lia | exact M].
    + exact Hl.
Qed.

(** * [sys_recv] : le résultat de l'appel externe arrive dans [a0] *)

Lemma ext_res_inv rs n x r v : v <> Vundef ->
  (((set_pair (One (IR X10)) (Vint n) (undef_caller_save_regs rs)) # PC <- x) (IR r) = v) ->
  (r = X10 /\ v = Vint n) \/ (undef_caller_save_regs rs (IR r) = v /\ r <> X10 /\ r <> X11 /\ r <> X17).
Proof.
  intros Hv H. rewrite Pregmap.gso in H by discriminate. simpl in H.
  destruct (ireg_eq r X10) as [->|N10].
  - rewrite Pregmap.gss in H. left. split; [reflexivity | symmetry; exact H].
  - rewrite Pregmap.gso in H by congruence. right.
    split; [exact H|]. repeat split; try assumption; intros ->; rewrite undef_dest_regs in H by auto; congruence.
Qed.

Theorem sim_ext_recv (addr: block -> Z -> Z) rs m s n bs bf o1 w
  (S: srel addr rs s) (M: mrel addr m s)
  (HPC: rs PC = Vptr bs Ptrofs.zero) (HRA: rs (IR X1) = Vptr bf o1)
  (Hw: w = ZToReg (Int.unsigned n))
  (Hrng: 0 <= addr bf (Ptrofs.unsigned o1) < M32) (Hal: addr bf (Ptrofs.unsigned o1) mod 4 = 0) :
  forall P, (forall s2, srel addr ((set_pair (One (IR X10)) (Vint n) (undef_caller_save_regs rs)) # PC <- (rs (IR X1))) s2 -> mrel addr m s2 -> P s2) ->
  stepsE addr w [IInstruction (Addi 11 0 (-1)); IInstruction (Addi 17 0 2); CSRInstruction Ecall;
                 IInstruction (Addi 10 11 0); IInstruction (Jalr 0 1 0)] s P.
Proof.
  intros P HP.
  pose proof S as S0. destruct S as (R & RP & Pr).
  cbn [stepsE]. rewrite step_addi. cbv beta. rewrite step_addi. cbv beta.
  intros s2 (C1 & C2 & C3 & C4).
  set (sA := adv (setr s 11 (Utility.add (getr s 0) (ZToReg (-1))))) in *.
  set (sB := adv (setr sA 17 (Utility.add (getr sA 0) (ZToReg 2)))) in *.
  assert (Gs: forall x, x <> 11 -> x <> 17 -> regs sB x = regs s x).
  { intros x N11 N17.
    change (regs sB x) with (if x =? 17 then (Utility.add (getr sA 0) (ZToReg 2)) else regs sA x).
    change (regs sA x) with (if x =? 11 then (Utility.add (getr s 0) (ZToReg (-1))) else regs s x).
    destruct (x =? 17) eqn:E17; [apply Z.eqb_eq in E17; congruence|].
    destruct (x =? 11) eqn:E11; [apply Z.eqb_eq in E11; congruence|]. reflexivity. }
  assert (G2: forall x, 0 <= x < MB -> x <> 11 -> x <> 17 -> regs s2 x = regs s x).
  { intros x Hx N11 N17. rewrite (C1 x Hx N11). apply Gs; assumption. }
  assert (G1: getr s2 1 = ZToReg (addr bf (Ptrofs.unsigned o1))).
  { assert (E: getr s2 1 = regs s2 1) by reflexivity. rewrite E.
    assert (H1: 0 <= 1 < MB) by (unfold MB; lia).
    rewrite (G2 1 H1 ltac:(discriminate) ltac:(discriminate)).
    assert (E2: regs s 1 = getr s (rnum X1)) by reflexivity. rewrite E2.
    exact (RP X1 bf o1 HRA). }
  assert (Ga0: getr s2 11 = w).
  { assert (E: getr s2 11 = regs s2 11) by reflexivity. rewrite E. exact C2. }
  rewrite step_addi. cbv beta. rewrite Ga0, add_zero_r.
  set (s3 := adv (setr s2 10 w)).
  assert (G31: getr s3 1 = ZToReg (addr bf (Ptrofs.unsigned o1))).
  { rewrite <- G1. unfold s3. rewrite getr_adv. unfold getr at 1. simpl.
    unfold setr. simpl. unfold getr. simpl. reflexivity. }
  assert (Hal2: Zmod.unsigned (getr s3 1) mod 4 = 0).
  { rewrite G31, unsigned_zreg. rewrite (Z.mod_small (addr bf (Ptrofs.unsigned o1)) 4294967296) by (unfold M32 in Hrng; lia). exact Hal. }
  rewrite step_jalr0 by exact Hal2.
  assert (Gk: forall r, r <> X10 -> r <> X11 -> r <> X17 -> getr s3 (rnum r) = getr s (rnum r)).
  { intros r N10 N11 N17.
    assert (E3: getr s3 (rnum r) = getr s2 (rnum r)).
    { unfold s3. rewrite getr_adv. change (getr (setr s2 10 w) (rnum r)) with (getr (setr s2 (rnum X10) w) (rnum r)). apply setr_get_other. intro E; apply N10; symmetry; exact E. }
    rewrite E3.
    assert (E1: getr s2 (rnum r) = regs s2 (rnum r)) by (unfold getr; rewrite rnum_pos; reflexivity).
    assert (E2: getr s (rnum r) = regs s (rnum r)) by (unfold getr; rewrite rnum_pos; reflexivity).
    rewrite E1, E2.
    apply G2; [pose proof (rnum_small r); unfold MB; lia | intro E; apply N11; apply rnum_inj; exact E | intro E; apply N17; apply rnum_inj; exact E]. }
  assert (G10: getr s3 (rnum X10) = w).
  { unfold s3. rewrite getr_adv. change (getr (setr s2 10 w) (rnum X10)) with (getr (setr s2 (rnum X10) w) (rnum X10)). apply setr_get_same. }
  apply HP.
  - split; [|split].
    + intros r n0 H. destruct (ext_res_inv rs n (rs (IR X1)) r (Vint n0) ltac:(discriminate) H) as [(E1 & E2)|(HU & N10 & N11 & N17)].
      * subst r. injection E2 as E2. subst n0. rewrite getr_pc_indep, G10, Hw. reflexivity.
      * rewrite getr_pc_indep. rewrite (Gk r N10 N11 N17). apply R. exact (kept_val rs r (Vint n0) ltac:(discriminate) HU).
    + intros r b0 o0 H. destruct (ext_res_inv rs n (rs (IR X1)) r (Vptr b0 o0) ltac:(discriminate) H) as [(E1 & E2)|(HU & N10 & N11 & N17)].
      * discriminate E2.
      * rewrite getr_pc_indep. rewrite (Gk r N10 N11 N17). apply RP. exact (kept_val rs r (Vptr b0 o0) ltac:(discriminate) HU).
    + exists bf, o1. rewrite Pregmap.gss. split; [exact HRA|]. simpl. exact G31.
  - intros b o k0 Hl. rewrite rdb_mkst.
    assert (M3: mrel addr m s3).
    { unfold s3. apply mrel_adv. apply mrel_setr; [unfold MB; lia|]. apply C4.
      unfold sB, sA. apply mrel_adv. apply mrel_setr; [unfold MB; lia|]. apply mrel_adv. apply mrel_setr; [unfold MB; lia|]. exact M. }
    apply M3. exact Hl.
Qed.
