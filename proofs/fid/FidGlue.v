(** T3, étape 3 : raccord du sens réciproque pour une règle concrète du processeur aplati. *)

From Coq Require Import String List.
Require Import Kami.Syntax Kami.Lib.FMap Kami.Semantics.
Require Kami.Lib.Struct.
Notation attrType := Kami.Lib.Struct.attrType.
Require Import fid.FidSym fid.FidSound fid.FidRun fid.FidAR fid.FidConv fid.FidRho.
Local Open Scope string_scope.

Definition NoNDrule (nm: string) : Prop :=
  match rule_of nm with Some r => NoND (attrType r SE) | None => True end.

Ltac nond_tac := vm_compute; repeat first [exact I | intro | split | assumption].

(** Raccord pour une règle [nm] du processeur aplati : [AR] (FidAR.v) et [NoND] donnent, pour toute trace de la règle
    concrète, les effets de l'évaluateur symbolique (FidRho.v : [ar_conv_run]). *)
Theorem rule_conv nm r (Hr: rule_of nm = Some r) (HAR: ARrule nm) (HN: NoNDrule nm)
  oldRegs (HB: forall r0 k, In (r0, k) decl -> exists v, M.find r0 oldRegs = Some (existT _ (SyntaxKind k) v))
  (pc: BExp) (cnt: nat) upd calls rv (Sm: SemAction oldRegs (attrType r type) upd calls rv)
  (Hpc: den (rho_of oldRegs calls) pc = true) :
  let rho := rho_of oldRegs calls in
  den rho (e_guard (runE (attrType r SE) pc cnt)) = true /\
  NoDup (map fst (enW rho (e_writes (runE (attrType r SE) pc cnt)))) /\
  NoDup (map fst (enC rho (e_calls (runE (attrType r SE) pc cnt)))) /\
  rv = den rho (runV (attrType r SE) pc cnt) /\
  (forall r1, M.find r1 upd = lkW r1 (enW rho (e_writes (runE (attrType r SE) pc cnt)))) /\
  (forall m, M.find m calls = None <-> ~ In m (map fst (enC rho (e_calls (runE (attrType r SE) pc cnt))))).
Proof.
  intro rho. unfold NoNDrule in HN. rewrite Hr in HN.
  assert (HA: forall rho0, AR rho0 decl Void (attrType r SE) (attrType r type)).
  { intro rho0. pose proof (HAR rho0) as H. rewrite Hr in H. exact H. }
  exact (ar_conv_run oldRegs decl Void _ _ HB HA pc cnt HN upd calls rv Sm Hpc).
Qed.

Lemma nond_execBypass : NoNDrule "execBypass". Proof. unfold NoNDrule. nond_tac. Qed.
Lemma nond_pgmInitRq : NoNDrule "pgmInitRq". Proof. unfold NoNDrule. nond_tac. Qed.
Lemma nond_pgmInitRqEnd : NoNDrule "pgmInitRqEnd". Proof. unfold NoNDrule. nond_tac. Qed.
Lemma nond_wrongEpoch : NoNDrule "wrongEpoch". Proof. unfold NoNDrule. nond_tac. Qed.
Lemma nond_decodeLd : NoNDrule "decodeLd". Proof. unfold NoNDrule. nond_tac. Qed.
Lemma nond_decodeSt : NoNDrule "decodeSt". Proof. unfold NoNDrule. nond_tac. Qed.
Lemma nond_decodeNm : NoNDrule "decodeNm". Proof. unfold NoNDrule. nond_tac. Qed.
Lemma nond_modifyPc : NoNDrule "modifyPc". Proof. unfold NoNDrule. nond_tac. Qed.
Lemma nond_execNm : NoNDrule "execNm". Proof. unfold NoNDrule. nond_tac. Qed.
Lemma nond_reqLd : NoNDrule "reqLd". Proof. unfold NoNDrule. nond_tac. Qed.
Lemma nond_reqSt : NoNDrule "reqSt". Proof. unfold NoNDrule. nond_tac. Qed.
Lemma nond_repSt : NoNDrule "repSt". Proof. unfold NoNDrule. nond_tac. Qed.
Lemma nond_repLdZ : NoNDrule "repLdZ". Proof. unfold NoNDrule. nond_tac. Qed.
Lemma nond_repLd : NoNDrule "repLd". Proof. unfold NoNDrule. nond_tac. Qed.
Lemma nond_reqStF : NoNDrule "reqStF". Proof. unfold NoNDrule. nond_tac. Qed.
Lemma nond_reqLdF : NoNDrule "reqLdF". Proof. unfold NoNDrule. nond_tac. Qed.
