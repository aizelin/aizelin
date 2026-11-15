(** * CSR : la spécification de `CSRRW` sur `mscratch`

    [exec_free] de [Execute.execute (CSRInstruction (Csrrw rd rs1 832))] en mode machine : seul [mscratch] et, si
    [rd] n'est pas [x0], le banc de registres changent.  Les primitives ([getPrivMode], [getCSRField],
    [setCSRField], [getRegister]) se calculent par [vm_compute] sur un état dont les enregistrements sont ouverts
    (les enregistrements de riscv-coq n'ont pas l'eta définitionnel).

    Axiomes : aucun (hors ceux d'[exec_free]). *)

Set Default Timeout 300.
From Stdlib Require Import ZArith Lia List.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.FreeMonad riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute.
Require Import riscv.Spec.ExecuteCSR riscv.Spec.CSR riscv.Spec.CSRField riscv.Spec.CSRGetSet.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Aizelin.Sail.SailSpec.
Require Import riscv.Spec.CSRSpec.
Local Open Scope Z_scope.
Section T.
  Context {Mem: map.map (bits 32) Init.Byte.byte} {Registers: map.map Register (bits 32)}.
  Context {Regs_ok: map.ok Registers}.

Lemma exec_free_bind' {A B} m (f: A -> _) (s: MPrivMachine) :
  exec_free (free.bind (m : free _ _ A) f : free _ _ B) s
  = match exec_free m s with ONormal a s' => exec_free (f a) s' | OEarly s' => OEarly s' | OStuck w => OStuck w end.
Proof.
  revert s. induction m as [a k IH | x]; intros s.
  - cbn [free.bind exec_free]. destruct (exec_aprim a s) as [r s' | s' | w]; [apply IH | reflexivity | reflexivity].
  - reflexivity.
Qed.

Lemma exec_free_bind {A B} m (f: A -> _) (s: MPrivMachine) :
  exec_free (Monads.Bind (m : free _ _ A) f : free _ _ B) s
  = match exec_free m s with ONormal a s' => exec_free (f a) s' | OEarly s' => OEarly s' | OStuck w => OStuck w end.
Proof. exact (exec_free_bind' m f s). Qed.

Lemma ef_getPrivMode s : exec_free getPrivMode s = ONormal s.(mpmode) s.
Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

Lemma ef_getCSRField_MScratch s : exec_free (getCSRField MScratch) s = ONormal (r_mscratch s.(mpcsrs)) s.
Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

Lemma ef_setCSRField_MScratch v s : exec_free (setCSRField MScratch v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_mscratch s.(mpcsrs) v) s.(mpmode)).
Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

Lemma ef_getRegister rs1 s : exec_free (getRegister rs1) s = ONormal (MinimalMMIO.getReg (sregs s) rs1) s.
Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

Lemma ef_getRegister' rs1 s : exec_free (Spec.Machine.getRegister rs1) s = ONormal (MinimalMMIO.getReg (sregs s) rs1) s.
Proof. exact (ef_getRegister rs1 s). Qed.

Lemma csr340_perm_ok : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 832 8 10))) (andb (Z.eqb (bitSlice 832 10 12) 3) true)) (negb (ExecuteCSR.csr_exists 832)) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma exec_Csrrw_340 rd rs1 (s: MPrivMachine) : s.(mpmode) = Spec.Machine.Machine ->
  exec_free (Execute.execute (CSRInstruction (Csrrw rd rs1 832))) s
  = ONormal tt (let s1 := mkMPrivMachine s.(mpbase) (set_mscratch s.(mpcsrs) (regToZ_unsigned (MinimalMMIO.getReg (sregs s) rs1))) s.(mpmode) in
               if Z.eqb rd 0 then s1 else upd_regs s1 rd (ZToReg (r_mscratch s.(mpcsrs)))).
Proof.
  intros Hm.
  change (Execute.execute (CSRInstruction (Csrrw rd rs1 832))) with (ExecuteCSR.execute (Csrrw rd rs1 832)).
  cbv [ExecuteCSR.execute]. change (Spec.CSR.lookupCSR 832) with Spec.CSR.MScratch.
  rewrite !exec_free_bind. cbv [checkPermissions]. rewrite exec_free_bind, ef_getPrivMode, Hm. cbv beta iota.
  rewrite csr340_perm_ok. cbv [Monads.when]. cbv iota beta.
  change (exec_free (Monads.Return tt) s) with (ONormal tt s: outcome unit MPrivMachine). cbv iota.
  rewrite exec_free_bind, ef_getRegister'. cbv iota beta.
  change (CSRSpec.getCSR CSR.MScratch) with (Monads.Bind (getCSRField CSRField.MScratch) (fun r => Monads.Return (ZToReg r))).
  rewrite exec_free_bind, exec_free_bind, ef_getCSRField_MScratch. cbv iota beta.
  change (exec_free (Monads.Return (ZToReg (r_mscratch (mpcsrs s)))) s) with (ONormal (ZToReg (r_mscratch (mpcsrs s))) s : outcome (bits 32) MPrivMachine). cbv iota.
  change (CSRSpec.setCSR CSR.MScratch (getReg (sregs s) rs1)) with (setCSRField CSRField.MScratch (regToZ_unsigned (getReg (sregs s) rs1))).
  rewrite exec_free_bind, ef_setCSRField_MScratch. cbv iota beta.
  destruct (Z.eqb rd 0) eqn:Erd; cbn [negb].
  - rewrite Hm. reflexivity.
  - rewrite (exec_alu0 rd), Hm. reflexivity.
Qed.
End T.
