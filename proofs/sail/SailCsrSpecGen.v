(** * CSR : les six instructions de la spécification pour un CSR quelconque à lecture et écriture connues

    Pour un numéro de CSR [cnum] dont le contrôle d'accès réussit en mode machine ([hPerm]), de lecture [g]
    ([hGet]) et d'écriture [wr] ([hSet] : l'écriture réussit), [exec_free] des six instructions [Csrrw], [Csrrs],
    [Csrrc], [Csrrwi], [Csrrsi], [Csrrci] se calcule sans refaire l'enchaînement.

    Axiomes : aucun (hors ceux d'[exec_free]). *)

Set Default Timeout 300.
From Stdlib Require Import ZArith Lia List.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.FreeMonad riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute.
Require Import riscv.Spec.ExecuteCSR riscv.Spec.CSR riscv.Spec.CSRField riscv.Spec.CSRGetSet.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Aizelin.Sail.SailSpec Aizelin.Sail.SailCsrSpec.
Require Import riscv.Spec.CSRSpec.
Local Open Scope Z_scope.

Section Gen.
  Context {Mem: map.map (bits 32) Init.Byte.byte} {Registers: map.map Register (bits 32)}.
  Context {Regs_ok: map.ok Registers}.

  Variable cnum : Z.
  Variable X : Spec.CSR.CSR.
  Variable g : PrivRegs -> Z.
  Variable wr : PrivRegs -> Z -> PrivRegs.
  Hypothesis hX : Spec.CSR.lookupCSR cnum = X.
  Hypothesis hGet : forall s : MPrivMachine, exec_free (CSRGetSet.getCSR X) s = ONormal (g s.(mpcsrs)) s.
  Hypothesis hSet : forall (v: Z) (s : MPrivMachine),
    exec_free (CSRGetSet.setCSR X v) s = ONormal tt (mkMPrivMachine s.(mpbase) (wr s.(mpcsrs) v) s.(mpmode)).
  Hypothesis hPerm : forall b, orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice cnum 8 10)))
    (andb (Z.eqb (bitSlice cnum 10 12) 3) b)) (negb (ExecuteCSR.csr_exists cnum)) = false.

  Definition setS (s: MPrivMachine) (v: Z) : MPrivMachine := mkMPrivMachine s.(mpbase) (wr s.(mpcsrs) v) s.(mpmode).

  Lemma gen_perm {T} b (k: unit -> free _ _ T) (s: MPrivMachine) : s.(mpmode) = Spec.Machine.Machine ->
    exec_free (Monads.Bind (checkPermissions b cnum) k) s = exec_free (k tt) s.
  Proof.
    intros Hm. cbv [checkPermissions]. rewrite exec_free_bind, exec_free_bind, ef_getPrivMode, Hm. cbv beta iota.
    rewrite (hPerm b). cbv [Monads.when]. cbv iota beta.
    change (exec_free (Monads.Return tt) s) with (ONormal tt s : outcome unit MPrivMachine). cbv iota. reflexivity.
  Qed.

  Lemma gen_getCSR {T} (k: bits 32 -> free _ _ T) (s: MPrivMachine) :
    exec_free (Monads.Bind (CSRSpec.getCSR X) k) s = exec_free (k (ZToReg (g s.(mpcsrs)))) s.
  Proof.
    change (CSRSpec.getCSR X) with (Monads.Bind (CSRGetSet.getCSR X) (fun r => Monads.Return (ZToReg r))).
    rewrite exec_free_bind, exec_free_bind, hGet. cbv iota beta.
    change (exec_free (Monads.Return (ZToReg (g (mpcsrs s)))) s) with (ONormal (ZToReg (g (mpcsrs s))) s : outcome (bits 32) MPrivMachine).
    cbv iota. reflexivity.
  Qed.

  Lemma gen_setCSR {T} (x: bits 32) (k: unit -> free _ _ T) (s: MPrivMachine) :
    exec_free (Monads.Bind (CSRSpec.setCSR X x) k) s = exec_free (k tt) (setS s (regToZ_unsigned x)).
  Proof.
    change (CSRSpec.setCSR X x) with (CSRGetSet.setCSR X (regToZ_unsigned x)).
    rewrite exec_free_bind, hSet. cbv iota beta. reflexivity.
  Qed.

  Lemma setS_mode s v : (setS s v).(mpmode) = s.(mpmode).
  Proof. reflexivity. Qed.

  Lemma gen_when_set {T} (b: bool) (x: bits 32) (k: unit -> free _ _ T) (s: MPrivMachine) :
    exec_free (Monads.Bind (Monads.when b (CSRSpec.setCSR X x)) k) s
    = exec_free (k tt) (if b then setS s (regToZ_unsigned x) else s).
  Proof.
    destruct b; cbv [Monads.when].
    - exact (gen_setCSR x k s).
    - change (exec_free (Monads.Bind (Monads.Return tt) k) s) with (exec_free (k tt) s). reflexivity.
  Qed.

  Local Notation EX i := (exec_free (Execute.execute (CSRInstruction i))).

  Lemma gen_Csrrw rd rs1 (s: MPrivMachine) : s.(mpmode) = Spec.Machine.Machine ->
    EX (Csrrw rd rs1 cnum) s
    = ONormal tt (let s1 := setS s (regToZ_unsigned (MinimalMMIO.getReg (sregs s) rs1)) in
                  if Z.eqb rd 0 then s1 else upd_regs s1 rd (ZToReg (g s.(mpcsrs)))).
  Proof.
    intros Hm. change (Execute.execute (CSRInstruction (Csrrw rd rs1 cnum))) with (ExecuteCSR.execute (Csrrw rd rs1 cnum)).
    cbv [ExecuteCSR.execute]. rewrite hX. rewrite (gen_perm true _ s Hm).
    rewrite exec_free_bind, ef_getRegister'. cbv iota beta.
    rewrite gen_getCSR, gen_setCSR. cbv iota beta.
    destruct (Z.eqb rd 0) eqn:Erd; cbn [negb].
    - cbv [Monads.when]. cbn. reflexivity.
    - cbv [Monads.when]. cbn [negb]. rewrite (exec_alu0 rd). reflexivity.
  Qed.

  Lemma gen_Csrrs rd rs1 (s: MPrivMachine) : s.(mpmode) = Spec.Machine.Machine ->
    EX (Csrrs rd rs1 cnum) s
    = ONormal tt (let val := ZToReg (g s.(mpcsrs)) in
                  let s1 := if negb (Z.eqb rs1 0) then setS s (regToZ_unsigned (or val (MinimalMMIO.getReg (sregs s) rs1))) else s in
                  upd_regs s1 rd val).
  Proof.
    intros Hm. change (Execute.execute (CSRInstruction (Csrrs rd rs1 cnum))) with (ExecuteCSR.execute (Csrrs rd rs1 cnum)).
    cbv [ExecuteCSR.execute]. rewrite hX. rewrite (gen_perm (negb (Z.eqb rs1 0)) _ s Hm).
    rewrite exec_free_bind, ef_getRegister'. cbv iota beta.
    rewrite gen_getCSR, gen_when_set. cbv iota beta. rewrite (exec_alu0 rd). reflexivity.
  Qed.

  Lemma gen_Csrrc rd rs1 (s: MPrivMachine) : s.(mpmode) = Spec.Machine.Machine ->
    EX (Csrrc rd rs1 cnum) s
    = ONormal tt (let val := ZToReg (g s.(mpcsrs)) in
                  let s1 := if negb (Z.eqb rs1 0) then setS s (regToZ_unsigned (and val (lnot (MinimalMMIO.getReg (sregs s) rs1)))) else s in
                  upd_regs s1 rd val).
  Proof.
    intros Hm. change (Execute.execute (CSRInstruction (Csrrc rd rs1 cnum))) with (ExecuteCSR.execute (Csrrc rd rs1 cnum)).
    cbv [ExecuteCSR.execute]. rewrite hX. rewrite (gen_perm (negb (Z.eqb rs1 0)) _ s Hm).
    rewrite exec_free_bind, ef_getRegister'. cbv iota beta.
    rewrite gen_getCSR, gen_when_set. cbv iota beta. rewrite (exec_alu0 rd). reflexivity.
  Qed.

  Lemma gen_Csrrwi rd zimm (s: MPrivMachine) : s.(mpmode) = Spec.Machine.Machine ->
    EX (Csrrwi rd zimm cnum) s
    = ONormal tt (let s1 := setS s (regToZ_unsigned (ZToReg zimm : bits 32)) in
                  if Z.eqb rd 0 then s1 else upd_regs s1 rd (ZToReg (g s.(mpcsrs)))).
  Proof.
    intros Hm. change (Execute.execute (CSRInstruction (Csrrwi rd zimm cnum))) with (ExecuteCSR.execute (Csrrwi rd zimm cnum)).
    cbv [ExecuteCSR.execute]. rewrite hX. rewrite (gen_perm true _ s Hm).
    rewrite gen_getCSR, gen_setCSR. cbv iota beta.
    destruct (Z.eqb rd 0) eqn:Erd; cbn [negb].
    - cbv [Monads.when]. cbn. reflexivity.
    - cbv [Monads.when]. cbn [negb]. rewrite (exec_alu0 rd). reflexivity.
  Qed.

  Lemma gen_Csrrsi rd zimm (s: MPrivMachine) : s.(mpmode) = Spec.Machine.Machine ->
    EX (Csrrsi rd zimm cnum) s
    = ONormal tt (let val := ZToReg (g s.(mpcsrs)) in
                  let s1 := if negb (Z.eqb zimm 0) then setS s (regToZ_unsigned (or val (ZToReg zimm : bits 32))) else s in
                  upd_regs s1 rd val).
  Proof.
    intros Hm. change (Execute.execute (CSRInstruction (Csrrsi rd zimm cnum))) with (ExecuteCSR.execute (Csrrsi rd zimm cnum)).
    cbv [ExecuteCSR.execute]. rewrite hX. rewrite (gen_perm (negb (Z.eqb zimm 0)) _ s Hm).
    rewrite gen_getCSR, gen_when_set. cbv iota beta. rewrite (exec_alu0 rd). reflexivity.
  Qed.

  Lemma gen_Csrrci rd zimm (s: MPrivMachine) : s.(mpmode) = Spec.Machine.Machine ->
    EX (Csrrci rd zimm cnum) s
    = ONormal tt (let val := ZToReg (g s.(mpcsrs)) in
                  let s1 := if negb (Z.eqb zimm 0) then setS s (regToZ_unsigned (and val (lnot (ZToReg zimm : bits 32)))) else s in
                  upd_regs s1 rd val).
  Proof.
    intros Hm. change (Execute.execute (CSRInstruction (Csrrci rd zimm cnum))) with (ExecuteCSR.execute (Csrrci rd zimm cnum)).
    cbv [ExecuteCSR.execute]. rewrite hX. rewrite (gen_perm (negb (Z.eqb zimm 0)) _ s Hm).
    rewrite gen_getCSR, gen_when_set. cbv iota beta. rewrite (exec_alu0 rd). reflexivity.
  Qed.
End Gen.
