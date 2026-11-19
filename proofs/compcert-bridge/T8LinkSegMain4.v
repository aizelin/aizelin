(** * T8 (point (c) d'EcallLink) : un [sw] hors du code conserve [code_inv]

    [code_inv_sw] : pour un pas [run1] d'un [sw] (hypothèses de [T8LinkPriv9.det_run1_priv_sw]) dont les quatre octets
    écrits [x + i] sont hors du code ([0x2000, 0x3000)) — c'est le cas des écritures dans la pile du processus
    ([T8LinkW.ownst_not_code], [WConfined]) — l'unique machine d'arrivée vérifie encore [code_inv mem0 xa0] et reste en
    relation [Rpm] avec un état réduit qui vérifie la postcondition.  C'est la [store_cons] de T8LinkSegMain.v, avec les
    hypothèses d'adresse qui lui manquaient. *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.Memory coqutil.Map.OfListWord coqutil.Word.LittleEndianList
  coqutil.Word.Bitwidth coqutil.Byte.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Primitives riscv.Spec.LeakageOfInstr.
Require Import riscv.Platform.MetricLogging riscv.Platform.Run riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import processor.PrivPlatform processor.PmpSpec.
Require Import t8.T8Validate t8.T8Sim t8.T8Real t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv7 t8.T8LinkPriv9 t8.T8LinkSegMain.
Import ListNotations.
Local Open Scope Z_scope.

Local Arguments det_run : simpl never.

Section Sw.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  Theorem code_inv_sw Dom cs md ra rb imm (w: W) s (mp: MPrivMachine) P mem0 xa0 :
    Rpm Dom cs md (start s) mp ->
    decode RV32IM (Zmod.unsigned w) = IInstruction (Sw ra rb imm) ->
    coqutil.Map.Memory.load_Z (getMem (getMachine (mpbase mp))) (getPc (getMachine (mpbase mp))) 4 = Some (Zmod.unsigned w) ->
    isXAddr4 (getPc (getMachine (mpbase mp))) (getXAddrs (getMachine (mpbase mp))) ->
    pmp_gate Fetch cs md (ld_access Fetch) (regToZ_unsigned (getPc (getMachine (mpbase mp)))) 4 = true ->
    free.interp (fun a s0 P0 => iaG Dom (snd a) s0 P0 /\ GrdP cs md (snd a))
      (leakage_of_instr (Machine.getRegister : Z -> Mt W) (IInstruction (Sw ra rb imm))) (start s) (fun _ s1 => s1 = start s) ->
    free.interp (fun a s0 P0 => iaG Dom (snd a) s0 P0 /\ GrdP cs md (snd a))
      (@ExecuteI.execute Mt W _ _ _ _ (Sw ra rb imm)) (start s) (fun _ s1 => P (fin s1)) ->
    uses_nostore (leakage_of_instr (Machine.getRegister : Z -> Mt W) (IInstruction (Sw ra rb imm))) ->
    (forall i, (i < 4)%nat -> Dom (Zmod.add (Utility.add (getr (start s) ra) (ZToReg imm)) (bits.of_Z 32 (Z.of_nat i)))) ->
    pmp_gate Execute cs md Store (regToZ_unsigned (Utility.add (getr (start s) ra) (ZToReg imm))) 4 = true ->
    0 <= ra < 32 -> 0 <= rb < 32 ->
    (forall i, (i < 4)%nat -> ~ (0x2000 <= Zmod.unsigned (Zmod.add (Utility.add (getr (start s) ra) (ZToReg imm)) (bits.of_Z 32 (Z.of_nat i))) < 0x3000)) ->
    code_inv mem0 xa0 mp ->
    exists mp', det_run interp_action_priv (riscv.Platform.Run.run1 RV32IM : Mt unit) mp tt mp' /\ code_inv mem0 xa0 mp' /\
      exists s', Rpm Dom cs md (start s') mp' /\ P s'.
  Proof.
    intros R Hdec HL HX Hg Hleak Hstep HNL Hdom Hgs Hra Hrb Hnc [Hc1 Hc2].
    destruct (det_run1_priv_sw Dom cs md ra rb imm w s mp P R Hdec HL HX Hg Hleak Hstep HNL Hdom Hgs Hra Hrb)
      as (mp' & Hd & Hmem & Hxa & Hs).
    exists mp'. refine (conj Hd (conj _ Hs)). split.
    - intros a Ha. rewrite (Hmem a). 1: exact (Hc1 a Ha).
      intros i Hi E. apply (Hnc i Hi). rewrite <- E. exact Ha.
    - intros a Ha Hin. apply (Hxa a (Hc2 a Ha Hin)).
      intros i Hi E. apply (Hnc i Hi). rewrite <- E. exact Ha.
  Qed.
End Sw.

Print Assumptions code_inv_sw.
