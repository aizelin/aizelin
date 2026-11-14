(** * T8 (point (c) d'EcallLink) : un pas [XS] de la machine privilégiée n'a qu'un résultat

    [XS s mid := sat_step (run1 RV32IM) s mid] (KHwInv.v) est la relation de pas de [ecall_exec_img] (via [runsTo XS]) ;
    [sat_step m s post = mcomp_sat_priv m s (fun _ => post) post] (PrivPlatform.v).

    DÉMONTRÉ : [xs_run1_unique] : sous les hypothèses de [T8LinkPriv4.det_run1_priv] (machine privilégiée en relation
    [Rpm] avec l'état réduit, en mode [md] avec les CSR [cs], instruction entière au [pc], PMP qui laisse passer les accès,
    pas réduit et fuite gardés), il existe UNE machine [mp'] telle que, pour toute postcondition [post],
    [sat_step run1 mp post] équivaut à [post mp'], et [mp'] est en relation [Rpm] avec un état réduit qui vérifie [P].
    Appliqué à la machine [G0 m mc h] de [ecall_exec_img] (en mode [User], CSR [of_hw h]) : le pas de [XS] depuis [G0 m mc h]
    a un seul résultat, qui est la machine que donne [det_run1_priv]. *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Map.Memory.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Spec.LeakageOfInstr riscv.Platform.MetricLogging riscv.Platform.Run.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import processor.PrivPlatform processor.PmpSpec riscv.Spec.CSRField.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8LinkDet t8.T8LinkDetM t8.T8LinkDetR
  t8.T8LinkPriv t8.T8LinkPriv2 t8.T8LinkPriv3 t8.T8LinkPriv4.
Import ListNotations.
Local Open Scope Z_scope.

Section DetP5.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  Theorem xs_run1_unique Dom cs md i (w: W) s (mp: MPrivMachine) P :
    Rpm Dom cs md (start s) mp ->
    decode RV32IM (Zmod.unsigned w) = IInstruction i ->
    coqutil.Map.Memory.load_Z (getMem (getMachine (mpbase mp))) (getPc (getMachine (mpbase mp))) 4 = Some (Zmod.unsigned w) ->
    isXAddr4 (getPc (getMachine (mpbase mp))) (getXAddrs (getMachine (mpbase mp))) ->
    pmp_gate Fetch cs md (ld_access Fetch) (regToZ_unsigned (getPc (getMachine (mpbase mp)))) 4 = true ->
    free.interp (fun a s0 P0 => iaG Dom (snd a) s0 P0 /\ GrdP cs md (snd a))
      (leakage_of_instr (Machine.getRegister : Z -> Mt W) (IInstruction i)) (start s) (fun _ s1 => s1 = start s) ->
    free.interp (fun a s0 P0 => iaG Dom (snd a) s0 P0 /\ GrdP cs md (snd a))
      (@ExecuteI.execute Mt W _ _ _ _ i) (start s) (fun _ s1 => P (fin s1)) ->
    exists mp', (forall post, sat_step (riscv.Platform.Run.run1 RV32IM : Mt unit) mp post <-> post mp') /\
      exists s', Rpm Dom cs md (start s') mp' /\ P s'.
  Proof.
    intros R Hdec HL HX Hg Hleak Hstep.
    destruct (det_run1_priv Dom cs md i w s mp P R Hdec HL HX Hg Hleak Hstep) as (mp' & Hd & Hs).
    exists mp'. split; [|exact Hs].
    intros post. unfold sat_step, mcomp_sat_priv.
    exact (det_interpret interp_action_priv _ mp tt mp' Hd (fun _ => post) post).
  Qed.
End DetP5.

Print Assumptions xs_run1_unique.
