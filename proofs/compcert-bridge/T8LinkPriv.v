(** * T8 (point (c) d'EcallLink) : déterminisme de la machine privilégiée à métriques hors MMIO, sous PMP

    La sortie de [ecall_exec_img] est une [MPrivMachine] atteinte par [runsTo XS] avec [XS s mid := sat_step run1 s mid]
    ([interp_action_priv] : [interpret_priv] sur la machine privilégiée, puis les métriques).  Ce fichier relie cette
    interprétation à celle de [MinimalMMIO] étudiée dans T8LinkDet.v / T8LinkDetR.v.

    DÉMONTRÉ (lemme 1).
    - [det_priv_of_base] : une primitive de la liste ci-dessous, déterministe sur la machine de base ([DetAct] pour
      [MinimalMMIO.interpret_action]), l'est aussi pour [interpret_priv] sur une machine privilégiée dont la base est
      celle-ci, pourvu que la PMP laisse passer l'accès ([GateP], le [pmp_gate] des accès gardés par [interpret_priv]) ;
    - [det_act_priv] : de même pour [interp_action_priv] (action enveloppée par une fonction de métriques) : l'unique état
      d'arrivée est la machine de base d'arrivée, avec les mêmes CSR et mode, et les métriques mises à jour par la fonction.
    Primitives : [GetRegister], [SetRegister], [GetPC], [SetPC], [StartCycle], [EndCycleNormal], [LeakEvent], lectures et
    écritures d'octet, demi-mot et mot.  Les primitives CSR, de mode et [EndCycleEarly] (trappe) sont exclues. *)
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
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8LinkDet t8.T8LinkDetM t8.T8LinkDetR.
Import ListNotations.
Local Open Scope Z_scope.

Section DetP.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation RM := (@RiscvMachine 32 Regs Mem _).
  Local Notation PM := (@PrivMachine 32 _ Mem Regs).

  (** Primitives que l'exécution d'une instruction entière émet (hors CSR, mode, trappe). *)
  Definition prim_ok (a: @riscv_primitive 32 _) : Prop :=
    match a with
    | GetRegister _ | SetRegister _ _ | GetPC | SetPC _ | StartCycle | EndCycleNormal | LeakEvent _
    | LoadByte _ _ | LoadHalf _ _ | LoadWord _ _ | StoreByte _ _ _ | StoreHalf _ _ _ | StoreWord _ _ _ => True
    | _ => False
    end.

  (** La PMP, dans les CSR et le mode courants, laisse passer l'accès (les mêmes tailles que [interpret_priv]). *)
  Definition GateP (cs: PrivRegs) (md: PrivMode) (a: @riscv_primitive 32 _) : Prop :=
    match a with
    | LoadByte src x => pmp_gate src cs md (ld_access src) (regToZ_unsigned x) 1 = true
    | LoadHalf src x => pmp_gate src cs md (ld_access src) (regToZ_unsigned x) 2 = true
    | LoadWord src x => pmp_gate src cs md (ld_access src) (regToZ_unsigned x) 4 = true
    | StoreByte src x _ => pmp_gate src cs md Store (regToZ_unsigned x) 1 = true
    | StoreHalf src x _ => pmp_gate src cs md Store (regToZ_unsigned x) 2 = true
    | StoreWord src x _ => pmp_gate src cs md Store (regToZ_unsigned x) 4 = true
    | _ => True
    end.

  Lemma det_priv_of_base (a: @riscv_primitive 32 _) (pm: PM) (r: primitive_result a) (b1: RM) :
    prim_ok a -> GateP (pcsrs pm) (pmode pm) a ->
    DetAct (fun a s => interpret_action a s) a (pbase pm) r b1 ->
    DetAct interpret_priv a pm r (withBase b1 pm).
  Proof.
    intros Hok Hg Hd postF postA.
    destruct a; try (cbn [prim_ok] in Hok; contradiction); cbn [GateP] in Hg;
      cbn [interpret_priv]; try (rewrite Hg);
      exact (Hd (fun r0 b => postF r0 (withBase b pm)) (fun b => postA (withBase b pm))).
  Qed.

  Lemma det_act_priv (a: (MetricLog -> MetricLog) * @riscv_primitive 32 _) (mp: MPrivMachine) (r: primitive_result (snd a)) (b1: RM) :
    prim_ok (snd a) -> GateP (mpcsrs mp) (mpmode mp) (snd a) ->
    DetAct (fun a s => interpret_action a s) (snd a) (getMachine (mpbase mp)) r b1 ->
    DetAct interp_action_priv a mp r
      (rewrap a mp (withBase b1 (mkPrivMachine (getMachine (mpbase mp)) (mpcsrs mp) (mpmode mp)))).
  Proof.
    intros Hok Hg Hd postF postA. unfold interp_action_priv.
    exact (det_priv_of_base (snd a) (mkPrivMachine (getMachine (mpbase mp)) (mpcsrs mp) (mpmode mp)) r b1 Hok Hg Hd
             (fun r0 p => postF r0 (rewrap a mp p)) (fun p => postA (rewrap a mp p))).
  Qed.
End DetP.

Print Assumptions det_priv_of_base.
Print Assumptions det_act_priv.
