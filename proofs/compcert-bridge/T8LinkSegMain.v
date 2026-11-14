(** * T8 (point (c) d'EcallLink) : cadrage de [segment_main_prod] (le producteur de [main] au premier [ecall])

    [main_path_prod] : les 13 instructions entières de [prod_prog] exécutées depuis l'arrivée dans [main] (0x2018, après
    le crt0) jusqu'au premier [ecall] (celui de [sys_send], dont [Addi 17 0 1] précède l'[ecall]) :
    prologue (3 [sw] dans la pile), initialisation de [x8], calcul de l'adresse de [msg + x8], [lbu], [jal] vers [sys_send],
    [addi a7, zero, 1].

    [code_inv mem0 xa0 mp] : les octets du code (0x2000..0x3000) et leurs xaddrs sont ceux de la machine initiale.
    DÉMONTRÉ : [code_inv_same_base] : un pas sans écriture ([same_base], T8LinkPriv7) conserve [code_inv].

    Ce qui MANQUE pour instancier [T8LinkPriv6.xs_runN_unique] avec [Inv := code_inv mem0 xa0] sur [main_path_prod] :
    - [store_cons] ([Prop] ci-dessous) : un pas [sw] dont l'adresse est dans la pile du processus conserve [code_inv]
      (les octets écrits sont disjoints du code ; [invalidateWrittenXAddrs] ne retire que les adresses écrites) :
      t8-kernel-link (T8StoreOther.store_bytes_other, CodeX/CB) ;
    - pour chaque pas, [CodeAtP] (de [code_inv] et de [UEnv] sur les adresses 0x2018.. ; même schéma que [uenv_prod_crt0]) ;
    - pour [sw] et [lbu], [pmp_gate Execute ...] ([pmp_gate_stack] pour les [sw] ; le [lbu] lit [msg], donc en dehors de la
      pile : sa garde PMP est celle du rodata, à établir) ;
    - [stepGP_sw] / [stepGP_lbu] ([T8LinkPrivG2]) pour l'état réduit (prod_link / [prod_crt0] donnent l'état à 0x2018). *)
From Coq Require Import ZArith List Lia Bool.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Primitives.
Require Import riscv.Platform.MetricLogging riscv.Platform.Run riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import processor.PrivPlatform processor.PmpSpec.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv6 t8.T8LinkPriv7.
Import ListNotations.
Local Open Scope Z_scope.

Local Arguments det_run : simpl never.

Definition main_path_prod : list Instruction :=
  map IInstruction [ Addi 30 2 0; Addi 2 2 (-16); Sw 2 30 0; Sw 2 1 4; Sw 2 8 8; Addi 8 0 0;
                     Addi 10 0 0; Auipc 11 0; Addi 11 11 108; Add 13 11 8; Lbu 11 13 0; Jal 1 44; Addi 17 0 1 ].

Lemma main_path_prod_length : length main_path_prod = 13%nat.
Proof. reflexivity. Qed.

Section Main.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  Definition code_inv (mem0: Mem) (xa0: XAddrs) (mp: MPrivMachine) : Prop :=
    (forall a, 0x2000 <= Zmod.unsigned a < 0x3000 -> map.get (getMem (getMachine (mpbase mp))) a = map.get mem0 a) /\
    (forall a, 0x2000 <= Zmod.unsigned a < 0x3000 -> In a xa0 -> In a (getXAddrs (getMachine (mpbase mp)))).

  Lemma code_inv_same_base mem0 xa0 mp mp1 : same_base mp mp1 -> code_inv mem0 xa0 mp -> code_inv mem0 xa0 mp1.
  Proof.
    intros [Hm Hx] [H1 H2]. split.
    - intros a Ha. rewrite Hm. exact (H1 a Ha).
    - intros a Ha Hin. rewrite Hx. exact (H2 a Ha Hin).
  Qed.

  (** L'énoncé qui manque (t8-kernel-link) : un pas [run1] d'un [sw] vers la pile du processus conserve [code_inv]. *)
  Definition store_cons (cs: PrivRegs) (md: PrivMode) (mem0: Mem) (xa0: XAddrs) : Prop :=
    forall a b imm mp mp1,
      code_inv mem0 xa0 mp ->
      CodeAtP cs md mp (Sw a b imm) ->
      det_run interp_action_priv (riscv.Platform.Run.run1 RV32IM : Mt unit) mp tt mp1 ->
      code_inv mem0 xa0 mp1.
End Main.

Print Assumptions code_inv_same_base.
