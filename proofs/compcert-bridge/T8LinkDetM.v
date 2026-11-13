(** * T8 (point (c) d'EcallLink) : primitives déterministes de [MinimalMMIO.interpret_action]

    Pour chaque primitive de [riscv_primitive] que l'exécution d'une instruction entière d'un segment utilisateur émet
    ([GetRegister], [SetRegister], [GetPC], [SetPC], [StartCycle], [EndCycleNormal], [LeakEvent], [LoadByte/Half/Word],
    [StoreByte/Half/Word]), la machine réelle sans MMIO est déterministe au sens de [T8LinkDet.DetAct] :
    - registres, compteur, début et fin de cycle, événement de fuite : sans hypothèse ;
    - lectures : sous l'hypothèse « les octets sont dans la mémoire [getMem] » ([Memory.load_bytes n … = Some v]) et, pour
      une lecture de source [Fetch], « l'adresse est exécutable » ; l'accès MMIO n'est donc pas pris ;
    - écritures : sous l'hypothèse « [Memory.store_bytes n … = Some m] ».
    [T8LinkDet.det_interpret] les compose le long d'un programme. *)
From Coq Require Import ZArith List Lia Bool.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.LittleEndianList.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Primitives.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import t8.T8LinkDet.
Import ListNotations.
Local Open Scope Z_scope.

Section DetM.
  Context {BW: Bitwidth 32} {Mem: map.map (bits 32) byte} {Regs: map.map Register (bits 32)} {mmio_spec: MMIOSpec}.
  Local Notation RM := (@RiscvMachine 32 Regs Mem BW).
  Local Notation IA := (fun (a : riscv_primitive) (s : RM) => @MinimalMMIO.interpret_action 32 BW Mem Regs _ a s).

  Lemma det_getreg (mach : RM) reg : DetAct IA (GetRegister reg) mach (MinimalMMIO.getReg (getRegs mach) reg) mach.
  Proof. intros postF postA. cbn [MinimalMMIO.interpret_action]. tauto. Qed.

  Lemma det_setreg (mach : RM) reg v :
    DetAct IA (SetRegister reg v) mach tt (withRegs (MinimalMMIO.setReg reg v (getRegs mach)) mach).
  Proof. intros postF postA. cbn [MinimalMMIO.interpret_action]. tauto. Qed.

  Lemma det_getpc (mach : RM) : DetAct IA GetPC mach (getPc mach) mach.
  Proof. intros postF postA. cbn [MinimalMMIO.interpret_action]. tauto. Qed.

  Lemma det_setpc (mach : RM) npc : DetAct IA (SetPC npc) mach tt (withNextPc npc mach).
  Proof. intros postF postA. cbn [MinimalMMIO.interpret_action]. tauto. Qed.

  Lemma det_startcycle (mach : RM) : DetAct IA StartCycle mach tt (withNextPc (Zmod.add (getPc mach) 4) mach).
  Proof. intros postF postA. cbn [MinimalMMIO.interpret_action]. tauto. Qed.

  Lemma det_endcycle (mach : RM) : DetAct IA EndCycleNormal mach tt (MinimalMMIO.updatePc mach).
  Proof. intros postF postA. cbn [MinimalMMIO.interpret_action]. tauto. Qed.

  Lemma det_leak (mach : RM) e : DetAct IA (LeakEvent e) mach tt (withLeakageEvent e mach).
  Proof. intros postF postA. cbn [MinimalMMIO.interpret_action]. tauto. Qed.

  (** Lectures dans la mémoire (pas de MMIO) ; la lecture de source [Fetch] exige l'adresse exécutable. *)
  Lemma det_loadbyte (mach : RM) c a v (Hx : c = Fetch -> isXAddr4 a (getXAddrs mach))
    (Hl : Memory.load_bytes 1 (getMem mach) a = Some v) : DetAct IA (LoadByte c a) mach v mach.
  Proof. intros postF postA. cbn [MinimalMMIO.interpret_action]. rewrite Hl. split; [intros [_ H]; exact H | intros H; exact (conj Hx H)]. Qed.

  Lemma det_loadhalf (mach : RM) c a v (Hx : c = Fetch -> isXAddr4 a (getXAddrs mach))
    (Hl : Memory.load_bytes 2 (getMem mach) a = Some v) : DetAct IA (LoadHalf c a) mach v mach.
  Proof. intros postF postA. cbn [MinimalMMIO.interpret_action]. rewrite Hl. split; [intros [_ H]; exact H | intros H; exact (conj Hx H)]. Qed.

  Lemma det_loadword (mach : RM) c a v (Hx : c = Fetch -> isXAddr4 a (getXAddrs mach))
    (Hl : Memory.load_bytes 4 (getMem mach) a = Some v) : DetAct IA (LoadWord c a) mach v mach.
  Proof. intros postF postA. cbn [MinimalMMIO.interpret_action]. rewrite Hl. split; [intros [_ H]; exact H | intros H; exact (conj Hx H)]. Qed.

  (** Écritures dans la mémoire (pas de MMIO). *)
  Lemma det_storebyte (mach : RM) c a v m (Hs : Memory.store_bytes 1 (getMem mach) a v = Some m) :
    DetAct IA (StoreByte c a v) mach tt (withXAddrs (invalidateWrittenXAddrs 1 a (getXAddrs mach)) (withMem m mach)).
  Proof. intros postF postA. cbn [MinimalMMIO.interpret_action]. unfold MinimalMMIO.store. rewrite Hs. tauto. Qed.

  Lemma det_storehalf (mach : RM) c a v m (Hs : Memory.store_bytes 2 (getMem mach) a v = Some m) :
    DetAct IA (StoreHalf c a v) mach tt (withXAddrs (invalidateWrittenXAddrs 2 a (getXAddrs mach)) (withMem m mach)).
  Proof. intros postF postA. cbn [MinimalMMIO.interpret_action]. unfold MinimalMMIO.store. rewrite Hs. tauto. Qed.

  Lemma det_storeword (mach : RM) c a v m (Hs : Memory.store_bytes 4 (getMem mach) a v = Some m) :
    DetAct IA (StoreWord c a v) mach tt (withXAddrs (invalidateWrittenXAddrs 4 a (getXAddrs mach)) (withMem m mach)).
  Proof. intros postF postA. cbn [MinimalMMIO.interpret_action]. unfold MinimalMMIO.store. rewrite Hs. tauto. Qed.
End DetM.

Print Assumptions det_getreg.
Print Assumptions det_endcycle.
Print Assumptions det_loadword.
Print Assumptions det_storeword.
