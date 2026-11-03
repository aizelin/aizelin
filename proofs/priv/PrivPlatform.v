(** * Plateforme « privilégiée » : MinimalMMIO + CSR + mode + traps.

    J3b/A (voir docs/j3b-zicsr-traps.md, §5 et §7).

    Idée : ne pas toucher à [RiscvMachine] ni à la plateforme [MinimalMMIO], dont dépendent tous
    les théorèmes du compilateur bedrock2, ni à riscv-coq.  On enveloppe l'état de [MinimalMMIO]
    dans un état plus riche ([PrivMachine]) et on interprète les primitives ainsi :
    - les primitives de CSR, de mode et la fin de cycle anticipée ([EndCycleEarly], c'est-à-dire
      un trap) sont traitées ici ;
    - toutes les autres sont déléguées telles quelles à [MinimalMMIO.interpret_action].

    Cette plateforme **est** la spécification du matériel privilégié.  Ses choix :
    - registres pris en charge : [mscratch], [mepc], [mtval], [mtvec] (champs base et mode),
      [mcause] (champs code et interruption), les bits [MIE], [MPIE], [MPP] de [mstatus], et
      (A3.0) les bits [MTIE], [MSIE], [MEIE] de [mie] et [MSIP] de [mip], tous lisibles et
      écrivables par les instructions CSR ; les champs S et U que [getCSR]/[setCSR] de riscv-coq
      touchent en lisant ou écrivant [mstatus], [mie], [mip], [sstatus], [sie], [sip], ainsi que
      [TSR], [TVM], [MXR], [SUM], [MTIP] et [MEIP], sont **figés à 0** ([frozen_field] :
      lecture 0, écriture sans effet) ; tout autre champ est un **échec de plateforme** (exclu
      des théorèmes) ;
    - [MEPC] est WARL : les deux bits de poids faible sont forcés à 0 (IALIGN = 32), donc le pc
      reste aligné sur 4 après [mret] ; [MPP] n'accepte que 0 (User) et 3 (Machine) ;
    - un trap ([EndCycleEarly]) corrige les écarts de [raiseExceptionWithInfo] (voir
      [gap-analysis.md]) : au moment où il arrive, le mode et [MIE] n'ont pas encore changé, donc
      la plateforme finalise : [MPP] ← mode courant, [MPIE] ← [MIE], [MIE] ← 0, [MCauseInterrupt]
      ← 0, mode ← Machine.  Elle n'accepte que les causes que le matériel reflète exactement
      ([trap_ok]) ; les autres sont des échecs de plateforme.

    - (A4.2) les accès aux données sont vérifiés par la PMP (voir [pmp_gate] plus bas) ; isa-conf2 lot C : avec
      [MPRV] = 1, ceux du mode M le sont avec le mode [MPP] ([data_mode]).

    Lemme central ([mcomp_sat_embed]) : un calcul qui est sûr sur [MetricMinimalMMIO] (donc qui
    n'utilise ni CSR ni mode ni trap) l'est aussi sur la plateforme privilégiée, avec les mêmes
    postconditions, quels que soient les registres privilégiés et le mode, pourvu que la PMP
    permette tout accès (A4.2 ; c'est le cas PMP éteinte en mode M, [pmp_gate_off]). *)

From Coq Require Import ZArith List.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.LeakageOfInstr.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.CSRField.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Platform.MinimalMMIO.
Require Import processor.DecodeValid.
Require Import processor.PmpSpec.
Import ListNotations.

Local Open Scope Z_scope.

(** Registres privilégiés de la spécification (un champ de CSR par champ d'enregistrement). *)
Record PrivRegs := mkPrivRegs {
  r_mscratch: Z; r_mepc: Z; r_mtval: Z;
  r_mtvb: Z; r_mtvm: Z;       (* MTVecBase, MTVecMode *)
  r_mcc: Z; r_mci: Z;         (* MCauseCode, MCauseInterrupt *)
  r_mie: Z; r_mpie: Z; r_mpp: Z;
  (* A3.0 : bits d'activation et d'attente des interruptions M (ajoutés à la fin : la
     numérotation des champs du matériel, hf1 à hf9, ne change pas). *)
  r_mtie: Z; r_msie: Z; r_meie: Z;   (* MTIE, MSIE, MEIE : mémorisés *)
  r_msip: Z;                          (* MSIP : isa-conf, en lecture seule (un seul cœur, pas de registre msip) ;
                                         reste à sa valeur de reset, 0 *)
  (* A4.0 : registres de la protection mémoire (PMP), ajoutés à la fin ; pmpcfg0 est WARL (A4.2 : bits R W X et bit bas
     de A de chaque octet, donc A dans {OFF, TOR} ; verrou L et bits réservés à 0 ; isa-conf : W sans R légalisé,
     [pmp_legal]), les pmpaddr sont des mots entiers. *)
  r_pmpcfg0: Z; r_pmpaddr0: Z; r_pmpaddr1: Z; r_pmpaddr2: Z; r_pmpaddr3: Z;
  (* isa-conf2 : mstatus.TW (bit 21), écrivable (wfi reste sans effet, ce que l'ISA permet : il se termine aussitôt) ;
     mstatus.MPRV (bit 17), écrivable depuis le lot C : les accès aux données du mode M passent par la PMP avec le
     mode [MPP] ([data_mode]), et [mret] vers le mode U le remet à 0 (patches/riscv-coq/0006) *)
  r_tw: Z; r_mprv: Z;
}.

(** Champs que le cœur (M + U, sans S) fige à 0 : lecture 0, écriture ignorée (décision D7 de
    docs/j3b-zicsr-traps.md §8.2) — champs de S et d'U que [getCSR]/[setCSR] de riscv-coq touchent
    en lisant ou écrivant [mstatus], [mie], [mip], [sstatus], [sie], [sip] ; [TSR], [TVM],
    [MXR], [SUM] (isa-conf2 : [TW] et [MPRV] ne sont plus figés) ; [MTIP] et [MEIP] (lecture seule, sans source avant A3.2) ; isa-conf : les compteurs
    [mcycle] et [minstret] (lus 0, écart consigné dans docs/spec-sail.md) et les bits de [mcounteren] (aucun compteur
    de niveau U). *)
Definition frozen_field (f: CSRField) : bool :=
  match f with
  | TSR | TVM | MXR | SUM | SPP | SPIE | SIE   (* isa-conf2 : TW et MPRV ne sont plus figés *)
  | MEIP | SEIP | UEIP | MTIP | STIP | UTIP | SSIP | USIP
  | SEIE | STIE | SSIE
  | MCycle | MInstRet | MHPM | MIR | MTM | MCY => true
  | _ => false
  end.

(** [misa] se lit par ses champs [MXL] (1 : RV32) et [Extensions] (0x101100 : I, bit 8, M, bit 12, et U, bit 20,
    le mode utilisateur), donc 0x40101100, comme le matériel ([patches/kami/0013]) ; son écriture est sans effet
    ([setCSR MISA] de riscv-coq
    n'écrit aucun champ).  Jusqu'au 2026-10-28, [Extensions] n'avait pas de valeur et la lecture de [misa] était
    un échec de plateforme (docs/misa-fence-cadrage.md). *)
Definition regs_get (r: PrivRegs) (f: CSRField) : option Z :=
  match f with
  | MXL => Some 1
  | Extensions => Some 1052928
  | MScratch => Some r.(r_mscratch)
  | MEPC => Some r.(r_mepc)
  | MTVal => Some r.(r_mtval)
  | MTVecBase => Some r.(r_mtvb)
  | MTVecMode => Some r.(r_mtvm)
  | MCauseCode => Some r.(r_mcc)
  | MCauseInterrupt => Some r.(r_mci)
  | MIE => Some r.(r_mie)
  | MPIE => Some r.(r_mpie)
  | MPP => Some r.(r_mpp)
  | MTIE => Some r.(r_mtie)
  | MSIE => Some r.(r_msie)
  | MEIE => Some r.(r_meie)
  | MSIP => Some r.(r_msip)
  | PMPCfg0 => Some r.(r_pmpcfg0)
  | PMPAddr0 => Some r.(r_pmpaddr0)
  | PMPAddr1 => Some r.(r_pmpaddr1)
  | PMPAddr2 => Some r.(r_pmpaddr2)
  | PMPAddr3 => Some r.(r_pmpaddr3)
  | TW => Some r.(r_tw)
  | MPRV => Some r.(r_mprv)
  | _ => if frozen_field f then Some 0 else None
  end.

(** Mises à jour de champ : chacune ne touche que son champ. *)
Definition set_mscratch (r: PrivRegs) (v: Z) : PrivRegs :=
  mkPrivRegs v r.(r_mepc) r.(r_mtval) r.(r_mtvb) r.(r_mtvm) r.(r_mcc) r.(r_mci) r.(r_mie) r.(r_mpie) r.(r_mpp)
             r.(r_mtie) r.(r_msie) r.(r_meie) r.(r_msip) r.(r_pmpcfg0) r.(r_pmpaddr0) r.(r_pmpaddr1) r.(r_pmpaddr2) r.(r_pmpaddr3) r.(r_tw) r.(r_mprv).
Definition set_mepc (r: PrivRegs) (v: Z) : PrivRegs := (* WARL : alignement sur 4 *)
  mkPrivRegs r.(r_mscratch) (Z.land v (-4)) r.(r_mtval) r.(r_mtvb) r.(r_mtvm) r.(r_mcc) r.(r_mci) r.(r_mie) r.(r_mpie) r.(r_mpp)
             r.(r_mtie) r.(r_msie) r.(r_meie) r.(r_msip) r.(r_pmpcfg0) r.(r_pmpaddr0) r.(r_pmpaddr1) r.(r_pmpaddr2) r.(r_pmpaddr3) r.(r_tw) r.(r_mprv).
Definition set_mtval (r: PrivRegs) (v: Z) : PrivRegs :=
  mkPrivRegs r.(r_mscratch) r.(r_mepc) v r.(r_mtvb) r.(r_mtvm) r.(r_mcc) r.(r_mci) r.(r_mie) r.(r_mpie) r.(r_mpp)
             r.(r_mtie) r.(r_msie) r.(r_meie) r.(r_msip) r.(r_pmpcfg0) r.(r_pmpaddr0) r.(r_pmpaddr1) r.(r_pmpaddr2) r.(r_pmpaddr3) r.(r_tw) r.(r_mprv).
Definition set_mtvb (r: PrivRegs) (v: Z) : PrivRegs :=
  mkPrivRegs r.(r_mscratch) r.(r_mepc) r.(r_mtval) v r.(r_mtvm) r.(r_mcc) r.(r_mci) r.(r_mie) r.(r_mpie) r.(r_mpp)
             r.(r_mtie) r.(r_msie) r.(r_meie) r.(r_msip) r.(r_pmpcfg0) r.(r_pmpaddr0) r.(r_pmpaddr1) r.(r_pmpaddr2) r.(r_pmpaddr3) r.(r_tw) r.(r_mprv).
Definition set_mtvm (r: PrivRegs) (v: Z) : PrivRegs :=
  mkPrivRegs r.(r_mscratch) r.(r_mepc) r.(r_mtval) r.(r_mtvb) v r.(r_mcc) r.(r_mci) r.(r_mie) r.(r_mpie) r.(r_mpp)
             r.(r_mtie) r.(r_msie) r.(r_meie) r.(r_msip) r.(r_pmpcfg0) r.(r_pmpaddr0) r.(r_pmpaddr1) r.(r_pmpaddr2) r.(r_pmpaddr3) r.(r_tw) r.(r_mprv).
Definition set_mcc (r: PrivRegs) (v: Z) : PrivRegs :=
  mkPrivRegs r.(r_mscratch) r.(r_mepc) r.(r_mtval) r.(r_mtvb) r.(r_mtvm) v r.(r_mci) r.(r_mie) r.(r_mpie) r.(r_mpp)
             r.(r_mtie) r.(r_msie) r.(r_meie) r.(r_msip) r.(r_pmpcfg0) r.(r_pmpaddr0) r.(r_pmpaddr1) r.(r_pmpaddr2) r.(r_pmpaddr3) r.(r_tw) r.(r_mprv).
Definition set_mci (r: PrivRegs) (v: Z) : PrivRegs :=
  mkPrivRegs r.(r_mscratch) r.(r_mepc) r.(r_mtval) r.(r_mtvb) r.(r_mtvm) r.(r_mcc) v r.(r_mie) r.(r_mpie) r.(r_mpp)
             r.(r_mtie) r.(r_msie) r.(r_meie) r.(r_msip) r.(r_pmpcfg0) r.(r_pmpaddr0) r.(r_pmpaddr1) r.(r_pmpaddr2) r.(r_pmpaddr3) r.(r_tw) r.(r_mprv).
Definition set_mie (r: PrivRegs) (v: Z) : PrivRegs :=
  mkPrivRegs r.(r_mscratch) r.(r_mepc) r.(r_mtval) r.(r_mtvb) r.(r_mtvm) r.(r_mcc) r.(r_mci) v r.(r_mpie) r.(r_mpp)
             r.(r_mtie) r.(r_msie) r.(r_meie) r.(r_msip) r.(r_pmpcfg0) r.(r_pmpaddr0) r.(r_pmpaddr1) r.(r_pmpaddr2) r.(r_pmpaddr3) r.(r_tw) r.(r_mprv).
Definition set_mpie (r: PrivRegs) (v: Z) : PrivRegs :=
  mkPrivRegs r.(r_mscratch) r.(r_mepc) r.(r_mtval) r.(r_mtvb) r.(r_mtvm) r.(r_mcc) r.(r_mci) r.(r_mie) v r.(r_mpp)
             r.(r_mtie) r.(r_msie) r.(r_meie) r.(r_msip) r.(r_pmpcfg0) r.(r_pmpaddr0) r.(r_pmpaddr1) r.(r_pmpaddr2) r.(r_pmpaddr3) r.(r_tw) r.(r_mprv).
Definition set_mpp (r: PrivRegs) (v: Z) : PrivRegs := (* WARL : seulement User (0) et Machine (3) *)
  if orb (Z.eqb v 0) (Z.eqb v 3)
  then mkPrivRegs r.(r_mscratch) r.(r_mepc) r.(r_mtval) r.(r_mtvb) r.(r_mtvm) r.(r_mcc) r.(r_mci) r.(r_mie) r.(r_mpie) v
                  r.(r_mtie) r.(r_msie) r.(r_meie) r.(r_msip) r.(r_pmpcfg0) r.(r_pmpaddr0) r.(r_pmpaddr1) r.(r_pmpaddr2) r.(r_pmpaddr3) r.(r_tw) r.(r_mprv)
  else r.
Definition set_mtie (r: PrivRegs) (v: Z) : PrivRegs :=
  mkPrivRegs r.(r_mscratch) r.(r_mepc) r.(r_mtval) r.(r_mtvb) r.(r_mtvm) r.(r_mcc) r.(r_mci) r.(r_mie) r.(r_mpie) r.(r_mpp)
             v r.(r_msie) r.(r_meie) r.(r_msip) r.(r_pmpcfg0) r.(r_pmpaddr0) r.(r_pmpaddr1) r.(r_pmpaddr2) r.(r_pmpaddr3) r.(r_tw) r.(r_mprv).
Definition set_msie (r: PrivRegs) (v: Z) : PrivRegs :=
  mkPrivRegs r.(r_mscratch) r.(r_mepc) r.(r_mtval) r.(r_mtvb) r.(r_mtvm) r.(r_mcc) r.(r_mci) r.(r_mie) r.(r_mpie) r.(r_mpp)
             r.(r_mtie) v r.(r_meie) r.(r_msip) r.(r_pmpcfg0) r.(r_pmpaddr0) r.(r_pmpaddr1) r.(r_pmpaddr2) r.(r_pmpaddr3) r.(r_tw) r.(r_mprv).
Definition set_meie (r: PrivRegs) (v: Z) : PrivRegs :=
  mkPrivRegs r.(r_mscratch) r.(r_mepc) r.(r_mtval) r.(r_mtvb) r.(r_mtvm) r.(r_mcc) r.(r_mci) r.(r_mie) r.(r_mpie) r.(r_mpp)
             r.(r_mtie) r.(r_msie) v r.(r_msip) r.(r_pmpcfg0) r.(r_pmpaddr0) r.(r_pmpaddr1) r.(r_pmpaddr2) r.(r_pmpaddr3) r.(r_tw) r.(r_mprv).
Definition set_msip (r: PrivRegs) (v: Z) : PrivRegs :=
  mkPrivRegs r.(r_mscratch) r.(r_mepc) r.(r_mtval) r.(r_mtvb) r.(r_mtvm) r.(r_mcc) r.(r_mci) r.(r_mie) r.(r_mpie) r.(r_mpp)
             r.(r_mtie) r.(r_msie) r.(r_meie) v r.(r_pmpcfg0) r.(r_pmpaddr0) r.(r_pmpaddr1) r.(r_pmpaddr2) r.(r_pmpaddr3) r.(r_tw) r.(r_mprv).

Definition set_pmpcfg0 (r: PrivRegs) (v: Z) : PrivRegs :=
  mkPrivRegs r.(r_mscratch) r.(r_mepc) r.(r_mtval) r.(r_mtvb) r.(r_mtvm) r.(r_mcc) r.(r_mci) r.(r_mie) r.(r_mpie) r.(r_mpp) r.(r_mtie) r.(r_msie) r.(r_meie) r.(r_msip) (pmp_legal v) r.(r_pmpaddr0) r.(r_pmpaddr1) r.(r_pmpaddr2) r.(r_pmpaddr3) r.(r_tw) r.(r_mprv).
Definition set_pmpaddr0 (r: PrivRegs) (v: Z) : PrivRegs :=
  mkPrivRegs r.(r_mscratch) r.(r_mepc) r.(r_mtval) r.(r_mtvb) r.(r_mtvm) r.(r_mcc) r.(r_mci) r.(r_mie) r.(r_mpie) r.(r_mpp) r.(r_mtie) r.(r_msie) r.(r_meie) r.(r_msip) r.(r_pmpcfg0) v r.(r_pmpaddr1) r.(r_pmpaddr2) r.(r_pmpaddr3) r.(r_tw) r.(r_mprv).
Definition set_pmpaddr1 (r: PrivRegs) (v: Z) : PrivRegs :=
  mkPrivRegs r.(r_mscratch) r.(r_mepc) r.(r_mtval) r.(r_mtvb) r.(r_mtvm) r.(r_mcc) r.(r_mci) r.(r_mie) r.(r_mpie) r.(r_mpp) r.(r_mtie) r.(r_msie) r.(r_meie) r.(r_msip) r.(r_pmpcfg0) r.(r_pmpaddr0) v r.(r_pmpaddr2) r.(r_pmpaddr3) r.(r_tw) r.(r_mprv).
Definition set_pmpaddr2 (r: PrivRegs) (v: Z) : PrivRegs :=
  mkPrivRegs r.(r_mscratch) r.(r_mepc) r.(r_mtval) r.(r_mtvb) r.(r_mtvm) r.(r_mcc) r.(r_mci) r.(r_mie) r.(r_mpie) r.(r_mpp) r.(r_mtie) r.(r_msie) r.(r_meie) r.(r_msip) r.(r_pmpcfg0) r.(r_pmpaddr0) r.(r_pmpaddr1) v r.(r_pmpaddr3) r.(r_tw) r.(r_mprv).
Definition set_pmpaddr3 (r: PrivRegs) (v: Z) : PrivRegs :=
  mkPrivRegs r.(r_mscratch) r.(r_mepc) r.(r_mtval) r.(r_mtvb) r.(r_mtvm) r.(r_mcc) r.(r_mci) r.(r_mie) r.(r_mpie) r.(r_mpp) r.(r_mtie) r.(r_msie) r.(r_meie) r.(r_msip) r.(r_pmpcfg0) r.(r_pmpaddr0) r.(r_pmpaddr1) r.(r_pmpaddr2) v r.(r_tw) r.(r_mprv).
Definition set_tw (r: PrivRegs) (v: Z) : PrivRegs :=
  mkPrivRegs r.(r_mscratch) r.(r_mepc) r.(r_mtval) r.(r_mtvb) r.(r_mtvm) r.(r_mcc) r.(r_mci) r.(r_mie) r.(r_mpie) r.(r_mpp) r.(r_mtie) r.(r_msie) r.(r_meie) r.(r_msip) r.(r_pmpcfg0) r.(r_pmpaddr0) r.(r_pmpaddr1) r.(r_pmpaddr2) r.(r_pmpaddr3) v r.(r_mprv).
Definition set_mprv (r: PrivRegs) (v: Z) : PrivRegs :=
  mkPrivRegs r.(r_mscratch) r.(r_mepc) r.(r_mtval) r.(r_mtvb) r.(r_mtvm) r.(r_mcc) r.(r_mci) r.(r_mie) r.(r_mpie) r.(r_mpp) r.(r_mtie) r.(r_msie) r.(r_meie) r.(r_msip) r.(r_pmpcfg0) r.(r_pmpaddr0) r.(r_pmpaddr1) r.(r_pmpaddr2) r.(r_pmpaddr3) r.(r_tw) v.

Definition regs_set (r: PrivRegs) (f: CSRField) (v: Z) : option PrivRegs :=
  match f with
  | MScratch => Some (set_mscratch r v)
  | MEPC => Some (set_mepc r v)
  | MTVal => Some (set_mtval r v)
  | MTVecBase => Some (set_mtvb r v)
  | MTVecMode => Some (set_mtvm r 0)   (* isa-conf : mode direct seul, MODE WARL relu 0 *)
  | MCauseCode => Some (set_mcc r v)
  | MCauseInterrupt => Some (set_mci r v)
  | MIE => Some (set_mie r v)
  | MPIE => Some (set_mpie r v)
  | MPP => Some (set_mpp r v)
  | MTIE => Some (set_mtie r v)
  | MSIE => Some (set_msie r v)
  | MEIE => Some (set_meie r v)
  | MSIP => Some r                     (* isa-conf : MSIP en lecture seule (un seul cœur, ISA §3.1.9) *)
  | PMPCfg0 => Some (set_pmpcfg0 r v)
  | PMPAddr0 => Some (set_pmpaddr0 r v)
  | PMPAddr1 => Some (set_pmpaddr1 r v)
  | PMPAddr2 => Some (set_pmpaddr2 r v)
  | PMPAddr3 => Some (set_pmpaddr3 r v)
  | TW => Some (set_tw r v)
  | MPRV => Some (set_mprv r v)
  | _ => if frozen_field f then Some r else None
  end.

(** Causes de trap que le matériel reflète : point d'arrêt (3), appel système depuis U (8) ou M
    (11), instruction illégale d'info nulle (2, permission CSR, [mret] en mode U, mot nul) ; saut
    ou branche à cible désalignée (0), dont [mtval] est la cible, donc un mot non multiple de 4
    (A2.2) ; instruction illégale (2) dont [mtval] est le mot, sauf s'il est d'opcode LOAD, STORE
    ou BRANCH (A2.3 : le matériel exécute ces encodages réservés comme [lw]/[sw]/branche non prise,
    ce n'est donc pas un trap qu'il sait lever : échec de plateforme, [memop]). *)
Definition trap_ok (r: PrivRegs) : Prop :=
  (r.(r_mtval) = 0 /\ (r.(r_mcc) = 2 \/ r.(r_mcc) = 3 \/ r.(r_mcc) = 8 \/ r.(r_mcc) = 11))
  \/ (r.(r_mcc) = 0 /\ r.(r_mtval) mod 4 <> 0)
  \/ (r.(r_mcc) = 2 /\ memop r.(r_mtval) = false).

(** Finalisation d'un trap levé depuis le mode [md] (voir l'en-tête). *)
Definition trap_final (md: PrivMode) (r: PrivRegs) : PrivRegs :=
  mkPrivRegs r.(r_mscratch) r.(r_mepc) r.(r_mtval) r.(r_mtvb) r.(r_mtvm) r.(r_mcc) 0
             0 r.(r_mie) (encodePrivMode md) r.(r_mtie) r.(r_msie) r.(r_meie) r.(r_msip) r.(r_pmpcfg0) r.(r_pmpaddr0) r.(r_pmpaddr1) r.(r_pmpaddr2) r.(r_pmpaddr3) r.(r_tw) r.(r_mprv).

(** * Protection mémoire (A4.2, docs/j3b-zicsr-traps.md §9.8, décision P4)

    Les accès aux données (primitives de chargement et de rangement de source [Execute]) sont
    vérifiés par [pmp_ok] ([PmpSpec.v]) ; un accès refusé ne touche pas la mémoire et termine le
    pas comme un trap : cause 5 (chargement) ou 7 (rangement), [mtval] = l'adresse, [mepc] = le pc,
    [MPIE] ← [MIE], [MIE] ← 0, [MPP] ← mode, mode ← Machine, pc ← base de [mtvec].  C4b
    (docs/c4-isolation-memoire.md §8) : le fetch (source [Fetch], accès [Instr], 4 octets) est
    vérifié de la même façon, cause 1, [mtval] = [mepc] = le pc. *)
Definition pmp_okR (r: PrivRegs) (md: PrivMode) (at_: AccessType) (addr sz: Z) : bool :=
  pmp_ok r.(r_pmpcfg0) r.(r_pmpaddr0) r.(r_pmpaddr1) r.(r_pmpaddr2) r.(r_pmpaddr3) md at_ addr sz.

(** isa-conf2 lot C : mode avec lequel la PMP vérifie un accès aux données ; en mode M avec [MPRV] = 1, c'est le
    mode [MPP] (ISA privilégiée §3.1.6.3 ; [MPP] ne vaut que 0 ou 3, donc User ou Machine). *)
Definition data_mode (r: PrivRegs) (md: PrivMode) : PrivMode :=
  match md with
  | Machine => if Z.eqb r.(r_mprv) 1 then decodePrivMode r.(r_mpp) else Machine
  | _ => md
  end.

Definition pmp_gate (src: SourceType) (r: PrivRegs) (md: PrivMode) (at_: AccessType) (addr sz: Z) : bool :=
  match src with
  | Execute => pmp_okR r (data_mode r md) at_ addr sz
  | Fetch => match md with Machine => true | _ => pmp_okR r md at_ addr sz end
  | VirtualMemory => true
  end.

(** C4b : un fetch aligné de 4 octets ne tient que dans un seul mot, donc en mode M (sans verrou) il ne peut
    échouer : seul le mode U est contraint (bit X de l'entrée qui décide).  Le matériel s'accorde avec cette
    garde pour tout pc aligné (invariant de [states_related]). *)
Definition pmp_fetchR (r: PrivRegs) (md: PrivMode) (addr: Z) : bool := pmp_gate Fetch r md Instr addr 4.

(** Type d'accès d'un chargement selon sa source : le fetch est un accès instruction (C4b). *)
Definition ld_access (src: SourceType) : AccessType :=
  match src with Fetch => Instr | _ => Load end.

Definition pmp_cause (at_: AccessType) : Z :=
  match at_ with Instr => 1 | Load => 5 | Store => 7 end.

Definition pmp_fault_final (md: PrivMode) (pc addr cause: Z) (r: PrivRegs) : PrivRegs :=
  mkPrivRegs r.(r_mscratch) (Z.land pc (-4)) addr r.(r_mtvb) r.(r_mtvm) cause 0
             0 r.(r_mie) (encodePrivMode md) r.(r_mtie) r.(r_msie) r.(r_meie) r.(r_msip) r.(r_pmpcfg0) r.(r_pmpaddr0) r.(r_pmpaddr1) r.(r_pmpaddr2) r.(r_pmpaddr3) r.(r_tw) r.(r_mprv).

(** PMP éteinte ([pmpcfg0] = 0) en mode M : tout accès est permis. *)
Lemma pmp_gate_off src r at_ a n :
  r.(r_pmpcfg0) = 0 -> r.(r_mprv) = 0 -> pmp_gate src r Machine at_ a n = true.
Proof. intros H Hv. destruct src; cbv [pmp_gate pmp_okR data_mode]; rewrite ?H, ?Hv; reflexivity. Qed.

(** Sans [MPRV] ou hors du mode M, le mode des données est le mode courant. *)
Lemma data_mode_0 r md : r.(r_mprv) = 0 -> data_mode r md = md.
Proof. intros Hv. destruct md; cbv [data_mode]; rewrite ?Hv; reflexivity. Qed.
Lemma data_mode_U r : data_mode r User = User.
Proof. reflexivity. Qed.

(** * Interruptions (A3.1, docs/j3b-zicsr-traps.md §8.3)

    Sources : [MSIP] (mémorisé, écrit par [csrw mip]) et, depuis A3.2, [MTIP] = le bit [b] du fil du
    timer, **oracle** (quantifié universellement dans les théorèmes ; il n'est pas lu par [mip],
    écart consigné dans docs/tcb.md) ; [MEIP] vaut 0.  Cause = [2^31 + 3] (MSI) ou [2^31 + 7] (MTI).  L'interruption prend la place de l'instruction qui
    arrive au commit (précise : registres et mémoire inchangés) ; elle se comporte comme un trap
    pour [mepc] (= pc, aligné), [mtval] (= 0), [MPIE] ← [MIE], [MIE] ← 0, [MPP] ← mode, mode ←
    Machine, pc ← base de [mtvec] (mode direct). *)
Definition irq_pend (r: PrivRegs) (b: bool) : bool :=
  orb (andb (Z.eqb r.(r_msie) 1) (Z.eqb r.(r_msip) 1)) (andb (Z.eqb r.(r_mtie) 1) b).

(** Une interruption est prise pour les registres [r] et le mode [md] : une source est en attente
    et activée ([irq_pend]), et le mode l'autorise (en mode U elles sont toujours autorisées, en
    mode M il faut [MIE]). *)
Definition irq_takenR (r: PrivRegs) (md: PrivMode) (b: bool) : Prop :=
  irq_pend r b = true /\ (md = User \/ (md = Machine /\ r.(r_mie) = 1)).

(** Code de la cause : MSI (3) l'emporte sur MTI (7) (A3.2, priorité de la spécification privilégiée
    entre ces deux sources) ; le mot [mcause] est [2^31 + code]. *)
Definition irq_code (r: PrivRegs) : Z :=
  if andb (Z.eqb r.(r_msie) 1) (Z.eqb r.(r_msip) 1) then 3 else 7.
Definition irq_mcause (r: PrivRegs) : Z := 2 ^ 31 + irq_code r.

(** Finalisation d'une interruption prise en mode [md] au compteur ordinal [pc] (valeur non signée). *)
Definition irq_final (md: PrivMode) (pc: Z) (r: PrivRegs) : PrivRegs :=
  mkPrivRegs r.(r_mscratch) (Z.land pc (-4)) 0 r.(r_mtvb) r.(r_mtvm) (irq_code r) 1
             0 r.(r_mie) (encodePrivMode md) r.(r_mtie) r.(r_msie) r.(r_meie) r.(r_msip) r.(r_pmpcfg0) r.(r_pmpaddr0) r.(r_pmpaddr1) r.(r_pmpaddr2) r.(r_pmpaddr3) r.(r_tw) r.(r_mprv).

Section Priv.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.

  Record PrivMachine := mkPrivMachine {
    pbase: RiscvMachine;       (* registres, pc, mémoire, journal MMIO : comme MinimalMMIO *)
    pcsrs: PrivRegs;
    pmode: PrivMode;
  }.

  Definition withBase(b: RiscvMachine)(s: PrivMachine): PrivMachine :=
    mkPrivMachine b s.(pcsrs) s.(pmode).

  (** Un trap : l'état final est celui où le PC a déjà été redirigé (par [raiseExceptionWithInfo]),
      on y applique [updatePc] comme MinimalMMIO, puis la finalisation. *)
  Definition finalize_trap (s: PrivMachine) : PrivMachine :=
    mkPrivMachine (MinimalMMIO.updatePc s.(pbase)) (trap_final s.(pmode) s.(pcsrs)) Machine.

  (** Faute d'accès PMP (A4.2) : l'état après le trap, depuis l'état [s] de l'instruction fautive. *)
  Definition pmp_fault (s: PrivMachine) (at_: AccessType) (addr: word) : PrivMachine :=
    mkPrivMachine
      (MinimalMMIO.updatePc (RiscvMachine.withNextPc (ZToReg (s.(pcsrs).(r_mtvb) * 4)) s.(pbase)))
      (pmp_fault_final s.(pmode) (regToZ_unsigned s.(pbase).(RiscvMachine.getPc)) (regToZ_unsigned addr)
                       (pmp_cause at_) s.(pcsrs))
      Machine.

  Definition interpret_priv (a: riscv_primitive) (s: PrivMachine) :
    (primitive_result a -> PrivMachine -> Prop) -> (PrivMachine -> Prop) -> Prop :=
    match a return ((primitive_result a -> PrivMachine -> Prop) -> (PrivMachine -> Prop) -> Prop) with
    | GetCSRField f => fun postF postA =>
        match regs_get s.(pcsrs) f with
        | Some v => postF v s
        | None => False
        end
    | SetCSRField f v => fun postF postA =>
        match regs_set s.(pcsrs) f v with
        | Some r => postF tt (mkPrivMachine s.(pbase) r s.(pmode))
        | None => False
        end
    | GetPrivMode => fun postF postA => postF s.(pmode) s
    | SetPrivMode m => fun postF postA =>
        postF tt (mkPrivMachine s.(pbase) s.(pcsrs) m)
    | EndCycleEarly _ => fun postF postA =>
        trap_ok s.(pcsrs) /\ postA (finalize_trap s)
    | LoadByte src addr => fun postF postA =>
        if pmp_gate src s.(pcsrs) s.(pmode) (ld_access src) (regToZ_unsigned addr) 1
        then interpret_action (LoadByte src addr) s.(pbase)
               (fun r b => postF r (withBase b s))
               (fun b => postA (withBase b s))
        else postA (pmp_fault s (ld_access src) addr)
    | LoadHalf src addr => fun postF postA =>
        if pmp_gate src s.(pcsrs) s.(pmode) (ld_access src) (regToZ_unsigned addr) 2
        then interpret_action (LoadHalf src addr) s.(pbase)
               (fun r b => postF r (withBase b s))
               (fun b => postA (withBase b s))
        else postA (pmp_fault s (ld_access src) addr)
    | LoadWord src addr => fun postF postA =>
        if pmp_gate src s.(pcsrs) s.(pmode) (ld_access src) (regToZ_unsigned addr) 4
        then interpret_action (LoadWord src addr) s.(pbase)
               (fun r b => postF r (withBase b s))
               (fun b => postA (withBase b s))
        else postA (pmp_fault s (ld_access src) addr)
    | StoreByte src addr v => fun postF postA =>
        if pmp_gate src s.(pcsrs) s.(pmode) Store (regToZ_unsigned addr) 1
        then interpret_action (StoreByte src addr v) s.(pbase)
               (fun r b => postF r (withBase b s))
               (fun b => postA (withBase b s))
        else postA (pmp_fault s Store addr)
    | StoreHalf src addr v => fun postF postA =>
        if pmp_gate src s.(pcsrs) s.(pmode) Store (regToZ_unsigned addr) 2
        then interpret_action (StoreHalf src addr v) s.(pbase)
               (fun r b => postF r (withBase b s))
               (fun b => postA (withBase b s))
        else postA (pmp_fault s Store addr)
    | StoreWord src addr v => fun postF postA =>
        if pmp_gate src s.(pcsrs) s.(pmode) Store (regToZ_unsigned addr) 4
        then interpret_action (StoreWord src addr v) s.(pbase)
               (fun r b => postF r (withBase b s))
               (fun b => postA (withBase b s))
        else postA (pmp_fault s Store addr)
    | a0 => fun postF postA =>
        interpret_action a0 s.(pbase)
          (fun r b => postF r (withBase b s))
          (fun b => postA (withBase b s))
    end.

  Lemma interpret_priv_weaken_post a (postF1 postF2: _ -> _ -> Prop) (postA1 postA2: _ -> Prop):
    (forall r s, postF1 r s -> postF2 r s) ->
    (forall s, postA1 s -> postA2 s) ->
    forall s, interpret_priv a s postF1 postA1 -> interpret_priv a s postF2 postA2.
  Proof.
    intros HF HA s H.
    destruct a; cbn [interpret_priv] in *;
      try solve [destruct (regs_get _ _); eauto];
      try solve [destruct (regs_set _ _ _); eauto];
      try solve [eauto];
      try solve [destruct H as [Hok H]; split; eauto];
      try solve [match goal with
                 | H: context [if pmp_gate ?a ?b ?c ?d ?e ?f then _ else _] |- _ =>
                     destruct (pmp_gate a b c d e f);
                     [ (eapply interpret_action_weaken_post; [| |exact H]; eauto) | eauto ]
                 end];
      (eapply interpret_action_weaken_post; [| |exact H]; eauto).
  Qed.

  (** Lemme d'enfouissement, pour une primitive. *)
  (** A4.2 : il faut que la PMP permette tout accès ([pmp_gate_off] : PMP éteinte en mode M). *)
  Lemma interpret_embed a (b: RiscvMachine) cs md
        (postF: primitive_result a -> RiscvMachine -> Prop)
        (PostF: primitive_result a -> PrivMachine -> Prop) PostA :
    (forall src at_ x n, pmp_gate src cs md at_ x n = true) ->
    (forall r b', postF r b' -> PostF r (mkPrivMachine b' cs md)) ->
    interpret_action a b postF (fun _ => False) ->
    interpret_priv a (mkPrivMachine b cs md) PostF PostA.
  Proof.
    intros Hpmp HF H.
    destruct a; cbn [interpret_priv]; cbn [pcsrs pmode]; rewrite ?Hpmp;
      try (cbn [interpret_action] in H; contradiction);
      (eapply interpret_action_weaken_post; [intros; eauto | intros ? Hf; exact (False_rect _ Hf) | exact H]).
  Qed.

  (** Lemme d'enfouissement, pour un calcul complet : monade libre. *)
  Lemma interpret_embed_free {T} (p: free riscv_primitive primitive_result T)
        (b: RiscvMachine) cs md
        (postF: T -> RiscvMachine -> Prop) (PostF: T -> PrivMachine -> Prop) PostA :
    (forall src at_ x n, pmp_gate src cs md at_ x n = true) ->
    (forall r b', postF r b' -> PostF r (mkPrivMachine b' cs md)) ->
    free.interpret interpret_action p b postF (fun _ => False) ->
    free.interpret interpret_priv p (mkPrivMachine b cs md) PostF PostA.
  Proof.
    intros Hpmp. revert b. induction p as [a k IH | x]; intros b HF Hi.
    - cbv [free.interpret] in Hi |- *.
      cbn [free.interpret_fix free.interpret_body] in Hi |- *.
      eapply interpret_embed; [exact Hpmp | |exact Hi].
      intros r b' Hb'. eapply IH; [exact HF | exact Hb'].
    - exact (HF _ _ Hi).
  Qed.

End Priv.

(** * Version avec métriques : la plateforme sur laquelle le pont processeur est énoncé.

    Le théorème de pont de [KamiRiscvStep.v] et le théorème du compilateur parlent de
    [MetricMinimalMMIO] (état [MetricRiscvMachine], actions = couples (mise à jour des métriques,
    primitive)), pas de [MinimalMMIO] nu.  On refait donc l'enveloppe au-dessus de cette version :
    même idée, mêmes lemmes.  La satisfaction [mcomp_sat_priv] a **deux** postconditions :
    [postF] pour une fin normale du calcul, [postA] pour une fin anticipée (un trap). *)
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Spec.Primitives.

Section MetricPriv.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Local Notation M := (free action result).

  Record MPrivMachine := mkMPrivMachine {
    mpbase: MetricRiscvMachine;
    mpcsrs: PrivRegs;
    mpmode: PrivMode;
  }.

  Definition rewrap (a: (MetricLog -> MetricLog) * riscv_primitive) (s: MPrivMachine)
             (p: PrivMachine) : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine p.(pbase) (fst a s.(mpbase).(getMetrics)))
                   p.(pcsrs) p.(pmode).

  Definition interp_action_priv (a: (MetricLog -> MetricLog) * riscv_primitive)
             (s: MPrivMachine) (postF: primitive_result (snd a) -> MPrivMachine -> Prop)
             (postA: MPrivMachine -> Prop) : Prop :=
    interpret_priv (snd a) (mkPrivMachine s.(mpbase).(getMachine) s.(mpcsrs) s.(mpmode))
      (fun r p => postF r (rewrap a s p))
      (fun p => postA (rewrap a s p)).

  (** [mcomp_sat] de la plateforme privilégiée avec métriques, à deux postconditions. *)
  Definition mcomp_sat_priv {A} (m: M A) (s: MPrivMachine)
             (postF: A -> MPrivMachine -> Prop) (postA: MPrivMachine -> Prop) : Prop :=
    free.interpret interp_action_priv m s postF postA.

  (** Cas d'une instruction : [run1] se termine normalement ou par un trap, et dans les deux cas
      l'état final vérifie [post]. *)
  Definition sat_step (m: M unit) (s: MPrivMachine) (post: MPrivMachine -> Prop) : Prop :=
    mcomp_sat_priv m s (fun _ => post) post.

  (** Une interruption est prise dans l'état [s]. *)
  Definition irq_taken (b: bool) (s: MPrivMachine) : Prop := irq_takenR s.(mpcsrs) s.(mpmode) b.

  (** L'état après l'entrée d'interruption.  Les métriques sont celles d'un saut (comme un
      trap) : elles ne sont pas contraintes par le matériel. *)
  Definition irq_entry (s: MPrivMachine) : MPrivMachine :=
    let m := s.(mpbase).(getMachine) in
    mkMPrivMachine
      (mkMetricRiscvMachine
         (MinimalMMIO.updatePc (RiscvMachine.withNextPc (ZToReg (s.(mpcsrs).(r_mtvb) * 4)) m))
         (addMetricInstructions 1 (addMetricJumps 1 s.(mpbase).(getMetrics))))
      (irq_final s.(mpmode) (regToZ_unsigned m.(RiscvMachine.getPc)) s.(mpcsrs))
      Machine.

  (** Un pas de la spécification **permissive** (décision D1) : si une interruption est prise, son
      entrée vérifie la postcondition (avec [mtvec] en mode direct : sinon échec de plateforme,
      décision D8) ; et l'exécution normale d'une instruction vérifie aussi la postcondition (le
      matériel a le droit de retarder l'interruption jusqu'à l'instruction « Nm » suivante). *)
  Definition sat_step_irq (b: bool) (m: M unit) (s: MPrivMachine) (post: MPrivMachine -> Prop) : Prop :=
    (irq_taken b s -> s.(mpcsrs).(r_mtvm) = 0 /\ post (irq_entry s)) /\ sat_step m s post.

  Lemma interp_action_priv_weaken_post a (postF1 postF2: _ -> _ -> Prop) (postA1 postA2: _ -> Prop) :
    (forall r s, postF1 r s -> postF2 r s) ->
    (forall s, postA1 s -> postA2 s) ->
    forall s, interp_action_priv a s postF1 postA1 -> interp_action_priv a s postF2 postA2.
  Proof.
    intros HF HA s Hi. cbv [interp_action_priv] in *.
    eapply interpret_priv_weaken_post; [| | exact Hi]; cbn; eauto.
  Qed.

  (** Lemme d'enfouissement : un calcul sûr sur [MetricMinimalMMIO] l'est sur la plateforme
      privilégiée avec métriques, avec les mêmes postconditions (aux registres privilégiés et au
      mode près, qui ne changent pas), quelle que soit la postcondition de fin anticipée. *)
  Lemma mcomp_sat_embed {A} (m: M A) (b: MetricRiscvMachine) cs md
        (postF: A -> MetricRiscvMachine -> Prop) (PostF: A -> MPrivMachine -> Prop) PostA :
    (forall src at_ x n, pmp_gate src cs md at_ x n = true) ->
    (forall r b', postF r b' -> PostF r (mkMPrivMachine b' cs md)) ->
    free.interp interp_action m b postF ->
    mcomp_sat_priv m (mkMPrivMachine b cs md) PostF PostA.
  Proof.
    intros Hpmp. revert b. induction m as [a k IH | x]; intros b HF Hi.
    - cbv [mcomp_sat_priv free.interpret] in Hi |- *.
      cbn [free.interpret_fix free.interpret_body] in Hi |- *.
      cbn [free.interp_fix free.interp_body] in Hi.
      cbv [interp_action interp_action_priv] in Hi |- *.
      cbn [mpbase mpcsrs mpmode getMachine getMetrics].
      eapply interpret_embed; [exact Hpmp | | exact Hi].
      intros r b' Hb'. eapply IH; [exact HF | exact Hb'].
    - exact (HF _ _ Hi).
  Qed.

End MetricPriv.
