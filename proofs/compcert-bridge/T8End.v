(** * T8 (bout en bout) : branchement du contrat de l'[ecall] sur les exécutions concrètes.

    DÉMONTRÉ.
    - [stepsE_ecall_plug] : [stepsE] consomme [ecall_contract] comme une quantification universelle sur l'état d'arrivée ;
      instancié avec l'état réduit [s'] en relation avec la machine de reprise, il fait avancer la suite d'instructions.
    - [w_of_event], [ecall_contract_img_event] : à la reprise, la valeur de [a1] est [ZToReg (Int.unsigned n)] pour
      [n = Int.repr (Wspec …)] (T8KernelSp.v) : c'est l'hypothèse [Hw] de [sim_ext_recv] (T8Ext.v) quand l'événement
      [Event_syscall "sys_recv" [EVint a] (EVint n)] de [T8Sem.recv_call] rend ce [n] ([recv_call] accepte tout [n]).

    CE QUI NE S'EMBOÎTE PAS (listé, pas adapté) :
    1. [producer_run_loop_sys] / [consumer_run_loop_sys] (T8Sem.v) produisent un [stepsE] universel en l'état d'arrivée de
       chaque [ecall] ; il n'y a pas de théorème qui dise que l'état réduit à l'[ecall] est en relation ([Rm]) avec la machine
       [m] de la trappe du noyau.  La machine [m] vient de [user_UTR] (« toute exécution de la phase utilisateur atteint une
       trappe »), qui quantifie sur toutes les exécutions ; relier [m] à l'état réduit demande [run1_restriction] le long du
       segment puis le déterminisme de la machine réelle sur ces instructions (sans MMIO) pour identifier l'exécution du noyau
       à celle du réduit : non fait ; énoncé exact : [EcallLink] (fin du fichier), utilisé par [ecall_end_to_end_conf].
    2. Départ : [producer_run_loop] part de [T8Prod.s0] (état réduit initial, pile et [sp] choisis) ; [ecall_contract_img]
       part d'un bon état [Good2L] (registres, [pc], mémoire de l'image) : il faut une relation [Rm DomU s0 m0] (non établie ;
       [reduce_Rm] la donne si [DomU] est en mémoire dans [m0], ce que [UEnv] établit) et [Rz s0] (à vérifier sur [s0]).
    3. [Hread] : les octets lus par CompCert sont dans [OwnSt (h_pmpcfg0 h0)] ou dans [CodeReg] ; il faut le vérifier pour
       [T8Prod.mD] avec [laddr] : pile de [main] dans 0x4000–0x6000 (producteur) ou 0x6000–0x8000 (consommateur), [msg] à
       0x20a0–0x20b4 ; non fait.  [Hread] ne peut pas être déchargée telle quelle (elle quantifie sur toute mémoire liée à l état réduit, dont une qui a un bloc sur la mémoire du noyau) : [ecall_contract_conf_img] la remplace par [Confined] (restriction du contrat aux mémoires confinées à la pile de [p] et au code), qui reste à vérifier pour [T8Prod.mD] et la mémoire du consommateur ; le contrat de [T8Ext] devrait être restreint de même.
    4. [Hdiff] : snippets PMP des deux contextes distincts, état de départ de l'image (vrai, non énoncé par le noyau).
    5. Consommateur, « chemin sans message » : le résultat de [sys_recv] est [Int.mone] ; avec [Wspec] cela exige que la file
       de l'endpoint soit vide à cette réception, ce qui dépend de l'ordonnancement (le producteur envoie avant) : propriété
       de l'exécution du système entier, non déductible des seuls énoncés du noyau par processus ; sinon le consommateur prend
       le chemin avec message, qui écrit au port de sortie (hors périmètre, L5).  Énoncé exact : [wspec_recv_empty] ([Wspec] = [a1] si la file est vide), [wspec_recv_head] (tête de file sinon) ; reste le fait d ordonnancement « file vide ».
    6. Les [w] de [runx_ok] : pour [XOV] (envoi, cession) [w] est libre (fonction [wf]) ; le noyau donne [w = a1] (appel autre
       que réception), compatible.  Pour [XOR], [w = ZToReg (Int.unsigned nn)] : voir [ecall_contract_img_event].
    7. Plusieurs ecall d'une exécution : [ecall_contract_img] part d'un bon état à chaque fois ; l'enchaînement de rondes
       (retour d'un bon état à la reprise, [Good2L] de [phaseS]) donne l'état de départ de la suivante, mais [Hdiff] et les
       files [qs] doivent être suivis ; non fait.
    8. [npn = 2] : plus de deux processus non traité.

    NON ÉTABLI, explicitement : (a) [Dyn] (le bon état de départ : mémoire de l'image, contextes, CSR) et [Hdiff] sont
    déchargées pour le premier état utilisateur de l'image après [boot.s] ([ecall_exec_boot]) et conservées d'un tour à
    l'autre ([NextRound]) ; elles ne sont pas reliées à l'état de départ des exécutions concrètes de [T8Prod] et [T8Cons]
    (rien n'établit que les binaires de l'image sont ceux que CompCert a compilés) ; (b) [Hread] n'est pas déchargée
    ([ecall_contract_conf_img] la remplace par la confinement de la mémoire CompCert, non vérifiée), et [Rz] n'est démontrée
    que pour les états de départ ([T8Rz.v]), pas le long des exécutions ;
    (c) la composition L1 ∘ L2 ∘ L3 (exécution concrète de CompCert, contrat du noyau, restriction à riscv-coq) n'est pas
    énoncée : ce fichier n'énonce que deux briques de l'interface.  [ecall_contract_img] est conditionnel à ces hypothèses. *)
Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Require Import compiler.ExprImp compiler.NameGen compiler.Pipeline.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import compiler.util.Common.
Require Import riscv.Platform.MinimalLogging bedrock2.MetricLogging riscv.Platform.MetricMinimal.
Require Import riscv.Utility.Utility riscv.Utility.Encode coqutil.Map.SortedList coqutil.Tactics.fwd.
Require Import compiler.MemoryLayout compiler.StringNameGen riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.MetricRiscvMachine riscv.Spec.LeakageOfInstr.
Require Import compiler.MMIO bedrock2.FE310CSemantics coqutil.Map.SortedListZ.
Require Import KSend KRecv KArr Kernel KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7.
Require Import processor.KernelBoot.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelExit processor.KernelRoundtrip processor.KernelForget processor.KernelTramp
  processor.KernelUser processor.KernelConf processor.KernelConf2 processor.KernelPhase processor.Transfer processor.KernelProt.
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import KChain8 KLayout KExist KImageMem.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import processor.KernelUSysR.

Open Scope Z_scope.

Require Import KChain9 KChain10 KIsoMem KHwInv KImageHex2.
Require Import t8.T8Kernel t8.T8KernelSp t8.T8ExtConf.
Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
From Coq Require Import ZArith List Lia.
From Stdlib Require Import Zmod.
Require Import riscv.Utility.Utility riscv.Spec.Decode riscv.Utility.Words32Naive.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Ext t8.T8Real.
Require Import compcert.lib.Integers.

(** Le contrat de l'[ecall] est consommé par [stepsE] comme une quantification universelle sur l'état d'arrivée : instancié
    avec l'état réduit [s'] en relation avec la machine de reprise, il fait avancer la suite d'instructions. *)
Lemma stepsE_ecall_plug addr w r s s' P :
  ecall_contract addr s w s' ->
  stepsE addr w (CSRInstruction Ecall :: r) s P -> stepsE addr w r s' P.
Proof. cbn [stepsE]. intros H K. exact (K s' H). Qed.

(** La valeur déposée dans [a1] est celle d'un résultat entier de CompCert : [w = ZToReg (Int.unsigned n)] pour
    [n = Int.repr (unsigned w)] ; c'est l'hypothèse [Hw] de [sim_ext_recv] quand l'événement [sys_recv] rend [n]. *)
Lemma w_of_event (w : W) : w = ZToReg (Int.unsigned (Int.repr (Zmod.unsigned w))).
Proof.
  rewrite Int.unsigned_repr_eq. apply Zmod.unsigned_inj. rewrite unsigned_zreg.
  pose proof (urange w) as R.
  change Int.modulus with 4294967296. rewrite Z.mod_mod by lia. rewrite (Z.mod_small _ 4294967296) by lia. reflexivity.
Qed.

Local Open Scope Z_scope.
(** * Branchement sur [ecall_contract_img] (T8KernelSp.v) *)

(** À la reprise d'un appel de réception, le résultat entier que CompCert doit rendre (événement [sys_recv], [T8Sem.recv_call])
    est [Int.repr (Wspec …)] : avec lui, [Hw] de [sim_ext_recv] tient. *)
Theorem ecall_contract_img_event {mmio_spec : MMIOSpec} cs curp ctxs qs R m0 mc0 h0
  (HD : Dyn imgP curp ctxs qs R m0 mc0 h0) (Hpmp : PmpAny h0) (Hhi : UHi (RiscvMachine.getMem m0))
  (Hnpc : RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4))
  (Hu : USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8))
  (Hctx : CtxAll (pr_npn imgP) ctxs) (Hpcc : PmpPc (RiscvMachine.getPc m0) h0) (Habs : AbsRun imgP cs (cs_of curp ctxs qs))
  (Hdiff : cfg_of_snip (Zmod.unsigned (nth (36 * W2N curp) ctxs (bits.of_Z 32 0))) <>
           cfg_of_snip (Zmod.unsigned (nth (36 * ((W2N curp + 1) mod pr_npn imgP)) ctxs (bits.of_Z 32 0)))) :
  runsToNonDet.runsTo XS (G0 m0 mc0 h0)
    (fun s2 => exists m2 mc2 h22 m,
       s2 = mkMPrivMachine (mkMetricRiscvMachine m2 mc2) (of_hw h22) User /\
       exists n : int, getReg (RiscvMachine.getRegs m2) 11 = ZToReg (Int.unsigned n) /\
         n = Int.repr (Zmod.unsigned (Wspec imgP (W2N curp) qs (getReg (RiscvMachine.getRegs m) 11)
                                         (getReg (RiscvMachine.getRegs m) 17) (getReg (RiscvMachine.getRegs m) 10)))).
Proof.
  eapply runsToNonDet.runsTo_weaken; [exact (ecall_contract_img cs curp ctxs qs R m0 mc0 h0 HD Hpmp Hhi Hnpc Hu Hctx Hpcc Habs Hdiff)|].
  intros s2 (m2 & mc2 & h22 & m & Hs2 & _ & Hw & _).
  exists m2, mc2, h22, m. refine (conj Hs2 _).
  exists (Int.repr (Zmod.unsigned (getReg (RiscvMachine.getRegs m2) 11))). split.
  - exact (w_of_event _).
  - rewrite Hw. reflexivity.
Qed.


(** * Les deux points qui manquent, énoncés exactement *)

(** Point 5 (consommateur sans message).  Pour une réception sur l'endpoint [e] d'un processus [p] destinataire, [Wspec] vaut
    [a1] exactement quand la file de [e] est vide, et la tête de la file sinon.  Ce qui manque est donc le fait d'ordonnancement
    « la file de [e] est vide à cette réception », non déductible des énoncés par processus du noyau. *)
Lemma wspec_recv_empty (P : Params) p qs a1 e :
  (W2N e < pr_nen P)%nat ->
  W2N (nth (W2N e) (pr_dsts P) (bits.of_Z 32 0)) = W2N (nth p (pr_doms P) (bits.of_Z 32 0)) ->
  fst (nth (W2N e) qs ([], [])) = [] ->
  Wspec P p qs a1 (bits.of_Z 32 2) e = a1.
Proof.
  intros Hn Hd Hq. unfold Wspec.
  rewrite (proj2 (Nat.ltb_lt _ _) Hn), (proj2 (Nat.eqb_eq _ _) Hd), Hq.
  change (Zmod.unsigned (bits.of_Z 32 2)) with 2%Z. reflexivity.
Qed.

Lemma wspec_recv_head (P : Params) p qs a1 e m rest :
  (W2N e < pr_nen P)%nat ->
  W2N (nth (W2N e) (pr_dsts P) (bits.of_Z 32 0)) = W2N (nth p (pr_doms P) (bits.of_Z 32 0)) ->
  fst (nth (W2N e) qs ([], [])) = m :: rest ->
  Wspec P p qs a1 (bits.of_Z 32 2) e = m.
Proof.
  intros Hn Hd Hq. unfold Wspec.
  rewrite (proj2 (Nat.ltb_lt _ _) Hn), (proj2 (Nat.eqb_eq _ _) Hd), Hq.
  change (Zmod.unsigned (bits.of_Z 32 2)) with 2%Z. reflexivity.
Qed.

(** Point 1 (lien état réduit ↔ machine de la trappe).  L'énoncé qui manque : pour l'état réduit [s] atteint par la simulation
    CompCert au point d'un [ecall] et pour toute machine [m] de la trappe donnée par [ecall_exec_img] au départ [(m0,mc0,h0)],
    [s] est en relation avec [m] et ses emplacements non registres sont nuls.  Il se démontre par [run1_restriction] le long
    du segment utilisateur puis le déterminisme de la machine réelle (pas de MMIO dans le segment) ; ce n'est pas fait.
    Ce qui manque, précisément :
    (a) la relation de départ [Rm DomU s0 m0] entre l'état réduit initial de [T8Prod] / [T8Cons] (registres de CompCert,
        [sp = 0x6000], octets de [Genv.init_mem] au plan plat) et le premier état utilisateur [m0] de l'image (registres,
        octets du code et de la pile de [p] dans la RAM réelle) : il faut relire les octets de l'image du noyau contre
        [T8Producer.img] / [T8Consumer.img] ;
    (b) pour chaque instruction du segment, l'application de [run1_restriction] (un pas réduit se relève en un pas de la
        machine réelle, sous [PmpAny] et [OwnSt]) en gardant [Rm DomU] ; l'instruction lue par la machine est celle de
        [expand], par [CodeReg] ;
    (c) le déterminisme de la machine réelle sur ce segment (pas de MMIO), pour identifier la machine ainsi atteinte avec
        la machine [m] de la trappe quantifiée par [ecall_exec_img] ;
    (d) [Dyn] relié à l'état de départ concret (aujourd'hui seulement pour le premier état utilisateur de l'image). *)
(** Le réduit [s] d'un point d'[ecall] sort d'un pas ([fin] : [npc = pc]) alors que la machine réelle est en début de
    cycle ([getNextPc = getPc + 4]) : la relation porte donc sur [start s] ([npc = pc + 4], mêmes registres et mémoire),
    comme [T8Real.Rc]. *)
Definition EcallLink {mmio_spec : MMIOSpec} (s : st) (m : RiscvMachine.RiscvMachine) : Prop :=
  (exists n, Rm (Mem := KCompile.mem32) (Regs := KCompile.localsL32) DomU (mkst (regs s) (pc s) n) m) /\ Rz s.

Lemma Rz_nxt s n : Rz s -> Rz (mkst (regs s) (pc s) n).
Proof. intros H x Hx. exact (H x Hx). Qed.

(** Le contrat ne lit que les registres, le [pc] et la mémoire réduite (qui ne dépend que des registres) : il passe d'un
    état [mkst (regs s) (pc s) n] à [s], quel que soit [n]. *)
Lemma ecall_contract_conf_nxt Conf addr s n w s' n' :
  ecall_contract_conf Conf addr (mkst (regs s) (pc s) n) w (mkst (regs s') (pc s') n') -> ecall_contract_conf Conf addr s w s'.
Proof. intros (A & B & C & D). exact (conj A (conj B (conj C D))). Qed.

Lemma Rz_start s : Rz s -> Rz (start s).
Proof. intros H x Hx. exact (H x Hx). Qed.

(** Le contrat ne lit que les registres, le [pc] et la mémoire réduite : il passe de [start s] à [s]. *)
Lemma ecall_contract_conf_start Conf addr s w s' :
  ecall_contract_conf Conf addr (start s) w (start s') -> ecall_contract_conf Conf addr s w s'.
Proof. intros (A & B & C & D). exact (conj A (conj B (conj C D))). Qed.

(** Établi : avec [EcallLink] pour l'état avant ([s]) et pour l'état après ([s']) de l'[ecall], la reprise du noyau vérifie
    [ecall_contract_conf] (T8Kernel.v) : le contrat dont la dernière composante ne porte que sur les mémoires CompCert
    confinées à la pile de [p] et au code.  Ce n'est PAS le contrat [T8Ext.ecall_contract] de [stepsE], qui quantifie sur
    toute mémoire liée : le contrat par mémoire [T8ExtConf.ecall_contract_at], utilisé par [stepsEc], se déduit de
    [ecall_contract_conf] pour une mémoire confinée ([ecall_contract_at_of_conf], ci-dessous). *)
Theorem ecall_end_to_end_conf {mmio_spec : MMIOSpec} cs curp ctxs qs R m0 mc0 h0
  (HD : Dyn imgP curp ctxs qs R m0 mc0 h0) (Hpmp : PmpAny h0) (Hhi : UHi (RiscvMachine.getMem m0))
  (Hnpc : RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4))
  (Hu : USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8))
  (Hctx : CtxAll (pr_npn imgP) ctxs) (Hpcc : PmpPc (RiscvMachine.getPc m0) h0) (Habs : AbsRun imgP cs (cs_of curp ctxs qs))
  (Hdiff : cfg_of_snip (Zmod.unsigned (nth (36 * W2N curp) ctxs (bits.of_Z 32 0))) <>
           cfg_of_snip (Zmod.unsigned (nth (36 * ((W2N curp + 1) mod pr_npn imgP)) ctxs (bits.of_Z 32 0)))) :
  runsToNonDet.runsTo XS (G0 m0 mc0 h0)
    (fun s2 => exists m2 mc2 h22 m,
       s2 = mkMPrivMachine (mkMetricRiscvMachine m2 mc2) (of_hw h22) User /\
       forall (addr : compcert.common.Values.block -> Z -> Z) (s s' : st),
         EcallLink s m -> EcallLink s' m2 ->
         ecall_contract_conf (Confined (fun a => OwnSt (h_pmpcfg0 h0) a \/ CodeReg a) addr) addr s (getReg (RiscvMachine.getRegs m2) 11) s').
Proof.
  eapply runsToNonDet.runsTo_weaken; [exact (ecall_contract_conf_img cs curp ctxs qs R m0 mc0 h0 HD Hpmp Hhi Hnpc Hu Hctx Hpcc Habs Hdiff)|].
  intros s2 (m2 & mc2 & h22 & m & Hs2 & _ & _ & H).
  exists m2, mc2, h22, m. refine (conj Hs2 _).
  intros addr s s' ((n & L1) & L2) ((n' & L3) & L4). apply (ecall_contract_conf_nxt _ _ s n _ s' n').
  exact (H addr _ _ L1 L3 (Rz_nxt _ n L2) (Rz_nxt _ n' L4)).
Qed.

Print Assumptions wspec_recv_empty.
Print Assumptions ecall_end_to_end_conf.

(** Du contrat confiné du noyau au contrat par mémoire de [stepsEc] : il suffit que la mémoire CompCert [m] du point d'appel
    vérifie [Conf] (pour [Conf := Confined …] : [T8Conf.confined_prod] / [confined_cons]). *)
Lemma ecall_contract_at_of_conf Conf addr m s w s' :
  Conf m -> ecall_contract_conf Conf addr s w s' -> ecall_contract_at addr m s w s'.
Proof. intros C (A & B & D & E). exact (conj A (conj B (conj D (E m C)))). Qed.

Print Assumptions ecall_contract_at_of_conf.

(** * Contrat de [stepsEc] pour la reprise réelle du noyau, hypothèses explicites

    À un [ecall] : si l'état réduit [s] avant l'appel et l'état réduit [s'] après la reprise sont reliés aux machines
    [m] (trappe) et [m2] (reprise) de [ecall_exec_img] ([EcallLink]), et si la mémoire CompCert [mm] du point d'appel est
    confinée à la pile de [p] et au code, alors [s'] vérifie [ecall_contract_at addr mm s w s'] : c'est la prémisse que
    [stepsEc] (donc [sim_runx_c]) demande à l'[ecall].  Hypothèses : celles d'[ecall_contract_conf_img] ([Dyn], [Hdiff], ...),
    [EcallLink] avant et après, [Confined] de [mm].
    NON ÉTABLI pour les deux programmes : [Dyn] relié à leur état de départ, [EcallLink] (voir plus haut), [Confined] de la
    mémoire de chaque segment (il suit de [confined_prod] / [confined_cons] et de l'invariant [Inv] de [sim_runx_c]), et
    l'enchaînement des rondes (chaque [ecall] repart de [NextRound]). *)
Theorem ecall_end_to_end_at {mmio_spec : MMIOSpec} cs curp ctxs qs R m0 mc0 h0
  (HD : Dyn imgP curp ctxs qs R m0 mc0 h0) (Hpmp : PmpAny h0) (Hhi : UHi (RiscvMachine.getMem m0))
  (Hnpc : RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4))
  (Hu : USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8))
  (Hctx : CtxAll (pr_npn imgP) ctxs) (Hpcc : PmpPc (RiscvMachine.getPc m0) h0) (Habs : AbsRun imgP cs (cs_of curp ctxs qs))
  (Hdiff : cfg_of_snip (Zmod.unsigned (nth (36 * W2N curp) ctxs (bits.of_Z 32 0))) <>
           cfg_of_snip (Zmod.unsigned (nth (36 * ((W2N curp + 1) mod pr_npn imgP)) ctxs (bits.of_Z 32 0)))) :
  runsToNonDet.runsTo XS (G0 m0 mc0 h0)
    (fun s2 => exists m2 mc2 h22 m,
       s2 = mkMPrivMachine (mkMetricRiscvMachine m2 mc2) (of_hw h22) User /\
       forall (addr : compcert.common.Values.block -> Z -> Z) (mm : compcert.common.Memory.Mem.mem) (s s' : st),
         EcallLink s m -> EcallLink s' m2 ->
         Confined (fun a => OwnSt (h_pmpcfg0 h0) a \/ CodeReg a) addr mm ->
         ecall_contract_at addr mm s (getReg (RiscvMachine.getRegs m2) 11) s').
Proof.
  eapply runsToNonDet.runsTo_weaken; [exact (ecall_end_to_end_conf cs curp ctxs qs R m0 mc0 h0 HD Hpmp Hhi Hnpc Hu Hctx Hpcc Habs Hdiff)|].
  intros s2 (m2 & mc2 & h22 & m & Hs2 & H).
  exists m2, mc2, h22, m. refine (conj Hs2 _).
  intros addr mm s s' L1 L2 C. exact (ecall_contract_at_of_conf _ addr mm s _ s' C (H addr s s' L1 L2)).
Qed.

Print Assumptions ecall_end_to_end_at.
