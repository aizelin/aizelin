(** * T8 : boucles du producteur et du consommateur avec les mémoires confinées (lot L1)

    Les théorèmes [producer_run_loop_sys_c] et [consumer_run_loop_sys_c] reprennent [T8Sem.producer_run_loop_sys] et
    [T8Sem.consumer_run_loop_sys] (les exécutions concrètes de [code_main], relativement à [sys_sem]) et en tirent, par
    [T8ExtConf.sim_runx_c], la relation avec riscv-coq sous la forme de segments qui portent la mémoire de CompCert à leur
    point ([stepsSegsC]), avec cette mémoire [Confined] pour la région du processus : c'est la forme qu'attend le contrat confiné
    [ecall_contract_conf] / [ecall_contract_at_of_conf].

    DÉMONTRÉ : pour le producteur (tous les tours) et pour le consommateur (chemin sans message, tous les tours), la liste
    de segments [Ls] vérifie [Forall (Confined ...)] et [stepsSegsC] ; la preuve passe par les invariants [T8ProdInv.InvP]
    et [T8ConsInv.InvC], établis à l'état initial ([rs0], [m0]) et conservés par chaque instruction ([Hinv_prod], [Hinv_cons])
    et chaque étape externe ([inv_ret]).

    HORS PÉRIMÈTRE : le chemin avec message du consommateur ([consumer_msg_prefix] : le [sw] vers le port 0x1001200c se bloque
    dans [exec_instr], voir T8Cons.v) ; ce n'est pas une exécution de [runx_ok] jusqu'au bout. *)
From Coq Require Import ZArith List Lia.
Require Import t8.T8Sim t8.T8Link t8.T8Mem t8.T8Run2 t8.T8Kernel t8.T8KernelSp t8.T8Conf t8.T8ExtConf.
Require Import processor.KernelPmpProc processor.KernelPmpSnip processor.KernelUProd processor.KernelUSysR.
Require Import compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Memory compcert.common.Globalenvs compcert.common.Events
  compcert.riscV.Asm.
Require t8.T8Producer t8.T8Consumer t8.T8Prod t8.T8Cons t8.T8Sem t8.T8ProdInv t8.T8ConsInv.
Local Open Scope Z_scope.

Section Prod.
Variable Hp : Archi.ptr64 = false.
Variable m0 : Memory.Mem.mem.
Variable Hm0 : Genv.init_mem (T8Prod.prog Hp) = Some m0.

Lemma InvP0 : T8ProdInv.InvP T8Prod.rs0 m0.
Proof.
  split; [exact (T8Prod.Vinv0 Hp m0 Hm0)|]. left. exists Ptrofs.zero. split; [exact T8Prod.rs0_pc|].
  split; [intros _; exact (T8Prod.nb0 Hp m0 Hm0) | intros H; exfalso; apply H; reflexivity].
Qed.

Theorem producer_run_loop_sys_c (Hinst : external_functions_sem = T8Sem.sys_sem)
  (wf: nat -> T8Sim.W) (k: nat) :
  exists (S': regset) (Ls: list segc), T8Prod.Inv (Z.of_nat k mod 20) S' /\
    T8Run2.runx_ok (T8Prod.ge Hp) (T8Prod.fmain Hp) T8Prod.bmain 8216 T8Producer.symtab T8Prod.symaddr T8Prod.stubv T8Prod.stubr
      T8Prod.rs0 m0 (6 + (k * 15 + 0)) S' (T8Prod.mD m0) /\
    Forall (fun sg => Confined (fun a => OwnSt cfgP0 a \/ CodeReg a)
              (laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr) (fst (fst sg))) Ls /\
    stepsSegsC (laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr) Ls T8Prod.s0
      (fun s2 => srel (laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr) S' s2 /\
                 mrel (laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr) (T8Prod.mD m0) s2).
Proof.
  destruct (T8Sem.producer_run_loop_sys Hinst Hp m0 Hm0 wf k) as (S' & Ls0 & HI & R & _).
  destruct (T8Producer.Producer_main_link_hyps Hp) as (ls & L & Hlay & Hexp & Ha0 & Hlen & Hrange).
  destruct (sim_runx_c (T8Prod.ge Hp) (T8Prod.fmain Hp) T8Prod.bmain T8Producer.addr_main T8Producer.symtab ls L T8Prod.symaddr Hp
              T8Prod.big_endian_false Hlay Hexp Ha0 Hrange Hlen T8Prod.stubv T8Prod.stubr
              (T8ProdInv.InvP) (Confined (fun a => OwnSt cfgP0 a \/ CodeReg a)
                 (laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr))
              (fun rs m H => confined_prod Hp m (proj1 H))
              (T8ProdInv.Hinv_prod Hp)
              (fun rs m ef bs o1 HPC Hf HX HI0 => T8ProdInv.inv_ret Hp rs _ m bs ef o1 HPC Hf HX HI0
                 (eq_trans (Pregmap.gss PC (rs (IR X1)) _) HX))
              (fun rs m ef bs o1 nn HPC Hf HX HI0 => T8ProdInv.inv_ret Hp rs _ m bs ef o1 HPC Hf HX HI0
                 (eq_trans (Pregmap.gss PC (rs (IR X1)) _) HX))
              (6 + (k * 15 + 0)) T8Prod.rs0 m0 S' (T8Prod.mD m0) R InvP0) as [Ls [HF HLs]].
  exists S', Ls. split; [exact HI | split; [exact R | split; [exact HF | exact (HLs T8Prod.s0 (T8Prod.srel0 Hp) (T8Prod.mrel0 Hp m0 Hm0))]]].
Qed.

End Prod.

Section Cons.
Variable Hp : Archi.ptr64 = false.
Variable m0 : Memory.Mem.mem.
Variable Hm0 : Genv.init_mem (T8Cons.prog Hp) = Some m0.

Lemma InvC0 : T8ConsInv.InvC T8Cons.rs0 m0.
Proof.
  split; [exact (T8Cons.Vinv0 Hp m0 Hm0)|]. left. exists Ptrofs.zero. split; [exact T8Cons.rs0_pc|].
  split; [intros _; exact (T8Cons.nb0 Hp m0 Hm0) | split; [intros H; exfalso; apply H; reflexivity | intros H; exfalso; rewrite Ptrofs.unsigned_zero in H; lia]].
Qed.

Theorem consumer_run_loop_sys_c (Hinst : external_functions_sem = T8Sem.sys_sem)
  (wf: nat -> T8Sim.W) (k: nat) :
  exists (R': regset) (Ls: list segc), R' PC = Vptr T8Cons.bmain (Ptrofs.repr 4) /\
    T8Run2.runx_ok (T8Cons.ge Hp) (T8Cons.fmain Hp) T8Cons.bmain 12312 T8Consumer.symtab T8Cons.symaddr T8Cons.stubv T8Cons.stubr
      T8Cons.rs0 m0 (4 + (k * 8 + 0)) R' (T8Cons.mC m0) /\
    Forall (fun sg => Confined (fun a => OwnSt cfgP1 a \/ CodeReg a)
              (laddr T8Cons.bmain 12312 (T8Consumer.code_main Hp) T8Cons.symaddr) (fst (fst sg))) Ls /\
    stepsSegsC (laddr T8Cons.bmain 12312 (T8Consumer.code_main Hp) T8Cons.symaddr) Ls T8Cons.s0
      (fun s2 => srel (laddr T8Cons.bmain 12312 (T8Consumer.code_main Hp) T8Cons.symaddr) R' s2 /\
                 mrel (laddr T8Cons.bmain 12312 (T8Consumer.code_main Hp) T8Cons.symaddr) (T8Cons.mC m0) s2).
Proof.
  destruct (T8Sem.consumer_run_loop_sys Hinst Hp m0 Hm0 wf k) as (R' & Ls0 & HPC & R & _).
  destruct (T8Consumer.Consumer_main_link_hyps Hp) as (ls & L & Hlay & Hexp & Ha0 & Hlen & Hrange).
  destruct (sim_runx_c (T8Cons.ge Hp) (T8Cons.fmain Hp) T8Cons.bmain T8Consumer.addr_main T8Consumer.symtab ls L T8Cons.symaddr Hp
              T8Cons.big_endian_false Hlay Hexp Ha0 Hrange Hlen T8Cons.stubv T8Cons.stubr
              (T8ConsInv.InvC) (Confined (fun a => OwnSt cfgP1 a \/ CodeReg a)
                 (laddr T8Cons.bmain 12312 (T8Consumer.code_main Hp) T8Cons.symaddr))
              (fun rs m H => confined_cons Hp m (proj1 H))
              (T8ConsInv.Hinv_cons Hp)
              (fun rs m ef bs o1 HPC Hf HX HI0 => T8ConsInv.inv_ret Hp rs _ m bs ef o1 HPC Hf HX HI0
                 (eq_trans (Pregmap.gss PC (rs (IR X1)) _) HX))
              (fun rs m ef bs o1 nn HPC Hf HX HI0 => T8ConsInv.inv_ret Hp rs _ m bs ef o1 HPC Hf HX HI0
                 (eq_trans (Pregmap.gss PC (rs (IR X1)) _) HX))
              (4 + (k * 8 + 0)) T8Cons.rs0 m0 R' (T8Cons.mC m0) R InvC0) as [Ls [HF HLs]].
  exists R', Ls. split; [exact HPC | split; [exact R | split; [exact HF | exact (HLs T8Cons.s0 (T8Cons.srel0 Hp) (T8Cons.mrel0 Hp m0 Hm0))]]].
Qed.

End Cons.

Print Assumptions producer_run_loop_sys_c.
Print Assumptions consumer_run_loop_sys_c.
