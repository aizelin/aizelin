#!/usr/bin/env python3
"""Engendre proofs/sail/SailStepSret.v : pas complet de SRET (décodé, puis refusé à l'exécution : trap illégal, mcause = 2)
en modes Machine et Utilisateur.  Même squelette que SailStepEcall.sail_step_ecall_M_cond / SailStepUEcall.sail_step_ecall_U_cond
(proofs/sail/), avec la branche Illegal_Instruction de SailStepA.sail_tail_core à la place de la branche Trap.
Usage : scripts/sail-gen-step-sret.py > proofs/sail/SailStepSret.v"""
import re, sys, os
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def thm(path, name):
    t = open(os.path.join(root, 'proofs/sail', path), encoding='utf-8').read()
    i = t.index('  Theorem ' + name)
    j = t.index('  Qed.', i) + len('  Qed.')
    return t[i:j]


def rep(t, a, b, count=-1):
    assert a in t, 'motif absent : ' + a
    return t.replace(a, b, count)


def conv(t, mode):
    t = rep(t, 'sail_step_ecall_' + mode + '_cond', 'sail_step_sret_' + mode)
    t = rep(t, 'z = 0x73', 'z = 0x10200073')
    t = rep(t, '0x73', '0x10200073')
    t = rep(t, 'decode_ecall', 'decode_sret')
    t = rep(t, 'nwfr_leak_ecall', 'nwfr_leak_sret')
    t = rep(t, 'CSRInstruction Ecall', 'CSRInstruction Sret')
    t = rep(t, '(ECALL tt)', '(SRET tt)')
    t = rep(t, 'execute_ECALL_dispatch', 'execute_SRET_dispatch')
    t = rep(t, 'dec_ECALL_h W st HkW', 'dec_SRET W st HkW')
    if mode == 'M':
        t = rep(t, 'InvM_ecall st2 s3 Machine (HIs3 s3 S3) (Hrel3 s3 S3 G3) (or_introl eq_refl) Hc2 (Hsm3 s3 S3)',
                'InvM_SRET st2 s3 W (HIs3 s3 S3) (Hrel3 s3 S3 G3) Hc2 (Hsm3 s3 S3)')
        t = rep(t, 'exec_Ecall s3 11 (or_introl (conj (Hsm3 s3 S3) eq_refl))', 'exec_Sret s3')
        t = rep(t, 'Trap (Machine, ctx_ecall Machine, st2 PC)', 'Illegal_Instruction tt')
        t = rep(t, '(ctx_ecall Machine) None', '(ctx_illegal W) (Some W)')
        t = rep(t, 'hyps_ecall Machine', 'hyps_illegal W')
        t = rep(t, '(ctx_ecall Machine)', '(ctx_illegal W)')
        t = rep(t, "uint (st'' mcause) = 11", "uint (st'' mcause) = 2")
        t = rep(t, 'run_tail_trap W st1 stH (SRET tt) Machine (ctx_illegal W) eq_refl (fun st => dec_SRET W st HkW) Hlp1 Rfull Hc2 Rh',
                'run_tail_illegal W st1 stH eq_refl (fun st => dec_SRET W st HkW) Hlp1 Rfull Rh')
    else:
        t = rep(t, 'InvM_ecall st2 s3 User (HIs3 s3 S3) (Hrel3 s3 S3 G3) (or_intror eq_refl) Hc2 (Hsm3 s3 S3)',
                'InvM_SRET_U st2 s3 W (HIs3 s3 S3) (Hrel3 s3 S3 G3) Hc2 (Hsm3 s3 S3)')
        t = rep(t, 'exec_Ecall s3 8 (or_intror (conj (Hsm3 s3 S3) eq_refl))', 'exec_Sret s3')
        t = rep(t, 'Trap (User, ctx_ecall User, st2 PC)', 'Illegal_Instruction tt')
        t = rep(t, '(ctx_ecall User) None', '(ctx_illegal W) (Some W)')
        t = rep(t, 'hyps_ecall User', 'hyps_illegal W')
        t = rep(t, '(ctx_ecall User)', '(ctx_illegal W)')
        t = rep(t, "uint (st'' mcause) = 8", "uint (st'' mcause) = 2")
        t = rep(t, 'run_tail_trap W st1 stH (SRET tt) User (ctx_illegal W) eq_refl (fun st => dec_SRET W st HkW) Hlp1 Rfull Hc2 Rh',
                'run_tail_illegal W st1 stH eq_refl (fun st => dec_SRET W st HkW) Hlp1 Rfull Rh')
    # mtval (le mot lu) dans la conclusion et sa preuve
    t = rep(t, "/\\ uint (st'' mcause) = 2 /\\ st'' mepc = st PC\n", "/\\ uint (st'' mcause) = 2 /\\ st'' mepc = st PC /\\ uint (st'' mtval) = z\n")
    t = rep(t, "refine (conj Rel (conj _ (conj HI' (conj Hpv (conj Hmd' (conj _ (conj _ (conj _ _)))))))).",
            "refine (conj Rel (conj _ (conj HI' (conj Hpv (conj Hmd' (conj _ (conj _ (conj _ (conj _ _))))))))).")
    marker = "    - rewrite supd_same. rewrite T1."
    t = rep(t, marker, "    - rewrite supd_other by discriminate. rewrite V1. exact Hz.\n" + marker, 1)
    return t


HEAD = r'''(** * Le pas de SRET (modes Machine et Utilisateur) : décodé, refusé à l'exécution, entrée en trap illégal

    [sail_step_sret_M] et [sail_step_sret_U] : pour le mot 0x10200073 ([sret]) lu par le fetch, [sail_step] (avec la branche [Illegal_Instruction] transcrite de [try_step] :
    [SailStepA.sail_tail_core]) et [exec_free (run1 RV32IM)] (qui rend [OEarly] : la spécification lève l'exception 2 et termine le cycle par [EndCycleEarly]) aboutissent à des états
    en relation qui conservent [InvM], en mode Machine des deux côtés.  Sail n'a pas l'extension S : [execute_SRET] rend [Illegal_Instruction] en mode Machine comme en mode Utilisateur
    ([SailInvIllegal.run_execute_SRET_M], [SailInvSretU.run_execute_SRET_U]) ; la conversion en trap est faite par [handle_exception (make_instr_exception_context (E_Illegal_Instr) mot)]
    puis [tick_pc], sans [minstret] (instruction non retirée).  En clair, depuis l'état de Sail : [mcause] = 2, [mepc] = pc du [sret], [mtval] = le mot (la spécification range 0 : écart
    permis par l'ISA, hors [rel] et [InvM]), pc d'arrivée = base de [mtvec] (mode direct), [mstatus] = [trap_ms].  Côté spécification [snpc s'' = spc s'' + 4].

    Le décodage Sail du mot est le lemme démontré [SailDecSret.dec_SRET] (aucune hypothèse de section).  Hypothèses : celles de [SailStepEcall.sail_step_ecall_M_cond] et
    [SailStepUEcall.sail_step_ecall_U_cond] (privilège, [InvM], [rel], fetch, PMA, PMP, hypothèse Zicfilp [elp]).

    Fichier engendré par scripts/sail-gen-step-sret.py à partir du texte de SailStepEcall et de SailStepUEcall.

    Axiomes : ceux de [SailStepEcall], [SailStepUEcall], [SailInvIllegal] et [SailInvSretU]. *)

Set Default Timeout 600.
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Memory coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.FreeMonad riscv.Utility.Monads riscv.Spec.Decode riscv.Spec.Execute riscv.Spec.Machine riscv.Spec.Primitives.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.Run.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailDecode Aizelin.Sail.SailDecodeZLemmas
  Aizelin.Sail.SailExec Aizelin.Sail.SailEquivJump
  Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailPmpDeny Aizelin.Sail.SailHiOff
  Aizelin.Sail.SailTrap Aizelin.Sail.SailTrapSpec Aizelin.Sail.SailTrapEq Aizelin.Sail.SailIllegalEq Aizelin.Sail.SailInvIllegal Aizelin.Sail.SailInvSretU Aizelin.Sail.SailDecSret
  Aizelin.Sail.SailDecExecA Aizelin.Sail.SailStepSpec Aizelin.Sail.SailStepSpecRun Aizelin.Sail.SailFetchLinkM Aizelin.Sail.SailStepA Aizelin.Sail.SailStepMret
  Aizelin.Sail.SailFetchLinkU Aizelin.Sail.SailStepEcall.
Import Defs.
Local Open Scope Z_scope.

Lemma execute_SRET_dispatch (u: unit) : execute (SRET u) = execute_SRET u.
Proof. reflexivity. Qed.

Lemma decode_sret : decode RV32IM 0x10200073 = CSRInstruction Sret.
Proof. vm_compute. reflexivity. Qed.

Lemma nwfr_leak_sret : nwfr (LeakageOfInstr.leakage_of_instr getRegister (CSRInstruction Sret)).
Proof. cbn; nwfi. Qed.

(** Le contexte d'exception de la branche [Illegal_Instruction] de [sail_tail_core] est [SailIllegalEq.ctx_illegal] (le mot, [zero_extend] de 32 à 32 bits). *)
Lemma ctx_illegal_of_make (w: mword 32) : make_instr_exception_context (E_Illegal_Instr tt) (zero_extend w 32) = ctx_illegal w.
Proof. unfold make_instr_exception_context, ctx_illegal. rewrite zext32. reflexivity. Qed.

(** La branche [Illegal_Instruction] de [sail_tail] : [handle_exception] du contexte illégal, puis [tick_pc]. *)
Lemma run_tail_illegal (w: mword 32) (st1 stH: sstate) :
  is_lpad_instruction (SRET tt) = false ->
  (forall st: sstate, run (encdec_backwards w) st = Some (SRET tt, st)) ->
  eq_vec (st1 elp) (landing_pad_bits_backwards LP_EXPECTED) = false ->
  let st2 := supd st1 nextPC (add_vec_int (st1 PC) 4) in
  run (execute (SRET tt)) st2 = Some (Illegal_Instruction tt, st2) ->
  run (handle_exception (ctx_illegal w)) st2 = Some (tt, stH) ->
  run (sail_tail w) st1 = Some (tt, supd stH PC (stH nextPC)).
Proof.
  intros Hl Hd Hlp st2 Rex Rh. unfold st2 in Rex, Rh.
  rewrite run_sail_tail. unfold sail_tail_core, ext_decode. rewrite run_bind, (Hd st1). cbv iota beta.
  assert (Eand: run (and_boolM (is_landing_pad_expected tt) (returnM (negb (is_lpad_instruction (SRET tt))))) st1 = Some (false, st1)).
  { unfold and_boolM. rewrite run_bind, (run_elp _ Hlp). cbv iota beta. reflexivity. }
  rewrite run_bind, Eand. cbv iota beta.
  rewrite run_bind0, run_setnext. cbv iota beta.
  rewrite run_bind, Rex. cbv iota beta.
  rewrite run_bind, run_ret. cbv iota beta.
  rewrite ctx_illegal_of_make. rewrite run_bind0, Rh. cbv iota beta. rewrite run_tick. reflexivity.
Qed.

Section S.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

'''

if __name__ == '__main__':
    m = conv(thm('SailStepEcall.v', 'sail_step_ecall_M_cond'), 'M')
    u = conv(thm('SailStepUEcall.v', 'sail_step_ecall_U_cond'), 'U')
    sys.stdout.buffer.write((HEAD + m + '\n\n' + u + '\nEnd S.\n').encode('utf-8'))
