#!/usr/bin/env python3
"""T14 lot 3c bis : engendre proofs/kernel/KCycleN.v, les jumeaux comptés de exit_cont_Q, tramp_kernel_exit_RT_Q et
trap_cycle_RT_Q de proofs/kernel/KRTEmbedQ.v (conclusion runsToN RTstep n ... au lieu de RT ...), avec les comptes de
KernelMT2N (entrée 42, tremplin 9, sortie 54).  Le noyau compilé est une hypothèse : [KernelExitQN_spec KB].
Aucun fichier existant n'est modifié.  Usage : python3 scripts/mk-cyclen.py   (depuis la racine du dépôt)"""
import re

s = open('proofs/kernel/KRTEmbedQ.v', encoding='utf8').read()
head = s[s.index('Require Import Coq.Lists.List.'):s.index('Section RTEmbedQ.')]
head = head.replace('Require Import KRTEmbed.', 'Require Import KRTEmbed KRTEmbedQ.\nRequire Import processor.KernelMTN processor.KernelMT2N processor.KernelCount.')


def lemma(name, kw='Lemma'):
    i = s.index('  %s %s ' % (kw, name))
    j = s.index('\n  Qed.\n', i) + len('\n  Qed.\n')
    return s[i:j]


def once(t, old, new):
    assert t.count(old) == 1, (old, t.count(old))
    return t.replace(old, new)


# ---- exit_cont_QN
e = lemma('exit_cont_Q')
e = e.replace('exit_cont_Q', 'exit_cont_QN', 1)
e = once(e, '    RT (extMP mR (mkMPrivMachine b\' (of_hw h1) Machine)) Q.\n  Proof.',
         '    runsToN RTstep 54%nat (extMP mR (mkMPrivMachine b\' (of_hw h1) Machine)) Q.\n  Proof.')
e = once(e, 'trap_exit_a0_RT (Hw', 'trap_exit_a0_RTN (Hw')
e = once(e, 'assert (Hnext : RTs (StRet', 'assert (Hnext : RTsN 0%nat (StRet')
e = once(e, 'intros s\' Hs\'. apply RT_done. apply HQ.', 'intros s\' Hs\'. apply rtnDone. apply HQ.')
e = once(e, 'refine (HRT Q Hnext _ _).', 'refine (HRT Q 0%nat Hnext _ _).')

# ---- spec du noyau compilé : énoncé de kernel_exit_RT_Q
k = lemma('kernel_exit_RT_Q')
stmt = k[k.index('p_funcs stack_hi ret_addr'):k.index('  Proof.')]
# binders avant le ':' final de l'énoncé : on les passe en forall
bind_end = stmt.index('(tramp_pc : word) (jal_imm : Z) (Q : MPrivMachine -> Prop) :') + len('(tramp_pc : word) (jal_imm : Z) (Q : MPrivMachine -> Prop)')
binders = stmt[:bind_end]
rest = stmt[bind_end + 2:]
rest = once(rest, 'RT (mkMPrivMachine b (of_hw h1) Machine) Q.', 'runsToN RTstep (KB capn) (mkMPrivMachine b (of_hw h1) Machine) Q.')
spec = ('  Definition KernelExitQN_spec (KB : nat -> nat) : Prop :=\n    forall ' + binders + ',\n' + rest.rstrip() + '\n')
spec = spec.replace('p_funcs stack_hi ret_addr\n', 'p_funcs stack_hi ret_addr\n', 1)

# ---- tramp_kernel_exit_RT_QN
t = lemma('tramp_kernel_exit_RT_Q')
t = once(t, 'Lemma tramp_kernel_exit_RT_Q p_funcs', 'Lemma tramp_kernel_exit_RT_QN (KB : nat -> nat) (KE : KernelExitQN_spec KB) p_funcs')
t = once(t, '    RT (mkMPrivMachine b0 (of_hw h1) Machine) Q.\n  Proof.',
         '    runsToN RTstep (10 + KB capn)%nat (mkMPrivMachine b0 (of_hw h1) Machine) Q.\n  Proof.')
t = once(t, 'destruct (tramp_RT (Hw', 'destruct (tramp_RTN (Hw')
t = once(t, 'refine (HT Q _ (mkMPrivMachine', 'refine (HT Q (KB capn) _ (mkMPrivMachine')
t = once(t, 'refine (kernel_exit_RT_Q p_funcs', 'refine (KE p_funcs')

# ---- trap_cycle_RT_QN
c = lemma('trap_cycle_RT_Q', 'Theorem')
c = once(c, 'Theorem trap_cycle_RT_Q :', 'Theorem trap_cycle_RT_QN (KB : nat -> nat) (KE : KernelExitQN_spec KB) :')
c = once(c, '      RT (mkMPrivMachine b_in (of_hw h0) Machine) Q.\n  Proof.',
         '      runsToN RTstep (42 + (10 + KB capn))%nat (mkMPrivMachine b_in (of_hw h0) Machine) Q.\n  Proof.')
c = once(c, 'destruct (trap_entry_RT (Hw', 'destruct (trap_entry_RTN (Hw')
c = once(c, 'refine (HT Q _ (mkMPrivMachine', 'refine (HT Q (10 + KB capn)%nat _ (mkMPrivMachine')
c = once(c, 'exact (tramp_kernel_exit_RT_Q p_funcs', 'exact (tramp_kernel_exit_RT_QN KB KE p_funcs')

hdr = '''(** * T14 lot 3c bis : le cycle du noyau avec compte (engendré par scripts/mk-cyclen.py à partir de KRTEmbedQ.v).

    [exit_cont_QN] : la sortie (54 instructions) ; [KernelExitQN_spec KB] : énoncé du noyau compilé suivi de la sortie,
    en au plus [KB capn] pas (à démontrer côté coût du noyau : [KB capn = KERNEL_COST_B capn + 54]) ; [tramp_kernel_exit_RT_QN] :
    tremplin (10) puis cet énoncé ; [trap_cycle_RT_QN] : entrée (42) puis le reste, soit [42 + (10 + KB capn)] pas du trap
    à l'état [ExitFinalA] (après le [mret]). *)

'''
body = ('Section CycleN.\n  Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.\n\n' + e + '\n' + spec + '\n' + t + '\n' + c + 'End CycleN.\n')
open('proofs/kernel/KCycleN.v', 'w', encoding='utf8', newline='\n').write(hdr + head + body)
