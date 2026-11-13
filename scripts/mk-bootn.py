#!/usr/bin/env python3
"""T14 lot 5.5 (a) : engendre proofs/priv/KernelBootN.v, jumeau compté de KernelBootRT.boot_RT : de l'état de reset,
boot.s (boot_head puis mret) atteint l'état d'arrivée du mret en length boot_head + 1 + n pas (RTsN).
Usage : python3 scripts/mk-bootn.py  (racine du dépôt)"""
s = open('proofs/priv/KernelBootRT.v', encoding='utf8').read()
head = s[s.index('From Coq'):s.index('Section KernelBootRT.')]
head = head.replace('Require Import processor.KernelMT.', 'Require Import processor.KernelMT processor.KernelMTN processor.KernelSnipN processor.KernelCount.')
assert 'KernelSnipN' in head
i = s.index('  (** [boot.s]')
j = s.index('  Qed.\n', i) + 7
t = s[i:j]
t = t.replace('Theorem boot_RT (pc: word)', 'Theorem boot_RTN {n: nat} (pc: word)')
t = t.replace('    RTs (StRet (fst (exec_list boot_head regs h)) mem xa lg (hboot h)) P ->\n    RTs (St pc regs mem xa lg h) P.',
              '    RTsN n (StRet (fst (exec_list boot_head regs h)) mem xa lg (hboot h)) P ->\n    RTsN (length boot_head + S n) (St pc regs mem xa lg h) P.')
assert 'RTsN (length boot_head + S n)' in t
t = t.replace('MT_simple', 'MTN_simple').replace('MT_mret', 'MTN_mret')
hdr = ('(** * T14 lot 5.5 (a) : [boot.s] avec compte (engendré par scripts/mk-bootn.py à partir de KernelBootRT.v).\n\n'
       '    [boot_RTN] : de l\'état de reset, [boot_head] puis [mret] atteignent l\'état d\'arrivée du [mret] en [length boot_head + 1 + n] pas '
       '(22 + 1 : boot.s fait 23 instructions). *)\n\n')
body = ('Section KernelBootN.\n  Context {width: Z} {BW: Bitwidth width}.\n  Local Notation word := (bits width).\n'
        '  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.\n  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.\n'
        '  Context {mmio_spec: MMIOSpec}.\n  Context {Hw: width = 32}.\n  Local Notation M := (free action result).\n'
        '  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).\n\n' + t + 'End KernelBootN.\n')
open('proofs/priv/KernelBootN.v', 'w', encoding='utf8', newline='\n').write(hdr + head + 'Local Open Scope Z_scope.\n\n' + body)
