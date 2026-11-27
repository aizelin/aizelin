#!/usr/bin/env python3
"""T14 lot 5.5 (a) : engendre proofs/priv/KernelBootN.v, jumeau compté de KernelBootRT.boot_RT : de l'état de reset,
boot.s (tête de 21 mots, saut, bloc final de 4 mots dont le mret) atteint l'état d'arrivée du mret en
length boot_head + S (length boot_stub1 + S (S n)) = 26 + n pas (RTsN).
Usage : python3 scripts/mk-bootn.py  (racine du dépôt)"""
s = open('proofs/priv/KernelBootRT.v', encoding='utf8').read()
head = s[s.index('From Coq'):s.index('Section KernelBootRT.')]
head = head.replace('Require Import processor.KernelMT.', 'Require Import processor.KernelMT processor.KernelMTN processor.KernelSnipN processor.KernelCount.')
assert 'KernelSnipN' in head
i = s.index('  (** [boot.s]')
j = s.index('End KernelBootRT.')
t = s[i:j]
t = t.replace('Lemma boot_RT_core (pc pc2', 'Lemma boot_RTN_core {n: nat} (pc pc2')
t = t.replace('Theorem boot_RT (pc pc2', 'Theorem boot_RTN {n: nat} (pc pc2')
t = t.replace('boot_RT_core pc pc2', 'boot_RTN_core pc pc2')
old1 = '    RTs (StRet r2 mem xa lg (csr_set h2 (lookupCSR 0x300) 0x80)) P ->\n    RTs (St pc regs mem xa lg h) P.'
new1 = '    RTsN n (StRet r2 mem xa lg (csr_set h2 (lookupCSR 0x300) 0x80)) P ->\n    RTsN (length boot_head + S (length boot_stub1 + S (S n))) (St pc regs mem xa lg h) P.'
assert old1 in t
t = t.replace(old1, new1)
old2 = '    RTs (StRet (boot_regs regs h) mem xa lg (hboot h)) P ->\n    RTs (St pc regs mem xa lg h) P.'
new2 = '    RTsN n (StRet (boot_regs regs h) mem xa lg (hboot h)) P ->\n    RTsN (length boot_head + S (length boot_stub1 + S (S n))) (St pc regs mem xa lg h) P.'
assert old2 in t
t = t.replace(old2, new2)
t = t.replace('MT_simple', 'MTN_simple').replace('MT_mret', 'MTN_mret').replace('MT_jal', 'MTN_jal').replace('MT_csrrw', 'MTN_csrrw')
hdr = ('(** * T14 lot 5.5 (a) : [boot.s] avec compte (engendré par scripts/mk-bootn.py à partir de KernelBootRT.v).\n\n'
       '    [boot_RTN] : de l\'état de reset, la tête de [boot.s], le saut et le bloc final (dont le [mret]) atteignent l\'état '
       'd\'arrivée du [mret] en [26 + n] pas (21 + 1 + 4 : boot.s exécute 26 instructions). *)\n\n')
body = ('Section KernelBootN.\n  Context {width: Z} {BW: Bitwidth width}.\n  Local Notation word := (bits width).\n'
        '  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.\n  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.\n'
        '  Context {mmio_spec: MMIOSpec}.\n  Context {Hw: width = 32}.\n  Local Notation M := (free action result).\n'
        '  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).\n\n' + t + 'End KernelBootN.\n')
open('proofs/priv/KernelBootN.v', 'w', encoding='utf8', newline='\n').write(hdr + head + 'Local Open Scope Z_scope.\n\n' + body)
