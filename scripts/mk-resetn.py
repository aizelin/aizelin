#!/usr/bin/env python3
"""T14 lot 5.5 (a) : engendre proofs/kernel/KResetN.v : du reset à GoodO 0 en 26 pas XS (boot.s compté).
Usage : python3 scripts/mk-resetn.py (racine du dépôt)"""
k = open('proofs/kernel/KBoundSys.v', encoding='utf8').read()
i = k.index('Require Import Coq.Lists.List.')
j = k.index('Require Import KLive.')
head = k[i:j]
head += ('Require Import KLive KBound KBoundSys KImageHex KImageHex2 KReset KFinalC.\n'
         'Require Import processor.KernelCount processor.KernelBootN processor.KernelMTN.\n\n')
body = r'''Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

(** Jumeau compté de [KOut.system_from_reset_O] : du reset à un bon état [GoodO 0], boot.s fait 26 pas. *)
Theorem system_from_reset_ON (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  RTsN (length boot_head + S (length boot_stub1 + S (S 0))) (St (Wd 0) regs img_mem xs_img2 nil h) (GoodO 0).
Proof.
  intros Hok Hregs.
  apply (boot_RTN (Hw := eq_refl) (n := 0) (Wd 0) (Wd 0xD8) regs img_mem xs_img2 nil h _ img_CodeAt img_XAt img_CodeAt_stub img_XAt_stub ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
  intros s0 Hs0. apply rtnDone. destruct (dynboot_hex2 regs Hregs) as (DB & Hhi).
  exact (boot_goodO (mach_img2 regs) h Hok DB Hhi eq_refl s0 Hs0).
Qed.

(** En pas de la machine de spécification : 26 pas [XS] depuis le reset. *)
Theorem reset_boot_steps (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  forall s, St (Wd 0) regs img_mem xs_img2 nil h s -> runsToN XS 26 s (GoodO 0).
Proof.
  intros Hok Hregs s Hs.
  pose proof (system_from_reset_ON h regs Hok Hregs s Hs) as H.
  exact (runsToN_step_mono _ _ RTstep_XS _ _ _ H).
Qed.
'''
hdr = ('(** * T14 lot 5.5 (a) : le démarrage compté (engendré par scripts/mk-resetn.py).\n\n    [reset_boot_steps] : de tout état de reset (pc 0, mode M, '
       'CSR valides, registres définis, RAM = image), toute exécution de la machine de spécification atteint [GoodO 0] en 26 pas. *)\n\n')
open('proofs/kernel/KResetN.v', 'w', encoding='utf8', newline='\n').write(hdr + head + body)
