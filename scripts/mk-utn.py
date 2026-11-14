#!/usr/bin/env python3
"""Engendre proofs/priv/KernelUTN.v : les règles UT_* de KernelUT.v en version « pas comptés » (UTN_*, runsToN).
Usage : python3 scripts/mk-utn.py   (depuis la racine du dépôt)"""
import re

src = open('proofs/priv/KernelUT.v', encoding='utf8').read()
body = src[src.index('  (** Boucle de réduction'):src.index('End KernelUT.')]

# blocs déjà fournis par KernelUT (à ne pas recopier)
for name in ['USt_next', 'negb_reg_eqb_refl', 'sat_loadByte_exec', 'sat_storeWord_exec', 'sat_storeWord_mmio',
             'sat_ecall_user', 'getPc_wle', 'getRegs_wle']:
    pat = re.compile(r'(?:  \(\*\*(?:(?!\*\)).)*\*\)\n)?  Lemma ' + name + r'\b.*?Qed\.\n', re.S)
    body, k = pat.subn('', body, count=1)
    assert k == 1, name

body = body.replace('UT_', 'UTN_')
# lemmes : un argument de plus, le compte n
# prémisse (reste) et conclusion (dernier UTs avant le point) : on traite lemme par lemme
def fix(m):
    t = m.group(0)
    k = t.index(' :')
    t = t[:k] + ' {n: nat}' + t[k:]
    idx = [x.start() for x in re.finditer(r'UTs ', t)]
    if not idx:
        return t
    last = idx[-1]
    out = t[:last] + 'UTsN (S n) ' + t[last + 4:]
    for i in reversed(idx[:-1]):
        out = out[:i] + 'UTsN n ' + out[i + 4:]
    return out
body = re.sub(r'  Lemma UTN_\w+.*?Proof\.', lambda m: fix(m), body, flags=re.S)
body = body.replace('apply runsToStep with (midset := Q); [|exact HQ].', 'apply rtnStep with (mid := Q); [|exact HQ].')
body = body.replace('(fun s Hs => runsToDone UStep s P Hs)', '(fun s Hs => rtnDone UStep n s P Hs)')

body = body.replace('apply sat_ecall_user;', 'apply (sat_ecall_user (Hw := Hw));')

head = '''(** * T14 lot 2 : règles de [UT] avec compte (engendré par scripts/mk-utn.py à partir de KernelUT.v).

    [UTsN n Q P] : de tout état de [Q], toute exécution utilisateur atteint [P] en au plus [n] pas.  Chaque règle
    [UTN_<instruction>] est celle de [KernelUT] avec un pas de plus au compte. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.Monads.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Utility.runsToNonDet.
Require Import riscv.Spec.Primitives.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.Execute.
Require Import riscv.Spec.ExecuteI.
Require Import riscv.Spec.LeakageOfInstr.
Require Import riscv.Utility.Encode.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import processor.PrivPlatform.
Require Import processor.CsrSpec.
Require Import processor.KernelModel.
Require Import processor.KernelProg.
Require Import processor.KernelTrip.
Require Import processor.KernelConf2.
Require Import processor.KernelPhase.
Require Import processor.KernelUT.
Require Import processor.KernelCount.
Import ListNotations.

Local Open Scope Z_scope.

Section KernelUTN.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).
  Local Notation mkM := mkMetricRiscvMachine.
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  Definition UTsN (n: nat) (Q: MPrivMachine -> Prop) (P: MPrivMachine -> Prop) : Prop :=
    forall s, Q s -> runsToN UStep n s P.

  Lemma UTsN_mono (n m: nat) Q P : (n <= m)%nat -> UTsN n Q P -> UTsN m Q P.
  Proof. intros H HU s Hs. exact (runsToN_mono _ n m s P H (HU s Hs)). Qed.

  Lemma UTsN_monoR {n m: nat} Q P : UTsN n Q P -> (n <= m)%nat -> UTsN m Q P.
  Proof. intros H Hnm. exact (UTsN_mono n m Q P Hnm H). Qed.

  Lemma UTsN_wm {n m: nat} Q P P' : UTsN n Q P -> (n <= m)%nat -> (forall t, P t -> P' t) -> UTsN m Q P'.
  Proof. intros H Hnm Hp s Hs. exact (runsToN_weaken _ m s P P' (runsToN_mono _ n m s P Hnm (H s Hs)) Hp). Qed.

  Lemma UTsN_weak n (Q P P': MPrivMachine -> Prop) : UTsN n Q P -> (forall t, P t -> P' t) -> UTsN n Q P'.
  Proof. intros H Hp s Hs. exact (runsToN_weaken _ n s P P' (H s Hs) Hp). Qed.

  Lemma UTsN_UTs n Q P : UTsN n Q P -> UTs Q P.
  Proof. intros H s Hs. exact (runsToN_runsTo _ n s P (H s Hs)). Qed.

'''
open('proofs/priv/KernelUTN.v', 'w', encoding='utf8', newline='\n').write(head + body + 'End KernelUTN.\n')


# ---------------------------------------------------------------------------------------------------------------------
# Phases du producteur (KernelUProd) et du consommateur (KernelUCons), avec compte.
# K : nombre d'instructions du plus long chemin de la phase (une règle = une instruction ; l'ecall compte pour une).
KP = {'phase_tail': 3, 'phase_beq': 6, 'phase_send_resume': 11, 'phase_loop_top': 8, 'phase_yield_resume': 10,
      'phase_start': 17}
KC = {'cphase_tail': 3, 'cphase_after_recv': 11, 'cphase_loop_top': 5, 'cphase_yield_resume': 7, 'cphase_start': 12}


def imports(path, upto):
    t = open(path, encoding='utf8').read()
    return t[t.index('From Coq'):t.index(upto)]


def transform_phases(txt, K):
    def stmt(m):
        t = m.group(0)
        name = re.match(r'  Lemma (\w+)', t).group(1)
        return t.replace('UTs (', 'UTsN %d (' % K[name], 1)
    txt = re.sub(r'  Lemma \w*phase_\w+.*?Proof\.', stmt, txt, flags=re.S)
    txt = txt.replace('UTs_weak _ _ _', 'UTsN_weak _ _ _ _')
    txt = txt.replace('|- UTs (USt', '|- UTsN _ (USt')
    txt = txt.replace('UT_', 'UTN_')
    txt = txt.replace('phase_', 'phaseN_')
    return txt


def drop_defs(txt, names):
    for n in names:
        pat = re.compile(r'  Definition ' + n + r' [^\n]*\n(?:    [^\n]*\n)*')
        txt, k = pat.subn('', txt, count=1)
        assert k == 1, n
    return txt


def gen_prod():
    s = open('proofs/priv/KernelUProd.v', encoding='utf8').read()
    i = s.index('  (** Un [sw sp'); j = s.index('Qed.\n', i) + 5
    sw = s[i:j]
    sw = sw.replace('UTs (USt (Zmod.add pc 4)', 'UTsN n (USt (Zmod.add pc 4)').replace('    UTs (USt pc regs mem xa lg h) P.', '    UTsN (S n) (USt pc regs mem xa lg h) P.')
    sw = sw.replace('Lemma sw_stack_u c', 'Lemma sw_stack_uN {n: nat} c').replace('UT_sw', 'UTN_sw')
    i = s.index('Ltac pcn N :='); pcn = s[i:s.index('\n\n', i) + 2]
    pcn = pcn.replace('pcn', 'pcnN').replace('UTs (USt', 'UTsN _ (USt')
    k = s.index('  Local Notation UTaddi'); body = s[k:s.index('End Prod.')]
    body = drop_defs(body, ['YieldRp', 'SendRp'])
    body = transform_phases(body, KP).replace('pcn ', 'pcnN ').replace('sw_stack_u ', 'sw_stack_uN ')
    site = "eapply (phaseN_tail _ _ _ _ _ 0 a); [exact HE | rsimp; repeat rewrite add_ZToReg32; reflexivity | lia | rsimp; exact H11]."
    assert site in body
    body = body.replace(site, "eapply UTsN_monoR; [ " + site[:-1] + " | lia ].")
    head = imports('proofs/priv/KernelUProd.v', 'Local Open Scope Z_scope.')
    head = '(** * T14 lot 2 : phases du producteur avec compte (engendré par scripts/mk-utn.py à partir de KernelUProd.v). *)\n\n' + head
    head += 'Require Import processor.KernelUT processor.KernelUProd processor.KernelUTN processor.KernelCount.\nImport ListNotations.\n\nLocal Open Scope Z_scope.\n\n'
    sec = ('Ltac pcnN_dummy := idtac.\n' + pcn + '\nSection ProdN.\n  Context {BW: Bitwidth 32}.\n  Local Notation word := (bits 32).\n'
           '  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.\n  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.\n'
           '  Context {mmio_spec: MMIOSpec}.\n  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).\n\n' + sw + '\n' + body + 'End ProdN.\n')
    open('proofs/priv/KernelUProdN.v', 'w', encoding='utf8', newline='\n').write(head + sec)


def gen_cons():
    s = open('proofs/priv/KernelUCons.v', encoding='utf8').read()
    k = s.index('  Local Notation UTaddi'); body = s[k:s.index('End Cons.')]
    body = drop_defs(body, ['RecvRp', 'CYieldRp', 'cons_out'])
    body = transform_phases(body, KC).replace('pcn ', 'pcnN ').replace('sw_stack_u ', 'sw_stack_uN ')
    body = body.replace('UTs (USt', 'UTsN _ (USt')
    site = "eapply cphaseN_tail; [exact HE | rsimp; reflexivity]."
    assert site in body
    body = body.replace(site, "eapply UTsN_monoR; [ eapply cphaseN_tail; [exact HE | rsimp; reflexivity] | lia ].")
    head = imports('proofs/priv/KernelUCons.v', 'Local Open Scope Z_scope.')
    head = '(** * T14 lot 2 : phases du consommateur avec compte (engendré par scripts/mk-utn.py à partir de KernelUCons.v). *)\n\n' + head
    head += 'Require Import processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUProdN processor.KernelUTN processor.KernelCount.\nImport ListNotations.\n\nLocal Open Scope Z_scope.\n\n'
    sec = ('Section ConsN.\n  Context {BW: Bitwidth 32}.\n  Local Notation word := (bits 32).\n'
           '  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.\n  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.\n'
           '  Context {mmio_spec: MMIOSpec}.\n  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).\n\n' + body + 'End ConsN.\n')
    open('proofs/priv/KernelUConsN.v', 'w', encoding='utf8', newline='\n').write(head + sec)


def gen_sys():
    s = open('proofs/priv/KernelUSys.v', encoding='utf8').read()
    i = s.index('  Lemma user_UT')
    j = s.index('  Qed.\n', i) + 7
    lem = s[i:j]
    B = max(list(KP.values()) + list(KC.values()))
    lem = lem.replace('Lemma user_UT ', 'Lemma user_UTN ')
    lem = lem.replace('UTs (USt pc regs mem xa lg h) (TrapAny', 'UTsN %d (USt pc regs mem xa lg h) (TrapAny' % B)
    lem, k = re.subn(r'eapply UTs_weak; \[exact \((.*)\)\|\]\.', r'eapply UTsN_wm; [exact (\1) | lia |].', lem)
    assert k == 6, k
    lem = re.sub(r'phase_(tail|beq|send_resume|loop_top|yield_resume|start|after_recv)', lambda m: 'phaseN_' + m.group(1), lem)
    head = imports('proofs/priv/KernelUSys.v', 'Section Sys.')
    head = ('(** * T14 lot 2 : la phase utilisateur avec compte (engendré par scripts/mk-utn.py à partir de KernelUSys.v).\n\n'
            '    [user_UTN] : de tout état sain, toute exécution utilisateur atteint le trap en au plus %d instructions. *)\n\n' % B) + head
    head += ('Require Import processor.KernelUSys processor.KernelUProdN processor.KernelUConsN processor.KernelUTN processor.KernelCount.\n'
             'Import ListNotations.\n\nLocal Open Scope Z_scope.\n\n')
    sec = ('Section SysN.\n  Context {BW: Bitwidth 32}.\n  Local Notation word := (bits 32).\n'
           '  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.\n  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.\n'
           '  Context {mmio_spec: MMIOSpec}.\n  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).\n\n'
           '  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\\ isMMIOAligned 4 (pcZ 0x1001200c).\n\n' + lem + 'End SysN.\n')
    open('proofs/priv/KernelUSysN.v', 'w', encoding='utf8', newline='\n').write(head + sec)


gen_prod()
gen_cons()
gen_sys()

