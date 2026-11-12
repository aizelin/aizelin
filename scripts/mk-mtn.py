#!/usr/bin/env python3
"""T14 lot 3c : engendre KernelMTN.v, KernelSnipN.v, KernelMT2N.v (proofs/priv) : les règles de sûreté en code machine
du mode M (KernelMT.v, KernelMT2.v, section KernelSnipRT de KernelPmpSnip.v) en version « pas comptés » :
RTsN n Q P := de tout état de Q, toute exécution atteint P en au plus n pas (runsToN RTstep n).
Aucun fichier existant n'est modifié.  Usage : python3 scripts/mk-mtn.py   (depuis la racine du dépôt)"""
import re

P = 'proofs/priv/'


def rd(f):
    return open(P + f, encoding='utf8').read()


def wr(f, t):
    open(P + f, 'w', encoding='utf8', newline='\n').write(t)


def cut_lemma(body, name):
    """Retire d'un corps le lemme [name] (avec son commentaire de tête) ; il est fourni par le fichier d'origine."""
    pat = re.compile(r'(?:  \(\*\*(?:(?!\*\)).)*\*\)\n)?  Lemma ' + name + r'\b.*?Qed\.\n\n?', re.S)
    body, k = pat.subn('', body, count=1)
    assert k == 1, name
    return body


def counts(t, concl):
    """Dans l'énoncé d'un lemme (jusqu'à [Proof.]) : hypothèses [RTs] -> [RTsN n], dernière conclusion -> [concl]."""
    k = t.index(' :')
    t = t[:k] + ' {n: nat}' + t[k:]
    idx = [x.start() for x in re.finditer(r'RTs ', t)]
    assert idx, t[:80]
    last = idx[-1]
    out = t[:last] + 'RTsN ' + concl + ' ' + t[last + 4:]
    for i in reversed(idx[:-1]):
        out = out[:i] + 'RTsN n ' + out[i + 4:]
    return out


def conv(body, table):
    """Applique [counts] aux lemmes MT_* ; [table] donne la conclusion (par défaut [(S n)])."""
    def f(m):
        t = m.group(0)
        name = re.match(r'  (?:Lemma|Theorem) (\w+)', t).group(1)
        return counts(t, table.get(name, '(S n)'))
    return re.sub(r'  Lemma MT_\w+.*?Proof\.', f, body, flags=re.S)


IMPORTS_MT = ('Require Import processor.KernelMT processor.KernelCount.\n')

# ---------------------------------------------------------------------------------------------------------------------
# KernelMTN.v
s = rd('KernelMT.v')
head = s[s.index('From Coq'):s.index('Section KernelMT.')]
body = s[s.index('  Ltac mloop'):s.index('End KernelMT.')]
for nm in ['sat_loadWord_exec', 'sat_perm_ok', 'sat_perm_ok2', 'sat_wrrd']:
    body = cut_lemma(body, nm)
# règle générale : à la main
i = body.index('  (** Règle générale')
j = body.index('Qed.\n', i) + 5
tail_new = '''  (** Règle générale : une instruction lisible et exécutable dont la queue mène dans [Q] sans trap, où [P] est atteint
      en [n] pas, donne [P] en [S n] pas. *)
  Lemma MT_tail pc regs mem xa lg h i P (Q: MPrivMachine -> Prop) {n: nat} :
    fetchable pc mem xa i ->
    (forall m mc, @hw_okM width h -> m.(RiscvMachine.getPc) = pc -> m.(RiscvMachine.getNextPc) = Zmod.add pc 4 ->
        m.(RiscvMachine.getRegs) = regs -> m.(RiscvMachine.getMem) = mem -> m.(RiscvMachine.getXAddrs) = xa ->
        m.(RiscvMachine.getLog) = lg ->
        mcomp_sat_priv (tail_of i)
          (sP (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr pc)) m) (addMetricLoads 1 mc) (of_hw h) Machine)
          (fun _ => Q) (fun _ => False)) ->
    RTsN n Q P -> RTsN (S n) (St pc regs mem xa lg h) P.
  Proof.
    intros (Hx & Hl & Hv) Htail HQ s (Hok & m & mc & -> & Hpc & Hnp & Hr & Hm & Hxa & Hlg).
    eapply rtnStep with (mid := Q); [|exact HQ].
    destruct m as [r0 p0 n0 m0 x0 l0 t0]. cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs
      RiscvMachine.getMem RiscvMachine.getXAddrs RiscvMachine.getLog] in Hpc, Hnp, Hr, Hm, Hxa, Hlg. subst.
    apply (proj2 (run1_pre RV32IM (RiscvMachine.mkRiscvMachine regs pc (Zmod.add pc 4) mem xa lg t0) mc _ Machine (encode i) i _ _ eq_refl Hx Hl (decode_fetched _ _ Hv eq_refl))).
    eapply sat_weaken; [| |exact (Htail (RiscvMachine.mkRiscvMachine regs pc (Zmod.add pc 4) mem xa lg t0) mc Hok eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)].
    - intros r s' Hs'. exact Hs'.
    - intros s' H. exact H.
  Qed.
'''
body = body[:i] + tail_new + body[j:]
# les autres règles (MT_tail déjà traité : on le protège par un marqueur)
body = body.replace('Lemma MT_tail', 'Lemma MTTAIL')
body = conv(body, {})
body = body.replace('Lemma MTTAIL', 'Lemma MT_tail')
body = body.replace('MT_', 'MTN_')
body = body.replace('apply RT_step.', '')
sec = '''Section KernelMTN.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  (** [RTsN n Q P] : de tout état de [Q], toute exécution (sûre) atteint [P] en au plus [n] pas. *)
  Definition RTsN (n: nat) (Q: MPrivMachine -> Prop) (P: MPrivMachine -> Prop) : Prop :=
    forall s, Q s -> runsToN RTstep n s P.

  Lemma RTsN_mono (n m: nat) Q P : (n <= m)%nat -> RTsN n Q P -> RTsN m Q P.
  Proof. intros H HU s Hs. exact (runsToN_mono _ n m s P H (HU s Hs)). Qed.

  Lemma RTsN_weak n (Q P P': MPrivMachine -> Prop) : RTsN n Q P -> (forall t, P t -> P' t) -> RTsN n Q P'.
  Proof. intros H Hp s Hs. exact (runsToN_weaken _ n s P P' (H s Hs) Hp). Qed.

  Lemma RTsN_RTs n Q P : RTsN n Q P -> RTs Q P.
  Proof. intros H s Hs. exact (runsToN_runsTo _ n s P (H s Hs)). Qed.

  Lemma RTsN_trans n m Q R P : RTsN n Q R -> RTsN m R P -> RTsN (n + m) Q P.
  Proof. intros H1 H2 s Hs. exact (runsToN_trans _ n m s R P (H1 s Hs) (fun t Ht => H2 t Ht)). Qed.

'''
hdr = '''(** * T14 lot 3c : règles de sûreté du code machine du mode M avec compte (engendré par scripts/mk-mtn.py à partir de KernelMT.v).

    [RTsN n Q P] : de tout état de [Q], toute exécution atteint [P] en au plus [n] pas.  Chaque règle [MTN_<instruction>]
    est celle de [KernelMT] avec un pas de plus au compte.  Aucun axiome. *)

'''
wr('KernelMTN.v', hdr + head + IMPORTS_MT + 'Import ListNotations.\n\nLocal Open Scope Z_scope.\n\n' + sec + body + 'End KernelMTN.\n')

# ---------------------------------------------------------------------------------------------------------------------
# KernelSnipN.v : section KernelSnipRT de KernelPmpSnip.v
s = rd('KernelPmpSnip.v')
head2 = s[s.index('From Coq'):s.index('Local Open Scope Z_scope.')] if 'From Coq' in s else ''
i = s.index('Section KernelSnipRT.')
j = s.index('End KernelSnipRT.')
snip = s[i:j]
snip = snip[snip.index('  Ltac mloop'):]
snip = conv(snip, {'MT_simple': '(length L + n)', 'MT_snip': '(15 + n)'})
assert 'RTsN (length L + n)' in snip and 'RTsN (15 + n)' in snip
old = '    apply (MT_simple (snip_head c) pc0 regs mem xa lg h P HC1 HX1 (snip_simple (Hw := Hw) c regs h)).'
assert old in snip
snip = snip.replace(old, '    replace (15 + n)%nat with (length (snip_head c) + (1 + n))%nat by (rewrite Hlen; reflexivity).\n'
                    '    apply (MT_simple (snip_head c) pc0 regs mem xa lg h P HC1 HX1 (snip_simple (Hw := Hw) c regs h)).')
snip = snip.replace('MT_', 'MTN_')
snip = snip.replace('(* Les tactiques de [KernelMT.v] sont locales à sa section : on les recopie. *)\n', '')
secs = '''Section KernelSnipN.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

'''
hdr = '''(** * T14 lot 3c : la routine PMP (KernelPmpSnip) et les suites d'instructions simples avec compte (engendré par
    scripts/mk-mtn.py à partir de la section [KernelSnipRT] de KernelPmpSnip.v).  [MTN_snip] : 15 instructions. *)

'''
wr('KernelSnipN.v', hdr + head2 + 'Require Import processor.KernelPmpSnip processor.KernelMTN processor.KernelCount.\nImport ListNotations.\n\nLocal Open Scope Z_scope.\n\n'
   + secs + snip + 'End KernelSnipN.\n')

# ---------------------------------------------------------------------------------------------------------------------
# KernelMT2N.v
s = rd('KernelMT2.v')
head3 = s[s.index('From Coq'):s.index('Section KernelMT2.')]
head3 = head3.replace('Import ListNotations.', '')
i0 = head3.index('(* isa-conf2 lot C : [MPRV]')
head3 = head3[:i0]
i = s.index('Section KernelMT2.')
j = s.index('End KernelMT2.')
p1 = s[i:j]
# sections : MT_saves et MT_loads seulement
a = p1.index('  Lemma MT_saves')
b = p1.index('  (** Les registres après la suite')
saves = p1[a:b]
a = p1.index('  Lemma MT_loads')
c = p1.index('  (** Les faits sur [loads_regs]')
loads = p1[a:c]
k = s.index('Section KernelMT3.')
p3 = s[k:s.index('End KernelMT3.')]
p3 = p3[p3.index('  (** Le tremplin'):]

def conv2(txt, table):
    txt = txt.replace('Lemma MT_', 'Lemma MTLL_')
    def f(m):
        t = m.group(0)
        name = re.match(r'  Lemma (\w+)', t).group(1)
        return counts(t, table[name.replace('MTLL_', 'MT_')])
    txt = re.sub(r'  Lemma MTLL_\w+.*?Proof\.', f, txt, flags=re.S)
    return txt.replace('Lemma MTLL_', 'Lemma MT_')

saves = conv2(saves, {'MT_saves': '(length L + n)'})
loads = conv2(loads, {'MT_loads': '(length L + n)'})
# MT_phase_C est dans p3
p3 = conv2(p3, {'MT_phase_C': '(S (S n))'})

# théorèmes : (forall P, RTs A P -> RTs B P) -> (forall P n, RTsN n A P -> RTsN (K + n) B P)
def thm(txt, name, K):
    pat = re.compile(r'(  Theorem ' + name + r'\b.*?)\(forall P, RTs (.*?) P ->(\s*)RTs (\(St [^\n]*?\)) P\)\.\n  Proof\.', re.S)
    m = pat.search(txt)
    assert m, name
    new = m.group(1) + '(forall P n, RTsN n ' + m.group(2) + ' P ->' + m.group(3) + 'RTsN (' + str(K) + ' + n) ' + m.group(4) + ' P).\n  Proof.'
    return txt[:m.start()] + new + txt[m.end():]

# tremplin 9, sortie 52, entrée 42, sortie avec a0 54
p3 = thm(p3, 'tramp_RT', 9)
p3 = thm(p3, 'trap_exit_RT', 52)
p3 = thm(p3, 'trap_entry_RT', 42)
p3 = thm(p3, 'trap_exit_a0_RT', 54)
# preuves : intros P Hnext -> intros P n Hnext
n1 = p3.count('intros P Hnext')
p3 = p3.replace('intros P Hnext', 'intros P n Hnext')
assert n1 == 4, n1
p3 = p3.replace('exact (HRT P Hnext)', 'exact (HRT P n Hnext)')
p3 = p3.replace('MT_', 'MTN_').replace('tramp_RT', 'tramp_RTN').replace('trap_exit_RT', 'trap_exit_RTN') \
       .replace('trap_entry_RT', 'trap_entry_RTN').replace('trap_exit_a0_RT', 'trap_exit_a0_RTN')
saves = saves.replace('MT_', 'MTN_')
loads = loads.replace('MT_', 'MTN_')
ctx = '''  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.

'''
hdr = '''(** * T14 lot 3c : suites de [sw] et de [lw], tremplin, entrée et sortie du noyau avec compte (engendré par
    scripts/mk-mtn.py à partir de KernelMT2.v).

    [trap_entry_RTN] : 42 instructions jusqu'à l'appel du noyau ; [tramp_RTN] : 9 ; [trap_exit_RTN] : 52 (dont 15 de
    la routine PMP) jusqu'au [mret] compris ; [trap_exit_a0_RTN] : 54.  Les hypothèses et les faits sont ceux de
    [KernelMT2] ; seule la dernière conjonction change : [RTsN n] en hypothèse, [RTsN (K + n)] en conclusion. *)

'''
wr('KernelMT2N.v', hdr + head3 + 'Require Import processor.KernelMT2 processor.KernelMTN processor.KernelSnipN processor.KernelCount.\n'
   'Require Import processor.KernelEntry processor.KernelTramp processor.KernelExit processor.CsrSpec processor.KernelPmpSnip.\n'
   'Import ListNotations.\n\nLocal Open Scope Z_scope.\n\nSection KernelMT2N.\n' + ctx + saves + loads + 'End KernelMT2N.\n\n'
   'Section KernelMT3N.\n' + ctx + p3 + 'End KernelMT3N.\n')
