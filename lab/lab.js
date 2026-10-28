// Aizelin Lab : lecture d'une trace (scripts/lab-trace.sh) et rejeu dans le navigateur.
// Position k (0..n) : état après le retrait des k premières instructions.  Registres et mémoire sont
// reconstruits par rejeu depuis des instantanés ; aucune donnée n'est envoyée nulle part.
"use strict";

const MSG = "Hello from CompCert\n";
const RAM_BYTES = 1 << 15;
const KINDS = { N: 0, Z: 1, L: 2, l: 3, S: 4, F: 5, G: 6 };
const KIND_LABEL = ["écriture d'un registre (wbNm)", "sans écriture de registre (wbNmZ)",
  "chargement, réponse de la mémoire (repLd)", "chargement vers x0 (repLdZ)", "rangement acquitté (repSt)",
  "chargement refusé par la PMP : trap (reqLdF)", "rangement refusé par la PMP : trap (reqStF)"];
// Règle de la spécification proc qui simule la règle de retrait de p4mm (KamiPipeRelD.specRule, PipeRS_table) ;
// pour les accès mémoire, le pas de proc a lieu quand la mémoire traite la requête (processLd, processSt), et
// la règle de retrait elle-même est un pas vide de proc.
const KIND_RULE = ["wbNm", "wbNmZ", "repLd", "repLdZ", "repSt", "reqLdF", "reqStF"];
const KIND_SPEC = ["execNm", "execNmZ", "execLd", "execLdZ", "execSt", "execLdF", "execStF"];
const KIND_MEM = [null, null, "processLd", "processLd", "processSt", null, null];
function ruleText(kind) {
  const ref = `(<code>KamiPipeRelD.p4mm_step_rel</code>, table <code>KamiPipeRelD.PipeRS_table</code>)`;
  return KIND_MEM[kind] === null ?
    `Dans le processeur, la règle de retrait <code>${KIND_RULE[kind]}</code> de <code>p4mm</code> est simulée par la règle <code>${KIND_SPEC[kind]}</code> de la spécification <code>proc</code> ${ref}.` :
    `Dans le processeur, le pas de la spécification <code>proc</code> (<code>${KIND_SPEC[kind]}</code>) a eu lieu quand la mémoire a traité la requête (règle <code>${KIND_MEM[kind]}</code> de <code>p4mm</code>) ; la règle de retrait <code>${KIND_RULE[kind]}</code> est un pas vide de <code>proc</code> ${ref}.`;
}

// Disposition de l'image vérifiée (scripts/mk-image.py, docs/c4-isolation-memoire.md).  Une trace de programme nu
// (scripts/lab-prog.sh) apporte sa propre disposition (lignes « # region ») ; les périphériques restent les mêmes.
const DEMO_REGIONS = [
  { lo: 0x0, hi: 0x60, name: "amorçage", proof: "KernelBoot.boot_correct, KernelBootRT.boot_RT", cls: "boot", mode: "M", detail: "boot.s : PMP, mtvec, contextes, premier mret (KernelBoot.boot_correct)" },
  { lo: 0x60, hi: 0xd8, name: "routines PMP", proof: "KernelPmpSnip.Trip_snip, KernelPmpSnip.MT_snip", cls: "stub", mode: "M", detail: "KernelPmpSnip : PMP propre à chaque processus, adresses comprises (C4c)" },
  { lo: 0x100, hi: 0x1a8, name: "entrée de trap", proof: "KernelMT2.trap_entry_RT", cls: "stub", mode: "M", detail: "trap_entry : sauvegarde du contexte (prouvé au niveau ISA)" },
  { lo: 0x1a8, hi: 0x250, name: "sortie de trap", proof: "KernelMT2.trap_exit_a0_RT", cls: "stub", mode: "M", detail: "trap_exit : restauration, PMP du processus, mret" },
  { lo: 0x250, hi: 0x280, name: "tremplin", proof: "KernelMT2.tramp_RT", cls: "stub", mode: "M", detail: "appel du noyau compilé" },
  { lo: 0x280, hi: 0x800, name: "noyau", proof: "KRTEmbed.trap_cycle_RT, KSafeImg.ksafe_img (noyau compilé : compiler_correct_wp)", cls: "kernel", mode: "M", detail: "micronoyau bedrock2 compilé (compiler_correct_wp, AbsKernel.step)" },
  { lo: 0x800, hi: 0x1800, name: "données et pile du noyau", cls: "kdata", mode: "", detail: "processus courant 0x800, contextes 0x840, files 0xA00, pile sous 0x1800" },
  { lo: 0x2000, hi: 0x3000, name: "producteur", proof: "KernelUSysR.user_UTR ; confinement : KernelUSys.user_store_confined, user_load_confined, user_fetch_confined", cls: "p0", mode: "U", detail: "processus 0 : binaire CompCert, envoie le message caractère par caractère" },
  { lo: 0x3000, hi: 0x4000, name: "consommateur", proof: "KernelUSysR.user_UTR ; confinement : KernelUSys.user_store_confined, user_load_confined, user_fetch_confined", cls: "p1", mode: "U", detail: "processus 1 : binaire CompCert, reçoit et écrit sur le port de sortie" },
  { lo: 0x4000, hi: 0x6000, name: "pile du producteur", cls: "p0data", mode: "", detail: "seule RAM écrivable par le processus 0" },
  { lo: 0x6000, hi: 0x8000, name: "pile du consommateur", cls: "p1data", mode: "", detail: "RAM écrivable par le processus 1" },
];
const MMIO_REGIONS = [
  { lo: 0x02000000, hi: 0x02010000, name: "CLINT (timer)", cls: "mmio", mode: "", detail: "périphérique de system.v" },
  { lo: 0x10012000, hi: 0x10013000, name: "port de sortie (GPIO)", cls: "mmio", mode: "", detail: "0x1001200c : un caractère dans les bits 23..16" },
  { lo: 0x10024000, hi: 0x10025000, name: "SPI", cls: "mmio", mode: "", detail: "périphérique de system.v" },
];
let REGIONS = DEMO_REGIONS.concat(MMIO_REGIONS);
// Classes du code : 3 et 4 sont les deux processus de l'image vérifiée, 5 le code d'un programme nu.
const CLASS_ORDER = ["boot", "stub", "kernel", "p0", "p1", "prog"];
const isUser = (cls) => cls === 3 || cls === 4;
// Fichiers de preuve des modules cités (liens vers le dépôt GitHub du projet, privé : accès requis).
const REPO = "https://github.com/kovarci/RISC-V/blob/main/";
const PROOF_FILES = {
  KernelBoot: "proofs/priv/KernelBoot.v", KernelBootRT: "proofs/priv/KernelBootRT.v", KernelPmpSnip: "proofs/priv/KernelPmpSnip.v",
  KernelMT2: "proofs/priv/KernelMT2.v", KernelUSysR: "proofs/priv/KernelUSysR.v", KernelUSys: "proofs/priv/KernelUSys.v",
  KRTEmbed: "proofs/kernel/KRTEmbed.v", KSafeImg: "proofs/kernel/KSafeImg.v", KHwOut: "proofs/kernel/KHwOut.v",
  KHwIso: "proofs/kernel/KHwIso.v", KHwProg: "proofs/kernel/KHwProg.v", KHw: "proofs/kernel/KHw.v",
  KamiPrivEnd: "proofs/priv/KamiPrivEnd.v", KamiCsr: "proofs/priv/KamiCsr.v", KernelMT: "proofs/priv/KernelMT.v",
  Kernel: "proofs/kernel/Kernel.v", AbsKernel: "proofs/kernel/AbsKernel.v", KamiPipeRelD: "proofs/priv/KamiPipeRelD.v",
  KamiPipeProg: "proofs/priv/KamiPipeProg.v",
};
function linkProofs(s) {
  return s.replace(/\b([A-Za-z0-9]+)\.([A-Za-z_][A-Za-z0-9_]*)\b/g, (m, mod) =>
    PROOF_FILES[mod] ? `<a href="${REPO}${PROOF_FILES[mod]}" target="_blank" rel="noopener">${m}</a>` : m);
}
function regionIn(regions, a) { for (const r of regions) if (a >= r.lo && a < r.hi) return r; return null; }
function regionOf(a) { return regionIn(REGIONS, a); }
// Octets attendus sur le port (ligne « # attendu ») : \n, \\ et \xNN, le reste en UTF-8, comme scripts/lab-trace.py.
function unescapeBytes(s) {
  const out = [], enc = new TextEncoder();
  for (let i = 0; i < s.length; i++) {
    if (s[i] === "\\" && s[i + 1] === "n") { out.push(10); i++; continue; }
    if (s[i] === "\\" && s[i + 1] === "\\") { out.push(92); i++; continue; }
    if (s[i] === "\\" && s[i + 1] === "x") { out.push(parseInt(s.slice(i + 2, i + 4), 16)); i += 3; continue; }
    const cp = s.codePointAt(i); out.push(...enc.encode(String.fromCodePoint(cp))); if (cp > 0xffff) i++;
  }
  return out;
}
// Texte des octets envoyés (UTF-8, comme le terminal du PC) ; les octets de commande sont omis, sauf le retour à la ligne.
function bytesText(codes, from, to) {
  const b = new Uint8Array(to - from); for (let i = from; i < to; i++) b[i - from] = codes[i];
  return new TextDecoder("utf-8").decode(b).replace(/[\u0000-\u0009\u000b-\u001f\u007f-\u009f\ufffd]/g, "");
}

// ---------------------------------------------------------------------------------------------------------
// Lecture de la trace
function parseTrace(text) {
  const lines = text.split("\n");
  let nR = 0, nM = 0, nC = 0, nD = 0;
  for (const l of lines) { const c = l.charCodeAt(0); if (c === 82) nR++; else if (c === 77) nM++; else if (c === 67) nC++; else if (c === 68) nD++; }
  const T = {
    n: 0, cycles: 0, img: new Uint32Array(RAM_BYTES / 4),
    R: { cyc: new Uint32Array(nR), kind: new Uint8Array(nR), pc: new Uint32Array(nR), inst: new Uint32Array(nR), rd: new Int8Array(nR), val: new Uint32Array(nR), cls: new Int8Array(nR) },
    W: { cyc: [], addr: [], data: [] }, Rd: { cyc: [], addr: [] }, C: { cyc: [], code: [] }, D: { cyc: [], pc: [] },
    P: { cyc: [], fpc: [], fe: [], ee: [], slots: [], rules: [] }, notes: [], spec: "", sail: "",
    prog: null, expect: null, source: "", regions: DEMO_REGIONS.concat(MMIO_REGIONS), labels: new Map(), mtvec: -1,
  };
  const own = [];
  const slot = (s) => { if (s === "-") return null; const [pc, inst, ep] = s.split(":"); return { pc: parseInt(pc, 16) >>> 0, inst: parseInt(inst, 16) >>> 0, ep: ep === undefined ? -1 : +ep }; };
  if (!lines[0] || !lines[0].startsWith("# aizelin-lab trace")) throw new Error("ce fichier n'est pas une trace d'Aizelin Lab");
  let i = 0;
  for (const l of lines) {
    if (l.startsWith("# note ")) { T.notes.push(l.slice(7)); continue; }
    if (l.startsWith("# spec ")) { T.spec = l.slice(7); continue; }
    if (l.startsWith("# sail ")) { T.sail = l.slice(7); continue; }
    // programme nu (scripts/lab-prog.py) : nom et description, sortie attendue, source, disposition, étiquettes
    if (l.startsWith("# programme ")) { const [name, desc] = l.slice(12).split("|"); T.prog = { name, desc: desc || "" }; continue; }
    if (l.startsWith("# attendu ")) { T.expect = unescapeBytes(l.slice(10)); continue; }
    if (l.startsWith("# source ")) { T.source = l.slice(9); continue; }
    if (l.startsWith("# region ")) {
      const m = l.slice(9).match(/^(\S+) (\S+) (\S+) (\S+) ([^|]*)\|?(.*)$/);
      if (m) own.push({ lo: parseInt(m[1], 16), hi: parseInt(m[2], 16), cls: m[3], mode: m[4] === "-" ? "" : m[4], name: m[5], detail: m[6] });
      T.regions = own.concat(MMIO_REGIONS); continue;
    }
    if (l.startsWith("# label ")) { const [a, name] = l.slice(8).split(" "); T.labels.set(parseInt(a, 16), name); continue; }
    if (!l || l[0] === "#") continue;
    const f = l.split(" ");
    switch (f[0]) {
      case "I": T.img[parseInt(f[1], 16) >>> 2] = parseInt(f[2], 16) >>> 0; break;
      case "R": {
        const R = T.R; R.cyc[i] = +f[1]; R.kind[i] = KINDS[f[2]]; R.pc[i] = parseInt(f[3], 16) >>> 0;
        R.inst[i] = parseInt(f[4], 16) >>> 0;
        if (f[5] === "-") R.rd[i] = -1; else { R.rd[i] = +f[5]; R.val[i] = parseInt(f[6], 16) >>> 0; }
        { const r = regionIn(T.regions, R.pc[i]); R.cls[i] = r ? CLASS_ORDER.indexOf(r.cls) : -1; }
        i++; break;
      }
      case "M":
        if (f[2] === "W") { T.W.cyc.push(+f[1]); T.W.addr.push(parseInt(f[3], 16) >>> 0); T.W.data.push(parseInt(f[4], 16) >>> 0); }
        else { T.Rd.cyc.push(+f[1]); T.Rd.addr.push(parseInt(f[3], 16) >>> 0); }
        break;
      case "C": T.C.cyc.push(+f[1]); T.C.code.push(+f[2]); break;
      case "D": T.D.cyc.push(+f[1]); T.D.pc.push(parseInt(f[2], 16) >>> 0); break;
      case "E": T.cycles = +f[1]; break;
      case "P":
        T.P.cyc.push(+f[1]); T.P.fpc.push(parseInt(f[2], 16) >>> 0); T.P.fe.push(+f[3]); T.P.ee.push(+f[4]);
        T.P.slots.push([slot(f[5]), slot(f[6]), slot(f[7]), slot(f[8])]);
        T.P.rules.push(f[9] === undefined ? -1 : parseInt(f[9], 16));
        break;
    }
  }
  T.n = i;
  // instantanés des registres tous les SNAP retraits, et événements du noyau (étape 4) : appels système des
  // processus (sw/user/sys.s : a7 = 1 send, 2 recv, autre yield ; endpoint a0, valeur a1), changements de
  // processus, accès refusés par la PMP.  La valeur rendue par recv est a1 quand le processus reprend.
  T.SNAP = 512; T.regSnaps = []; T.ev = [];
  const regs = new Uint32Array(32), pending = [null, null];
  let lastUser = -1;
  for (let k = 0; k <= T.n; k++) {
    if (k % T.SNAP === 0) T.regSnaps.push(regs.slice());
    if (k === T.n) break;
    const cls = T.R.cls[k];
    if (isUser(cls)) {
      const p = cls - 3;
      if (pending[p]) { pending[p].ret = regs[11]; pending[p] = null; }
      if (lastUser >= 0 && lastUser !== p) T.ev.push({ k: k + 1, type: "switch", from: lastUser, to: p });
      lastUser = p;
      if (T.R.inst[k] === 0x00000073) {
        const a7 = regs[17], e = { k: k + 1, proc: p, a0: regs[10], a1: regs[11], a7,
          type: a7 === 1 ? "send" : a7 === 2 ? "recv" : "yield" };
        T.ev.push(e); if (e.type === "recv") pending[p] = e;
      }
    }
    if (T.R.kind[k] >= 5) {
      const d = decode(T.R.inst[k], T.R.pc[k]);
      T.ev.push({ k: k + 1, type: "fault", proc: isUser(cls) ? cls - 3 : -1, pc: T.R.pc[k], st: T.R.kind[k] === 6,
        addr: (regs[d.rs1] + (d.imm | 0)) >>> 0 });
    }
    // programme nu : adresse du gestionnaire de trap, écrite par csrw mtvec, rs1 (csrrw x0, 0x305, rs1)
    if ((T.R.inst[k] & 0xfff07fff) === 0x30501073) T.mtvec = regs[(T.R.inst[k] >>> 15) & 31];
    if (T.R.rd[k] > 0) regs[T.R.rd[k]] = T.R.val[k];
  }
  T.evK = T.ev.map((e) => e.k);
  // instantanés de la RAM tous les MSNAP rangements (RAM seulement ; les écritures sont des mots entiers)
  T.MSNAP = 2048; T.memSnaps = [];
  const ram = new Uint32Array(T.img);
  for (let j = 0; j <= T.W.cyc.length; j++) {
    if (j % T.MSNAP === 0) T.memSnaps.push(ram.slice());
    if (j < T.W.cyc.length && T.W.addr[j] < RAM_BYTES) ram[T.W.addr[j] >>> 2] = T.W.data[j];
  }
  kernelSteps(T);
  return T;
}

// Étape 6 : chaque passage dans le noyau (du mode U au noyau compilé, puis retour en mode U) est confronté à
// l'énoncé du noyau compilé, Kernel.kernel_trap_ok.  L'action est décodée du contexte sauvé comme le fait
// Kernel.decode (a7 : 1 send, 2 recv, sinon calcul sans effet ; endpoint a0) ; le pas attendu est AbsKernel.step
// sur la vue abstraite Kernel.absOf (état local d'un processus = son a1 sauvé ; files des endpoints), avec les
// tables de domaines de l'image ; au retour, l'état lu dans la mémoire reconstruite doit être ce pas, le processus
// suivant (p + 1) mod np, et les contextes ne changer qu'en a1 et au pc sauvé de p, avancé de 4 (Kernel.ctxs_trap).
const K_CUR = 0x800, K_CBASE = 0x840, K_QBASE = 0xa00, K_TDOM = 0xa40, K_TSRC = 0xa50, K_TDST = 0xa60, K_CAP = 4, K_NE = 2;
function kernelView(ram) {
  const w = (a) => ram[a >>> 2], np = Math.min(w(K_CUR + 4), 8);
  const V = { cur: w(K_CUR), np, ctx: [], dom: [], q: [], qlen: [], src: [], dst: [] };
  for (let p = 0; p < np; p++) {
    const c = K_CBASE + 144 * p;
    V.ctx.push(Array.from({ length: 36 }, (_, i) => w(c + 4 * i)));
    V.dom.push(w(K_TDOM + 4 * p));
  }
  for (let e = 0; e < K_NE; e++) {
    const q = K_QBASE + 4 * (K_CAP + 1) * e, m = [];
    for (let i = 0; i < Math.min(w(q), K_CAP); i++) m.push(w(q + 4 + 4 * i));
    V.q.push(m); V.qlen.push(w(q)); V.src.push(w(K_TSRC + 4 * e)); V.dst.push(w(K_TDST + 4 * e));
  }
  return V;
}
function kDecode(V) {
  const p = V.cur, c = V.ctx[p] || [], sys = c[17], e = c[10] >>> 0;
  if (sys === 1 && e < K_NE) return { p, op: "Send", e };
  if (sys === 2 && e < K_NE) return { p, op: "Recv", e };
  return { p, op: "Compute" };
}
function absStep(V, a) {
  const loc = V.ctx.map((c) => c[11]), mb = V.q.map((m) => m.slice());
  let eff = "aucun effet";
  if (a.op === "Send") {
    if (V.src[a.e] !== V.dom[a.p]) eff = "refusé : l'endpoint n'accepte pas l'envoi depuis ce domaine";
    else if (mb[a.e].length >= K_CAP) eff = "file pleine, rien n'est ajouté";
    else { mb[a.e].push(loc[a.p]); eff = `${charRepr(loc[a.p])} ajouté à la file ${a.e}`; }
  } else if (a.op === "Recv") {
    if (V.dst[a.e] !== V.dom[a.p]) eff = "refusé : l'endpoint ne délivre pas à ce domaine";
    else if (!mb[a.e].length) eff = "file vide, rien n'est reçu";
    else { loc[a.p] = mb[a.e].shift(); eff = `${charRepr(loc[a.p])} retiré de la file ${a.e} vers a1`; }
  }
  return { loc, mb, eff };
}
function kernelSteps(T) {
  T.ks = []; let user = -1;
  for (let j = 0; j < T.n; j++) {
    const c = T.R.cls[j];
    if (isUser(c)) { user = j; continue; }
    if (c !== 2 || user < 0) continue;
    let out = j + 1; while (out < T.n && !isUser(T.R.cls[out])) out++;
    const B = kernelView(memAt(T, T.R.cyc[j - 1])), act = kDecode(B), X = absStep(B, act);
    const ps = { kIn: j + 1, kOut: out < T.n ? out + 1 : -1, act, eff: X.eff, proc: B.cur };
    // entrée (KernelMT2.trap_entry_RT) : le contexte du processus courant contient ses registres au moment du
    // trap (x1..x31, mots 1 à 31) et l'adresse de l'instruction qui l'a pris (mepc, mot 32)
    const regs = regsAt(T, user + 1), cx = B.ctx[B.cur] || [], errs = [];
    for (let i = 1; i < 32; i++) if (cx[i] !== regs[i]) errs.push(`registre x${i} sauvé à l'entrée`);
    if (cx[32] !== T.R.pc[user]) errs.push("mepc sauvé à l'entrée");
    user = -1;
    if (out < T.n) {
      const A = kernelView(memAt(T, T.R.cyc[out]));
      if (A.cur !== (B.cur + 1) % B.np) errs.push(`processus suivant ${A.cur} au lieu de ${(B.cur + 1) % B.np}`);
      for (let p = 0; p < B.np; p++) {
        if (A.ctx[p][11] !== X.loc[p]) errs.push(`a1 sauvé du processus ${p}`);
        for (let i = 0; i < 36; i++) {
          if (i === 11) continue;
          const want = p === B.cur && i === 32 ? (B.ctx[p][i] + 4) >>> 0 : B.ctx[p][i];
          if (A.ctx[p][i] !== want) errs.push(i === 32 ? `pc sauvé du processus ${p}` : `mot ${i} du contexte ${p}`);
        }
      }
      for (let e = 0; e < K_NE; e++)
        if (A.qlen[e] !== X.mb[e].length || A.q[e].some((v, i) => v !== X.mb[e][i])) errs.push(`file ${e}`);
      ps.errs = errs; ps.ok = errs.length === 0;
    }
    T.ks.push(ps);
  }
  T.ksK = T.ks.map((ps) => ps.kIn);
  for (const e of T.ev) if (e.type !== "switch") { const i = lowerBound(T.ksK, e.k); if (i < T.ks.length) e.ks = T.ks[i]; }
}

// Plus petit indice i tel que arr[i] > t (arr croissant) ; arr.length si aucun.
function upperBound(arr, t) { let lo = 0, hi = arr.length; while (lo < hi) { const m = (lo + hi) >> 1; if (arr[m] <= t) lo = m + 1; else hi = m; } return lo; }
// Plus petit indice i tel que arr[i] >= t.
function lowerBound(arr, t) { let lo = 0, hi = arr.length; while (lo < hi) { const m = (lo + hi) >> 1; if (arr[m] < t) lo = m + 1; else hi = m; } return lo; }
// Position (nombre de retraits) atteinte au cycle t : nombre de retraits de cycle <= t.
function posAtCycle(T, t) { return upperBound(T.R.cyc, t); }
function timeOf(T, k) { return k === 0 ? 0 : T.R.cyc[k - 1]; }

function regsAt(T, k) {
  const s = Math.floor(k / T.SNAP), regs = T.regSnaps[s].slice();
  for (let j = s * T.SNAP; j < k; j++) if (T.R.rd[j] > 0) regs[T.R.rd[j]] = T.R.val[j];
  return regs;
}
function memAt(T, t) {
  const j = upperBound(T.W.cyc, t), s = Math.floor(j / T.MSNAP), ram = T.memSnaps[s].slice();
  for (let q = s * T.MSNAP; q < j; q++) if (T.W.addr[q] < RAM_BYTES) ram[T.W.addr[q] >>> 2] = T.W.data[q];
  return ram;
}

// ---------------------------------------------------------------------------------------------------------
// Interface
const $ = (id) => document.getElementById(id);
const S = { T: null, k: 0, cyc: null, playing: false, rate: 40, acc: 0, last: 0, bp: null, name: "", U: null, uname: "", div: -1,
  beginner: true };
try { S.beginner = localStorage.getItem("aizelin-lecture") !== "expert"; } catch (e) { /* stockage indisponible : débutant */ }

// Mode débutant : où se trouve une adresse, dit en mots (lieu en mémoire, n° d'instruction, fonction), et contexte
// pour plain() de rv32.js.
function labelAt(T, a) { return T.labels.get(a) || ""; }
function labelIn(T, a) { let best = -1, name = ""; for (const [x, n] of T.labels) if (x <= a && x > best) { best = x; name = n; } return name; }
function placeOf(T, a) {
  if (a === 0x1001200c) return "le port de sortie";
  const r = regionOf(a);
  if (!r) return `l'adresse ${dec(a)}, hors de la mémoire`;
  if (CLASS_ORDER.includes(r.cls)) {
    const n = ((a - r.lo) >>> 2) + 1, f = labelIn(T, a);
    return `l'instruction n° ${n} ${T.prog ? "du programme" : `de « ${r.name} »`}${f ? ` (fonction ${f})` : ""}`;
  }
  if (/pile/.test(r.name)) return `${r.name.replace(/^pile/, "la pile")}, ${dec(r.hi - a)} octets sous son sommet`;
  if (r.cls === "mmio") return `le périphérique « ${r.name} »`;
  return `« ${r.name} », octet n° ${dec(a - r.lo)}`;
}
function plainCtx(T) { return { label: (a) => labelAt(T, a), place: (a) => placeOf(T, a) }; }
function setReading(beginner) {
  S.beginner = beginner;
  try { localStorage.setItem("aizelin-lecture", beginner ? "debutant" : "expert"); } catch (e) { /* sans effet */ }
  document.querySelectorAll("#lecture button").forEach((b) => b.setAttribute("aria-pressed", (b.dataset.lv === "deb") === beginner));
  render();
  if (typeof V3 !== "undefined") V3.refresh();
}

function load(text, name) {
  let T;
  try { T = parseTrace(text); } catch (e) { setStatus("Lecture impossible : " + e.message); return; }
  S.T = T; S.name = name; S.k = 0; S.playing = false;
  REGIONS = T.regions;
  if (S.U) S.div = firstDivergence(T, S.U);
  $("app").classList.remove("empty");
  $("scrub").max = T.n; $("scrub").value = 0;
  $("tracename").textContent = name;
  $("note").textContent = (T.prog ? `Programme « ${T.prog.name} » : ${T.prog.desc} ` : "") + (T.notes.length ? "Attention : " + T.notes.join(" ") : "");
  $("note").hidden = !T.notes.length && !T.prog;
  // légende de la frise : classes de code de la trace (image vérifiée, ou programme nu)
  if (!S.legend) S.legend = $("legend-cls").innerHTML;
  $("legend-cls").innerHTML = T.prog ? `<span><span class="dot c-prog"></span>programme ${escapeHtml(T.prog.name)} (mode M, sans noyau)</span>` : S.legend;
  // concordance avec la spécification extraite (# spec) et, pour un programme écrit dans la page, avec Sail (# sail)
  $("spec").textContent = [T.spec, T.sail].filter(Boolean).join(" ");
  $("spec").hidden = !T.spec && !T.sail;
  const sel = $("tracesel"); if ([...sel.options].some((o) => o.value === name)) sel.value = name; else sel.selectedIndex = -1;
  $("stats").textContent = `${T.n.toLocaleString("fr-FR")} instructions retirées · ${T.cycles.toLocaleString("fr-FR")} cycles · ` +
    `${T.C.cyc.length} caractères · ${T.D.cyc.length.toLocaleString("fr-FR")} instructions de mauvais chemin écartées · ` +
    `${(T.cycles && T.n ? (T.cycles / T.n) : 0).toFixed(2).replace(".", ",")} cycles par instruction en moyenne`;
  drawTimeline(); renderMeasures(T); render();
  if (typeof V3 !== "undefined") V3.onLoad();
  setStatus("");
}

// ---------------------------------------------------------------------------------------------------------
// Mesures (indépendantes de la position) : écarts entre retraits, caractères.
function renderMeasures(T) {
  const fr = (x) => x.toLocaleString("fr-FR");
  if (T.n < 2) { $("meas-stats").innerHTML = ""; $("meas-chart").innerHTML = ""; $("meas-table").innerHTML = ""; return; }
  const hist = new Map(); let mx = 0, mxAt = 0;
  for (let j = 1; j < T.n; j++) { const d = T.R.cyc[j] - T.R.cyc[j - 1]; hist.set(d, (hist.get(d) || 0) + 1); if (d > mx) { mx = d; mxAt = T.R.cyc[j]; } }
  const ci = []; for (let i = 1; i < T.C.cyc.length; i++) ci.push(T.C.cyc[i] - T.C.cyc[i - 1]);
  const cpi = (T.R.cyc[T.n - 1] - T.R.cyc[0]) / (T.n - 1);
  const tile = (v, l) => `<div class="mtile"><span class="mv">${v}</span><span class="ml">${l}</span></div>`;
  $("meas-stats").innerHTML =
    tile("cycle " + fr(T.R.cyc[0]), "premier retrait (après le chargement du programme)") +
    tile(fr(mx - 1) + " cycles", `au plus sans retrait ensuite (au cycle ${fr(mxAt)})`) +
    tile(cpi.toFixed(2).replace(".", ","), "cycles par instruction après le premier retrait") +
    (T.C.cyc.length ? tile("cycle " + fr(T.C.cyc[0]), "premier caractère émis") : "") +
    (ci.length ? tile(fr(Math.min(...ci)) + (Math.max(...ci) !== Math.min(...ci) ? "–" + fr(Math.max(...ci)) : "") + " cycles", "entre deux caractères ensuite") : "");
  // histogramme : une barre par écart d de 1 à mx, mêmes unités sur tout l'axe
  const W = 480, H = 210, ml = 48, mr = 8, mt = 10, mb = 34, pw = W - ml - mr, ph = H - mt - mb;
  let ymax = 0; hist.forEach((c) => { if (c > ymax) ymax = c; });
  const step = Math.pow(10, Math.floor(Math.log10(ymax))), nice = Math.ceil(ymax / step) * step;
  const colw = pw / mx, bw = Math.max(2, colw - 2), y = (c) => mt + ph - (c / nice) * ph;
  let s = "";
  for (let g = 0; g <= 4; g++) {
    const v = nice * g / 4, yy = y(v);
    s += `<line x1="${ml}" x2="${W - mr}" y1="${yy}" y2="${yy}" class="grid"/>` +
      `<text x="${ml - 6}" y="${yy + 4}" class="tick" text-anchor="end">${fr(Math.round(v))}</text>`;
  }
  for (let d = 1; d <= mx; d++) {
    const c = hist.get(d) || 0, x = ml + (d - 1) * colw + (colw - bw) / 2, top = y(c), h = mt + ph - top, r = Math.min(4, bw / 2, h);
    if (c > 0) s += `<path class="bar" d="M${x},${mt + ph} V${top + r} Q${x},${top} ${x + r},${top} H${x + bw - r} Q${x + bw},${top} ${x + bw},${top + r} V${mt + ph} Z"/>`;
    s += `<rect class="hit" x="${ml + (d - 1) * colw}" y="${mt}" width="${colw}" height="${ph}" data-d="${d}" data-c="${c}"/>`;
    s += `<text x="${ml + (d - 0.5) * colw}" y="${H - mb + 16}" class="tick" text-anchor="middle">${d}</text>`;
  }
  s += `<line x1="${ml}" x2="${W - mr}" y1="${mt + ph}" y2="${mt + ph}" class="axis"/>` +
    `<text x="${ml + pw / 2}" y="${H - 4}" class="tick" text-anchor="middle">écart entre deux retraits (cycles)</text>`;
  const svg = $("meas-chart"); svg.innerHTML = s;
  const tip = $("meas-tip"), total = T.n - 1;
  svg.onmousemove = (e) => {
    const t = e.target.closest(".hit"); if (!t) { tip.hidden = true; return; }
    const d = +t.dataset.d, c = +t.dataset.c, box = svg.getBoundingClientRect(), wrap = svg.parentElement.getBoundingClientRect();
    tip.innerHTML = `<b>${d} cycle${d > 1 ? "s" : ""}</b> : ${fr(c)} retraits (${(100 * c / total).toFixed(1).replace(".", ",")} %)`;
    tip.hidden = false;
    tip.style.left = Math.min(e.clientX - wrap.left + 12, wrap.width - 180) + "px"; tip.style.top = (e.clientY - wrap.top - 34) + "px";
  };
  svg.onmouseleave = () => { tip.hidden = true; };
  let tb = "<tr><th>écart (cycles)</th><th>retraits</th><th>part</th></tr>";
  for (let d = 1; d <= mx; d++) { const c = hist.get(d) || 0; tb += `<tr><td>${d}</td><td>${fr(c)}</td><td>${(100 * c / total).toFixed(1).replace(".", ",")} %</td></tr>`; }
  $("meas-table").innerHTML = tb;
}
function setStatus(s) { $("status").textContent = s; $("status").hidden = !s; }

function seek(k) {
  const T = S.T; if (!T) return;
  S.cyc = null; S.k = Math.max(0, Math.min(T.n, k)); render();
}
// Pas d'un cycle (vue du pipeline) : la position suit, c'est le nombre d'instructions retirées jusqu'à ce cycle.
function seekCycle(c) {
  const T = S.T; if (!T) return;
  S.cyc = Math.max(0, Math.min(T.cycles, c)); S.k = posAtCycle(T, S.cyc); render();
}
function stop() { S.playing = false; $("play").textContent = "▶"; $("play").setAttribute("aria-label", "Lecture"); }

function findForward(pred) {
  const T = S.T; for (let j = S.k; j < T.n; j++) if (pred(j)) return j + 1; return null;
}
function findBackward(pred) {
  const T = S.T; for (let j = S.k - 2; j >= 0; j--) if (pred(j)) return j + 1; return null;
}
// Position du retrait du rangement qui émet le i-ième caractère : premier retrait au cycle de l'écriture ou après.
function charPos(T, i) { return Math.min(T.n, lowerBound(T.R.cyc, T.C.cyc[i]) + 1); }
function nextChar(dir) {
  const T = S.T, visible = upperBound(T.C.cyc, timeOf(T, S.k));
  if (dir > 0) { if (visible < T.C.cyc.length) seek(charPos(T, visible)); }
  else seek(visible >= 2 ? charPos(T, visible - 2) : 0);
}
// Entrée de trap : trap_entry (0x100) dans l'image vérifiée, l'adresse écrite dans mtvec pour un programme nu.
function nextTrap() { const T = S.T, at = T.prog ? T.mtvec : 0x100; const r = findForward((j) => T.R.pc[j] === at); if (r !== null) seek(r); }
function nextProcess() {
  const T = S.T; let cur = -1;
  for (let j = S.k - 1; j >= 0; j--) if (isUser(T.R.cls[j])) { cur = T.R.cls[j]; break; }
  const r = findForward((j) => isUser(T.R.cls[j]) && T.R.cls[j] !== cur); if (r !== null) seek(r);
}

function step(n) {
  const T = S.T; if (!T) return;
  let k = S.k;
  for (let i = 0; i < n && k < T.n; i++) {
    k++;
    if (S.bp !== null && T.R.pc[k - 1] === S.bp) { S.k = k; stop(); render(); setStatus(`Point d'arrêt atteint : pc = 0x${hex(S.bp)}.`); return; }
  }
  S.cyc = null; S.k = k; if (k >= T.n) stop(); render();
}

function tick(ts) {
  if (S.playing) {
    const dt = S.last ? (ts - S.last) / 1000 : 0; S.acc += dt * S.rate;
    const n = Math.floor(S.acc); S.acc -= n; if (n > 0) step(n);
  }
  S.last = ts; requestAnimationFrame(tick);
}

// ---------------------------------------------------------------------------------------------------------
// Rendu
function chip(r) { return r ? `<span class="chip c-${r.cls}">${r.name}</span>` : `<span class="chip">hors image</span>`; }

function render() {
  const T = S.T; if (!T) return;
  const k = S.k;
  $("scrub").value = k;
  $("pos").textContent = `${k.toLocaleString("fr-FR")} / ${T.n.toLocaleString("fr-FR")}`;
  const t = S.cyc !== null ? S.cyc : timeOf(T, k);
  $("cycle").textContent = t.toLocaleString("fr-FR");
  const regsNow = regsAt(T, k), regsBefore = k > 0 ? regsAt(T, k - 1) : regsNow;
  renderCurrent(T, k, regsBefore);
  renderRegs(T, k, regsNow);
  renderPipe(T, t);
  renderOutput(T, t);
  renderHistory(T, k);
  const ram = memAt(T, t);
  renderKernel(T, k, ram);
  renderMemory(T, k, t, ram);
  renderCursor(T, k);
  renderCompare(T, k);
  if (typeof V3 !== "undefined") V3.render();
}

// Comparateur : la seconde trace est rejouée au même nombre d'instructions retirées ; la première divergence
// est le premier retrait dont l'adresse, l'instruction ou l'écriture de registre diffère.
function firstDivergence(A, B) {
  const n = Math.min(A.n, B.n);
  for (let j = 0; j < n; j++)
    if (A.R.pc[j] !== B.R.pc[j] || A.R.inst[j] !== B.R.inst[j] || A.R.rd[j] !== B.R.rd[j] || A.R.val[j] !== B.R.val[j] || A.R.kind[j] !== B.R.kind[j]) return j;
  return A.n === B.n ? -1 : n;
}
function cmpLine(T, j, other) {
  if (j < 0 || j >= T.n) return `<span class="muted">—</span>`;
  const d = decode(T.R.inst[j], T.R.pc[j]), r = regionOf(T.R.pc[j]);
  const eff = T.R.rd[j] > 0 ? `${ABI[T.R.rd[j]]} ← ${hex(T.R.val[j])}` : T.R.kind[j] >= 5 ? "refusé par la PMP" : T.R.kind[j] === 4 ? "rangement" : "";
  const diff = other && j < other.n && (other.R.pc[j] !== T.R.pc[j] || other.R.inst[j] !== T.R.inst[j] || other.R.rd[j] !== T.R.rd[j] || other.R.val[j] !== T.R.val[j] || other.R.kind[j] !== T.R.kind[j]);
  return `<span class="${diff ? "cdiff" : ""}"><span class="dot c-${r ? r.cls : "none"}"></span><span class="hpc">${hex(T.R.pc[j], 4)}</span> <code>${escapeHtml(d.text)}</code> <span class="heff">${eff}</span></span>`;
}
function renderCompare(T, k) {
  const U = S.U;
  if (!U) { $("cmp-sum").textContent = "Choisissez une seconde trace : les deux exécutions sont rejouées au même nombre d'instructions retirées."; $("cmp-rows").innerHTML = ""; $("cmpgo").disabled = true; return; }
  const d = S.div;
  $("cmpgo").disabled = d < 0;
  $("cmp-sum").innerHTML = d < 0 ? `Aucune divergence : les deux traces retirent les mêmes ${T.n.toLocaleString("fr-FR")} instructions.` :
    `Première divergence à l'instruction n° ${(d + 1).toLocaleString("fr-FR")} (cycle ${T.R.cyc[Math.min(d, T.n - 1)].toLocaleString("fr-FR")} ici, ${U.R.cyc[Math.min(d, U.n - 1)].toLocaleString("fr-FR")} dans « ${escapeHtml(S.uname)} »). ` +
    `Sorties : ${T.C.cyc.length} caractère${T.C.cyc.length > 1 ? "s" : ""} ici, ${U.C.cyc.length} dans la seconde ; refus de la PMP : ${T.ev.filter((e) => e.type === "fault").length} ici, ${U.ev.filter((e) => e.type === "fault").length} dans la seconde.`;
  let h = `<div class="crow chead"><span>n°</span><span>cette trace</span><span>${escapeHtml(S.uname)}</span></div>`;
  for (let j = Math.max(0, k - 4); j < k + 1 && j < Math.max(T.n, U.n); j++)
    h += `<div class="crow${j === k - 1 ? " now" : ""}"><span class="ek">${(j + 1).toLocaleString("fr-FR")}</span>${cmpLine(T, j, U)}${cmpLine(U, j, T)}</div>`;
  $("cmp-rows").innerHTML = h;
}
function loadCompare(path) {
  if (!path) { S.U = null; S.div = -1; render(); return; }
  setStatus("Chargement de " + path + "…");
  fetch(path).then((r) => { if (!r.ok) throw new Error(); return r.text(); }).then((t) => {
    S.U = parseTrace(t); S.uname = path; S.div = firstDivergence(S.T, S.U); setStatus(""); render();
  }).catch(() => setStatus("Impossible de lire " + path + "."));
}

function renderCurrent(T, k, regsBefore) {
  if (k === 0) {
    $("cur-asm").textContent = "—"; $("cur-pc").textContent = "—"; $("cur-word").textContent = "";
    $("cur-where").innerHTML = ""; $("cur-kind").textContent = "";
    $("cur-explain").textContent = "Avant la première instruction : le processeur charge d'abord le programme dans sa mémoire d'instructions (pgmInit, environ 4 100 cycles), puis exécute " +
      (T.prog ? `le programme ${T.prog.name}` : "boot.s") + " depuis l'adresse 0.";
    $("cur-effect").textContent = ""; $("cur-proof").innerHTML = ""; highlightPath(null); return;
  }
  const j = k - 1, pc = T.R.pc[j], w = T.R.inst[j], d = decode(w, pc), r = regionOf(pc);
  // débutant : la phrase en français en grand, l'assembleur dessous ; le lieu au lieu de l'adresse
  $("cur-asm").textContent = S.beginner ? plain(d, null, plainCtx(T)) : d.text;
  $("cur-asm").classList.toggle("plain", S.beginner);
  $("cur-pc").textContent = S.beginner ? placeOf(T, pc) : "0x" + hex(pc);
  $("cur-word").textContent = S.beginner ? d.text : "0x" + hex(w);
  $("cur-pcl").textContent = S.beginner ? "où" : "pc"; $("cur-wordl").textContent = S.beginner ? "en assembleur" : "mot";
  $("cur-where").innerHTML = chip(r) + (r && r.mode ? ` <span class="chip mode">mode ${r.mode}</span>` : "") +
    (r ? ` <span class="muted">${r.detail}</span>` : "");
  $("cur-kind").textContent = "Retrait : " + KIND_LABEL[T.R.kind[j]] + ` · cycle ${T.R.cyc[j].toLocaleString("fr-FR")}` +
    (j > 0 ? ` · ${T.R.cyc[j] - T.R.cyc[j - 1]} cycle(s) après la précédente` : "");
  $("cur-explain").textContent = S.beginner ? plain(d, regsBefore, plainCtx(T)).replace(/^./, (c) => c.toUpperCase()) + "." : explain(d, regsBefore);
  let eff = "";
  if (T.R.rd[j] > 0) eff = S.beginner ? `${ABI[T.R.rd[j]]} (${regRole(T.R.rd[j])}) reçoit ${dec(T.R.val[j])}` : `${ABI[T.R.rd[j]]} ← 0x${hex(T.R.val[j])} (${T.R.val[j] | 0})`;
  if (T.R.kind[j] === 4 || d.cls === "store") {
    const a = (regsBefore[d.rs1] + d.imm) >>> 0;
    eff = S.beginner ? (a === 0x1001200c ? `le port de sortie reçoit « ${printable((regsBefore[d.rs2] >>> 16) & 0xff)} »` : `${placeOf(T, a)} reçoit ${dec(regsBefore[d.rs2])}`) :
      `mémoire[0x${hex(a)}] ← 0x${hex(regsBefore[d.rs2])}` + (a === 0x1001200c ? `, caractère « ${printable((regsBefore[d.rs2] >>> 16) & 0xff)} » sur le port de sortie` : "");
  }
  if (T.R.kind[j] >= 5) eff = "accès refusé par la PMP : trap, le noyau reprend la main";
  $("cur-effect").textContent = eff;
  // Étape 6 : les énoncés Rocq qui couvrent ce retrait (tout retrait, son code, puis son événement), avec leurs limites.
  const user = r && r.mode === "U", st = [];
  st.push(T.prog ? `Tout retrait est un pas de la machine de la spécification privilégiée (<code>KamiPrivEnd.p4mm_priv_sound</code>) : ce théorème du processeur vaut pour tout programme. Les théorèmes du système (<code>KHw.hw_system</code>, noyau, isolation, sortie) portent sur l'image vérifiée, pas sur ce programme.` :
    `Tout retrait est un pas de la machine de la spécification privilégiée (<code>KamiPrivEnd.p4mm_priv_sound</code>), qui garde l'invariant du système (<code>KHw.hw_system</code>).`);
  st.push(ruleText(T.R.kind[j]));
  if (r && r.proof) st.push(`Code : <code>${r.proof}</code>.`);
  if (d.cls === "csr") st.push(`Accès à une CSR : le matériel suit les classes de CSR de la spécification (<code>KamiCsr.read_model</code>).`);
  if (w === 0x30200073 && !T.prog) st.push(`<code>mret</code> : <code>KernelMT.MT_mret</code>.`);
  if (w === 0x00000073 && user) st.push(`<code>ecall</code> du mode U : le programme s'arrête à l'un de ses quatre <code>ecall</code>, registres et mémoire attendus (<code>KernelUSysR.user_UTR</code>) ; le noyau fait ensuite le pas <code>AbsKernel.step</code> de l'action décodée (<code>Kernel.kernel_trap_ok</code>), contrôlé sur cette trace dans la carte « Noyau ».`);
  if (eff.includes("0x1001200c") && T.prog) st.push(`Écriture sur le port de sortie : <code>system.v</code> met l'ampoule au bit 23 et fait avancer le compteur des LED ; sur la carte, l'octet part sur la liaison série.`);
  else if (eff.includes("0x1001200c")) st.push(`Écriture sur le port de sortie : toute trace n'y écrit qu'un préfixe du message répété (<code>KHwOut.hw_output</code>, C6), et toute trace se prolonge en une trace qui en écrit autant qu'on veut (<code>KHwProg.hw_output_progress</code>).`);
  else if (user && d.cls === "store" && T.R.kind[j] < 5) st.push(`Rangement du mode U : la PMP le confine à la pile du processus (<code>KernelUSys.user_store_confined</code>) ; aucune exécution n'écrit dans la RAM de l'autre processus (<code>KHwIso.hw_system_iso</code>).`);
  if (user && d.cls === "load" && T.R.kind[j] < 5) st.push(`Chargement du mode U : la PMP le confine aux régions du processus (<code>KernelUSys.user_load_confined</code>).`);
  if (T.R.kind[j] >= 5) st.push(`Refus de la PMP : <code>KernelUSys.user_store_confined</code>, <code>user_load_confined</code> ; la RAM de l'autre processus reste intacte (<code>KHwIso.hw_system_iso</code>).`);
  $("cur-proof").innerHTML = linkProofs(st.join(" ")) + ` <span class="muted">Ces énoncés valent pour toute exécution du modèle, sous les hypothèses de <a href="${REPO}docs/tcb.md" target="_blank" rel="noopener"><code>docs/tcb.md</code></a> ; ils ne certifient pas cette trace en particulier.</span>`;
  highlightPath(d, T.R.kind[j]);
}

function printable(c) { return c === 10 ? "\\n" : c < 32 || c > 126 ? "·" : String.fromCharCode(c); }

function renderRegs(T, k, regs) {
  const last = k > 0 ? T.R.rd[k - 1] : -1;
  let h = "";
  for (let i = 0; i < 32; i++) {
    h += S.beginner ? `<div class="reg${i === last ? " hot" : ""}" title="x${i}, 0x${hex(regs[i])}"><span class="rn">${ABI[i]}<small>${regRole(i)}</small></span><span class="rv">${dec(regs[i])}${valHint(regs[i]) ? `<small>${valHint(regs[i])}</small>` : ""}</span></div>` :
      `<div class="reg${i === last ? " hot" : ""}"><span class="rn">x${i}<small>${ABI[i]}</small></span><span class="rv">${hex(regs[i])}</span></div>`;
  }
  $("regs").innerHTML = h;
}

function renderOutput(T, t) {
  const n = upperBound(T.C.cyc, t);
  const el = $("out-text");
  el.textContent = bytesText(T.C.code, 0, n); const cur = document.createElement("span"); cur.className = "caret"; el.appendChild(cur);
  // image vérifiée : préfixe du message répété ; programme nu : préfixe de la sortie attendue de son en-tête
  let ok = true;
  if (T.expect) { for (let i = 0; i < n; i++) if (T.C.code[i] !== T.expect[i]) { ok = false; break; } }
  else for (let i = 0; i < n; i++) if (T.C.code[i] !== MSG.charCodeAt(i % MSG.length)) { ok = false; break; }
  const what = T.expect ? "préfixe de la sortie attendue du programme" : "préfixe du message répété « Hello from CompCert\\n »";
  // programme écrit dans la page (scripts/lab-serve.py) : pas de sortie attendue, rien à comparer
  if (T.prog && !T.expect) { $("out-check").textContent = n === 0 ? "Aucun octet encore." : `${n} octet${n > 1 ? "s" : ""} envoyé${n > 1 ? "s" : ""} (programme sans sortie attendue : rien à comparer).`; el.scrollTop = el.scrollHeight; return; }
  $("out-check").innerHTML = n === 0 ? "Aucun octet encore." :
    (ok ? `<span class="good">✓</span> ${n} octet${n > 1 ? "s" : ""}, ${what} (contrôle de l'exécution affichée, pas une preuve)` :
      `<span class="bad">✗</span> la sortie s'écarte de l'attendu`);
  el.scrollTop = el.scrollHeight;
}

function renderHistory(T, k) {
  const from = Math.max(0, k - 14);
  let h = "";
  for (let j = from; j < k; j++) {
    const d = decode(T.R.inst[j], T.R.pc[j]), r = regionOf(T.R.pc[j]);
    const eff = T.R.rd[j] > 0 ? `${ABI[T.R.rd[j]]} ← ${S.beginner ? dec(T.R.val[j]) : hex(T.R.val[j])}` : T.R.kind[j] === 4 ? "rangement" : T.R.kind[j] >= 5 ? "faute PMP" : "";
    const where = S.beginner && r && CLASS_ORDER.includes(r.cls) ? `n° ${((T.R.pc[j] - r.lo) >>> 2) + 1}` : hex(T.R.pc[j], 4);
    h += `<li data-k="${j + 1}" class="${j === k - 1 ? "now" : ""}"><span class="dot c-${r ? r.cls : "none"}"></span>` +
      `<span class="hpc">${where}</span><span class="hasm">${escapeHtml(S.beginner ? plain(d, null, plainCtx(T)) : d.text)}</span><span class="heff">${eff}</span></li>`;
  }
  $("hist").innerHTML = h || `<li class="muted">Aucune instruction retirée.</li>`;
}
function escapeHtml(s) { return s.replace(/&/g, "&amp;").replace(/</g, "&lt;"); }

// Contenu des étages au cycle t (lignes P de la trace) ; une instruction dont l'époque diffère de celle de
// l'étage qui la consommera est sur un mauvais chemin et sera écartée (wrongEpoch, ou au décodage).
const STAGES = [
  ["f2d", "lue, attend le décodage", "fe"], ["d2e", "décodée, attend l'exécution", "ee"],
  ["e2w", "exécutée, attend l'écriture ou la mémoire", "ee"], ["attente", "en attente de la mémoire", null]];
function renderPipe(T, t) {
  const P = T.P;
  if (!P.cyc.length) {
    $("pipe-body").innerHTML = `<p class="muted small">Cette trace n'enregistre pas le pipeline (variables PIPEFROM et PIPELEN de <code>scripts/lab-trace.sh</code>).</p>`;
    $("pipe-win").textContent = ""; return;
  }
  const a = P.cyc[0], b = P.cyc[P.cyc.length - 1];
  $("pipe-win").textContent = `fenêtre enregistrée : cycles ${a.toLocaleString("fr-FR")} à ${b.toLocaleString("fr-FR")}`;
  $("pipe-cyc").textContent = t.toLocaleString("fr-FR");
  const i = t - a;
  if (i < 0 || i >= P.cyc.length || P.cyc[i] !== t) {
    $("pipe-body").innerHTML = `<p class="muted small">Pas d'enregistrement du pipeline au cycle ${t.toLocaleString("fr-FR")}.</p>`;
    $("cprev").disabled = $("cnext").disabled = true; return;
  }
  $("cprev").disabled = $("cnext").disabled = false;
  let h = `<div class="stage"><span class="sname">lecture</span><span class="spc">${hex(P.fpc[i], 4)}</span><span class="sasm muted">adresse de la prochaine lecture (époque ${P.fe[i]})</span><span></span></div>`;
  for (let s = 0; s < 4; s++) {
    const e = P.slots[i][s], [name, role, epk] = STAGES[s];
    if (!e) { h += `<div class="stage empty"><span class="sname">${name}</span><span class="spc">—</span><span class="sasm muted">vide</span><span></span></div>`; continue; }
    const d = decode(e.inst, e.pc), r = regionOf(e.pc);
    const wrong = epk && e.ep !== (epk === "fe" ? P.fe[i] : P.ee[i]);
    h += `<div class="stage${wrong ? " wrong" : ""}" title="${role}"><span class="sname">${name}</span><span class="spc"><span class="dot c-${r ? r.cls : "none"}"></span>${hex(e.pc, 4)}</span>` +
      `<span class="sasm">${escapeHtml(d.text)}</span><span class="stag">${wrong ? "mauvais chemin" : ""}</span></div>`;
  }
  h += renderRules(T, i, t);
  $("pipe-body").innerHTML = h;
}

// Règles de p4mm qui tirent au cycle (masque des lignes P, ordre de verif/lab/tb_lab.v), et la règle de la
// spécification proc qui simule chacune (KamiPipeRelD.specRule, PipeRS_table) ; null : pas vide de proc.
const RULES = [
  ["instFetchRq", "demande la lecture de l'instruction suivante", null],
  ["instFetchRs", "reçoit l'instruction lue et la passe au décodage", null],
  ["instFetchRsIgnore", "jette une instruction lue sur un mauvais chemin", null],
  ["modifyPc", "corrige l'adresse de lecture (saut, branchement, trap)", null],
  ["pgmInitRq", "chargement du programme : demande d'un mot", null],
  ["pgmInitRqEnd", "chargement du programme : fin des demandes", null],
  ["pgmInitRs", "chargement du programme : écrit un mot dans la mémoire d'instructions", null],
  ["pgmInitRsEnd", "chargement du programme : fin", null],
  ["decodeLd", "décode un chargement", null], ["decodeNm", "décode une instruction sans accès mémoire", null],
  ["decodeSt", "décode un rangement", null],
  ["execBypass", "exécute avec une valeur prise en court-circuit", null], ["execNm", "exécute (étage m12)", null],
  ["reqLd", "envoie la requête de chargement à la mémoire", null], ["reqSt", "envoie la requête de rangement à la mémoire", null],
  ["reqLdF", "chargement refusé par la PMP : trap", "execLdF"], ["reqStF", "rangement refusé par la PMP : trap", "execStF"],
  ["repLd", "reçoit la réponse du chargement, écrit le registre", null], ["repLdZ", "reçoit la réponse d'un chargement vers x0", null],
  ["repSt", "reçoit l'acquittement du rangement", null],
  ["wbNm", "retire l'instruction, écrit le registre", "execNm"], ["wbNmZ", "retire l'instruction (rd = x0)", "execNmZ"],
  ["wrongEpoch", "écarte une instruction d'un mauvais chemin", null],
  ["irqSample", "échantillonne le fil d'interruption du timer", "irqSample"]];
function renderRules(T, i, t) {
  const m = T.P.rules[i];
  if (m === undefined || m < 0) return "";
  let h = "";
  for (let b = 0; b < RULES.length; b++) if (m >> b & 1) {
    const [name, what, spec] = RULES[b];
    h += `<li class="${spec ? "rspec" : ""}"><code>${name}</code><span>${what}</span><span class="rmap">${spec ? `→ <code>${spec}</code> de <code>proc</code>` : "pas vide de <code>proc</code>"}</span></li>`;
  }
  const mem = lowerBound(T.W.cyc, t) < T.W.cyc.length && T.W.cyc[lowerBound(T.W.cyc, t)] === t ||
              lowerBound(T.Rd.cyc, t) < T.Rd.cyc.length && T.Rd.cyc[lowerBound(T.Rd.cyc, t)] === t;
  if (mem) h += `<li class="rspec"><code>mémoire</code><span>la RAM de <code>system.v</code> traite une requête</span><span class="rmap">≈ <code>processLd</code> ou <code>processSt</code> du module <code>mm</code>, dont le pas de <code>proc</code> est <code>execLd</code>, <code>execLdZ</code> ou <code>execSt</code> ; <code>mm</code> n'est pas extrait, la RAM est écrite à la main (écart T6)</span></li>`;
  return `<div class="prules"><p class="small muted">Règles qui tirent à ce cycle, et la règle de la spécification <code>proc</code> qui simule chacune (${linkProofs("KamiPipeRelD.p4mm_step_rel")}) :</p><ul>${h || '<li class="muted">aucune</li>'}</ul></div>`;
}

const PROC = ["producteur", "consommateur"], PCLS = ["p0", "p1"];
function charRepr(v) { return v >= 32 && v < 127 ? `« ${String.fromCharCode(v)} »` : v === 10 ? "« \\n »" : "0x" + hex(v); }
function actText(a) { return a.op === "Compute" ? "calcul sans effet" : `${a.op} ${a.e}`; }
// Résultat du contrôle du passage dans le noyau qui suit l'événement (kernelSteps).
function passText(ps) {
  const head = `contexte sauvé à l'entrée (KernelMT2.trap_entry_RT), action décodée de ce contexte (Kernel.decode) : ${actText(ps.act)} ; pas attendu (AbsKernel.step) : ${ps.eff}`;
  return ps.ok === undefined ? head + " ; la trace s'arrête avant le retour en mode U" :
    head + (ps.ok ? " ; contexte et état au retour conformes (Kernel.kernel_trap_ok)" : " ; écart : " + ps.errs.join(", "));
}
function kchk(ps) {
  if (!ps) return "";
  // tant que la position affichée n'a pas atteint le retour en mode U, le verdict n'est pas montré
  if (ps.ok === undefined || ps.kOut > S.k) return ` <span class="kchk" title="passage dans le noyau en cours">… ${actText(ps.act)}</span>`;
  const t = escapeHtml(passText(ps)).replace(/"/g, "&quot;");
  return ` <span class="kchk${ps.ok ? " ok" : " bad"}" title="${t}">${ps.ok ? "✓" : "✗"} ${actText(ps.act)}</span>`;
}
function evText(e) {
  const who = e.proc >= 0 ? PROC[e.proc] : "noyau";
  switch (e.type) {
    case "send": return `<b>${who}</b> : send(endpoint ${e.a0}, ${charRepr(e.a1)})` + kchk(e.ks);
    case "recv": return `<b>${who}</b> : recv(endpoint ${e.a0}) → ` +
      (e.ret === undefined ? "…" : e.ret === 0xffffffff ? "file vide" : charRepr(e.ret)) + kchk(e.ks);
    case "yield": return `<b>${who}</b> : yield — cède le processeur` + kchk(e.ks);
    case "switch": return `changement de processus : ${PROC[e.from]} → <b>${PROC[e.to]}</b>`;
    case "fault": { const r = regionOf(e.addr);
      return `<b>${who}</b> : ${e.st ? "rangement" : "chargement"} à 0x${hex(e.addr)}${r ? " (" + r.name + ")" : ""} refusé par la PMP, pc 0x${hex(e.pc, 4)}` + kchk(e.ks); }
  }
  return "";
}
// État du noyau lu dans la mémoire reconstruite (disposition de scripts/mk-image.py et de KSend.queue) :
// processus courant (0x800), contextes sauvés (0x840, 36 mots par processus : mot 0 routine PMP, mot 2 sp,
// mot 32 mepc), files des endpoints (0xA00, 4 × (CAP + 1) octets chacune : longueur puis messages) ; constantes
// K_* plus haut (kernelView).
function renderKernelState(T, ram) {
  const w = (a) => ram[a >>> 2];
  let h = `<div class="kst"><span class="muted">processus courant (0x800)</span><span>${w(K_CUR) < 2 ? PROC[w(K_CUR)] : hex(w(K_CUR))}</span></div>`;
  for (let p = 0; p < 2; p++) {
    const c = K_CBASE + 4 * 36 * p;
    h += `<div class="kst"><span class="muted">contexte du ${PROC[p]} (0x${hex(c, 3)})</span><span>pc sauvé ${hex(w(c + 4 * 32), 4)} · sp ${hex(w(c + 8), 4)}</span></div>`;
  }
  for (let e = 0; e < 2; e++) {
    const q = K_QBASE + 4 * (K_CAP + 1) * e, n = w(q);
    let msgs = [];
    for (let i = 0; i < Math.min(n, K_CAP); i++) msgs.push(charRepr(w(q + 4 + 4 * i)));
    h += `<div class="kst"><span class="muted">file de l'endpoint ${e} (0x${hex(q, 3)})</span><span>${n === 0 ? "vide" : n > K_CAP ? "longueur " + n + " ?" : n + " message" + (n > 1 ? "s" : "") + " : " + msgs.join(", ")}</span></div>`;
  }
  $("kstate").innerHTML = h;
}
function renderKernel(T, k, ram) {
  renderKernelState(T, ram);
  const upto = upperBound(T.evK, k), from = Math.max(0, upto - 9);
  let h = "";
  for (let i = from; i < upto; i++) {
    const e = T.ev[i], p = e.type === "switch" ? e.to : e.proc;
    h += `<li data-k="${e.k}" class="${i === upto - 1 ? "now" : ""}"><span class="dot c-${p >= 0 ? PCLS[p] : "kernel"}"></span>` +
      `<span class="ek">${e.k.toLocaleString("fr-FR")}</span><span>${evText(e)}</span></li>`;
  }
  $("kev").innerHTML = h || `<li class="muted">Aucun appel système encore : le processeur exécute l'amorçage.</li>`;
  let s = 0, r = 0, ry = 0;
  for (let i = 0; i < upto; i++) { const e = T.ev[i]; if (e.type === "send") s++; else if (e.type === "recv") { if (e.ret !== undefined && e.ret !== 0xffffffff) r++; } else if (e.type === "yield") ry++; }
  // passages dans le noyau terminés (retour en mode U) à la position k
  let done = 0, good = 0;
  for (const ps of T.ks) { if (ps.kOut < 0 || ps.kOut > k) break; done++; if (ps.ok) good++; }
  $("kstat").innerHTML = `${s} envoi${s > 1 ? "s" : ""}, ${r} réception${r > 1 ? "s" : ""} avec message, ${ry} yield (décompte des appels de la trace). ` +
    (done ? `${good === done ? '<span class="good">✓</span>' : '<span class="bad">✗</span>'} ${good} passage${good > 1 ? "s" : ""} dans le noyau sur ${done} conforme${done > 1 ? "s" : ""} au pas d'<code>AbsKernel.step</code> (contrôle de la trace).` : "");
  const pi = upperBound(T.ksK, k) - 1;
  $("kpass").innerHTML = pi < 0 ? "Aucun passage dans le noyau encore." :
    linkProofs(`Dernier passage dans le noyau (instruction n° ${T.ks[pi].kIn.toLocaleString("fr-FR")}, depuis le ${PROC[T.ks[pi].proc] || "processus " + T.ks[pi].proc}) : ` + escapeHtml(passText(T.ks[pi])) + ".");
}

function renderMemory(T, k, t, ram) {
  // région de l'instruction courante et du dernier accès aux données
  const pc = k > 0 ? T.R.pc[k - 1] : -1;
  const wi = upperBound(T.W.cyc, t) - 1, ri = upperBound(T.Rd.cyc, t) - 1;
  let acc = null;
  const wt = wi >= 0 ? T.W.cyc[wi] : -1, rt = ri >= 0 && T.Rd.cyc[ri] > 4200 ? T.Rd.cyc[ri] : -1;
  if (wt >= 0 || rt >= 0) acc = wt >= rt ? { w: true, addr: T.W.addr[wi], data: T.W.data[wi], cyc: wt } : { w: false, addr: T.Rd.addr[ri], cyc: rt };
  let h = "";
  for (const r of REGIONS) {
    const isPc = pc >= r.lo && pc < r.hi, isAcc = acc && acc.addr >= r.lo && acc.addr < r.hi;
    h += `<li class="${isPc ? "pc" : ""}${isAcc ? " acc" : ""}"><span class="dot c-${r.cls}"></span><span class="maddr">${hex(r.lo)}–${hex(r.hi - 1)}</span>` +
      `<span class="mname">${r.name}</span><span class="mtag">${isPc ? "pc" : ""}${isAcc ? (acc.w ? " écriture" : " lecture") : ""}</span></li>`;
  }
  $("memmap").innerHTML = h;
  $("mem-last").textContent = acc ? `Dernier accès aux données : ${acc.w ? "écriture" : "lecture"} à 0x${hex(acc.addr)}` +
    (acc.w ? ` ← 0x${hex(acc.data)}` : "") + `, cycle ${acc.cyc.toLocaleString("fr-FR")}.` : "Aucun accès aux données encore.";
  // vue hexadécimale autour du dernier accès en RAM (ou du pc)
  const focus = acc && acc.addr < RAM_BYTES ? acc.addr : pc >= 0 ? pc : 0;
  const base = Math.max(0, (focus & ~0xf) - 0x30);
  let x = "";
  for (let a = base; a < base + 0x80 && a < RAM_BYTES; a += 16) {
    x += `<div class="hexrow"><span class="maddr">${hex(a, 4)}</span>`;
    for (let q = 0; q < 4; q++) {
      const ad = a + 4 * q, v = ram[ad >>> 2], hot = acc && (acc.addr & ~3) === ad, ispc = (pc & ~3) === ad;
      x += `<span class="hw${hot ? " hot" : ""}${ispc ? " pcw" : ""}">${hex(v)}</span>`;
    }
    x += "</div>";
  }
  $("hexview").innerHTML = x;
}

// Frise : une colonne par tranche de retraits, couleur de la région la plus fréquente ; traits = caractères.
function drawTimeline() {
  const T = S.T, cv = $("timeline"), dpr = window.devicePixelRatio || 1;
  const W = cv.clientWidth, H = cv.clientHeight; cv.width = W * dpr; cv.height = H * dpr;
  const g = cv.getContext("2d"); g.scale(dpr, dpr); g.clearRect(0, 0, W, H);
  const cs = getComputedStyle(document.documentElement);
  const col = CLASS_ORDER.map((c) => cs.getPropertyValue("--c-" + c).trim());
  for (let x = 0; x < W; x++) {
    const a = Math.floor(x * T.n / W), b = Math.max(a + 1, Math.floor((x + 1) * T.n / W));
    const cnt = CLASS_ORDER.map(() => 0);
    for (let j = a; j < b && j < T.n; j++) if (T.R.cls[j] >= 0) cnt[T.R.cls[j]]++;
    let m = 0; for (let c = 1; c < cnt.length; c++) if (cnt[c] > cnt[m]) m = c;
    g.fillStyle = col[m]; g.fillRect(x, 10, 1, H - 10);
  }
  g.fillStyle = cs.getPropertyValue("--ink").trim();
  for (const c of T.C.cyc) { const x = Math.floor(posAtCycle(T, c) * W / T.n); g.fillRect(x, 0, 1, 8); }
}
function renderCursor(T, k) { $("tl-cursor").style.left = (T.n ? (k / T.n) * 100 : 0) + "%"; }

// Chemin de l'instruction dans le schéma, selon son type.
function highlightPath(d, kind) {
  const on = new Set();
  if (d) {
    on.add("b-fetch"); on.add("b-dec");
    if (d.uses.length) on.add("b-rf");
    switch (d.cls) {
      case "alu": case "mul": on.add("b-alu"); break;
      case "load": on.add("b-alu"); on.add("b-pmp"); on.add("b-mem"); break;
      case "store": on.add("b-alu"); on.add("b-pmp"); on.add("b-mem"); break;
      case "branch": case "jump": on.add("b-alu"); on.add("b-pc"); break;
      case "csr": on.add("b-csr"); break;
      case "system": on.add("b-csr"); on.add("b-pc"); break;
    }
    if (d.writes !== null) on.add("b-wb");
    if (kind >= 5) { on.add("b-pmp"); on.add("b-csr"); on.add("b-pc"); on.delete("b-mem"); }
  }
  document.querySelectorAll("#cpu .blk").forEach((el) => el.classList.toggle("on", on.has(el.id)));
  document.querySelectorAll("#cpu .blk").forEach((el) => el.classList.toggle("fault", !!(kind >= 5 && el.id === "b-pmp")));
}

// ---------------------------------------------------------------------------------------------------------
// Commandes
function init() {
  $("play").onclick = () => { if (!S.T) return; if (typeof V3 !== "undefined") V3.stopLive(); S.playing = !S.playing; $("play").textContent = S.playing ? "⏸" : "▶"; $("play").setAttribute("aria-label", S.playing ? "Pause" : "Lecture"); setStatus(""); };
  $("start").onclick = () => { stop(); seek(0); };
  $("end").onclick = () => { stop(); seek(S.T ? S.T.n : 0); };
  $("back").onclick = () => { stop(); seek(S.k - 1); };
  $("fwd").onclick = () => { stop(); step(1); };
  $("nextc").onclick = () => { stop(); nextChar(1); };
  $("prevc").onclick = () => { stop(); nextChar(-1); };
  $("nexttrap").onclick = () => { stop(); nextTrap(); };
  $("nextproc").onclick = () => { stop(); nextProcess(); };
  $("scrub").oninput = (e) => { stop(); seek(+e.target.value); };
  $("speed").oninput = (e) => { S.rate = Math.round(Math.pow(10, +e.target.value)); $("speedv").textContent = S.rate.toLocaleString("fr-FR") + " instr./s"; };
  $("speed").oninput({ target: $("speed") });
  $("bp").onchange = (e) => {
    const v = e.target.value.trim().replace(/^0x/i, "");
    S.bp = v ? parseInt(v, 16) >>> 0 : null;
    setStatus(S.bp === null ? "" : (isNaN(S.bp) ? "Adresse invalide." : `Point d'arrêt sur pc = 0x${hex(S.bp)} : la lecture s'y arrête.`));
    if (isNaN(S.bp)) S.bp = null;
  };
  $("hist").onclick = (e) => { const li = e.target.closest("li[data-k]"); if (li) { stop(); seek(+li.dataset.k); } };
  $("kev").onclick = (e) => { const li = e.target.closest("li[data-k]"); if (li) { stop(); seek(+li.dataset.k); } };
  $("cprev").onclick = () => { stop(); seekCycle((S.cyc !== null ? S.cyc : timeOf(S.T, S.k)) - 1); };
  $("cnext").onclick = () => { stop(); seekCycle((S.cyc !== null ? S.cyc : timeOf(S.T, S.k)) + 1); };
  $("gopipe").onclick = () => { if (S.T && S.T.P.cyc.length) { stop(); seekCycle(S.T.P.cyc[0] + 440); } };
  $("timeline-wrap").onclick = (e) => { if (!S.T) return; const r = e.currentTarget.getBoundingClientRect(); stop(); seek(Math.round((e.clientX - r.left) / r.width * S.T.n)); };
  $("file").onchange = (e) => { const f = e.target.files[0]; if (f) f.text().then((t) => load(t, f.name)); };
  document.addEventListener("dragover", (e) => e.preventDefault());
  document.addEventListener("drop", (e) => { e.preventDefault(); const f = e.dataTransfer.files[0]; if (f) f.text().then((t) => load(t, f.name)); });
  document.addEventListener("keydown", (e) => {
    if (!S.T || e.target.tagName === "INPUT") return;
    if (e.key === " ") { e.preventDefault(); $("play").onclick(); }
    else if (e.key === "ArrowRight") { e.preventDefault(); e.shiftKey ? $("nextc").onclick() : $("fwd").onclick(); }
    else if (e.key === "ArrowLeft") { e.preventDefault(); e.shiftKey ? $("prevc").onclick() : $("back").onclick(); }
  });
  window.addEventListener("resize", () => { if (S.T) drawTimeline(); });
  requestAnimationFrame(tick);
  $("tracesel").onchange = (e) => fetchTrace(e.target.value);
  document.querySelectorAll("#lecture button").forEach((b) => { b.onclick = () => setReading(b.dataset.lv === "deb"); });
  document.querySelectorAll("#lecture button").forEach((b) => b.setAttribute("aria-pressed", (b.dataset.lv === "deb") === S.beginner));
  $("cmpsel").onchange = (e) => loadCompare(e.target.value);
  $("cmpgo").onclick = () => { if (S.div >= 0) { stop(); seek(S.div + 1); } };
  if (window.LAB_TRACE) { load(window.LAB_TRACE, window.LAB_TRACE_NAME || "trace intégrée"); return; }
  fetchTrace("traces/demo.trace");
}
function fetchTrace(path) {
  stop(); setStatus("Chargement de " + path + "…");
  fetch(path).then((r) => { if (!r.ok) throw new Error(); return r.text(); })
    .then((t) => load(t, path))
    .catch(() => setStatus("Impossible de lire " + path + " : servez le dossier lab (python3 -m http.server) ou choisissez le fichier avec « Ouvrir une trace »."));
}
document.addEventListener("DOMContentLoaded", init);
