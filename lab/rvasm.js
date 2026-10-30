// Aizelin Lab : assembleur RV32IM + Zicsr pour les programmes écrits dans la page (simulateur WebAssembly).
// Même disposition que verif/lab/prog/link.ld : code à 0, données à partir de 0x1000 (ou du multiple de 0x1000
// suivant), pile sous 0x8000.  Sous-ensemble de la syntaxe de GNU as, celui des programmes de verif/lab/prog :
// étiquettes (dont les étiquettes numériques 1: … 1b, 1f), directives .text .data .section .globl .equ .set
// .align .p2align .balign .word .half .byte .ascii .asciz .string .space .zero .include "lib.s", pseudo-instructions
// (li, la, mv, not, neg, nop, j, jr, ret, call, tail, beqz, bnez, blez, bgez, bltz, bgtz, bgt, ble, bgtu, bleu,
// seqz, snez, csrr, csrw, csrs, csrc, csrwi, csrsi, csrci), expressions entières avec + - * ( ) et caractères.
// call et la sont assemblés comme GNU ld les laisse après relaxation, sans gp : call → jal ra, la → auipc + addi.
"use strict";

const RVASM = (() => {
  const REG = {};
  ["zero", "ra", "sp", "gp", "tp", "t0", "t1", "t2", "s0", "s1", "a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7",
    "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11", "t3", "t4", "t5", "t6"].forEach((n, i) => { REG[n] = i; REG["x" + i] = i; });
  REG.fp = 8;
  const CSR = { mstatus: 0x300, misa: 0x301, mie: 0x304, mtvec: 0x305, mscratch: 0x340, mepc: 0x341, mcause: 0x342, mtval: 0x343,
    mip: 0x344, pmpcfg0: 0x3a0, pmpaddr0: 0x3b0, pmpaddr1: 0x3b1, pmpaddr2: 0x3b2, pmpaddr3: 0x3b3, mhartid: 0xf14,
    cycle: 0xc00, time: 0xc01, instret: 0xc02 };
  const R = (op, f3, f7) => ({ t: "R", op, f3, f7 }), I = (op, f3) => ({ t: "I", op, f3 }), S_ = (op, f3) => ({ t: "S", op, f3 }), B = (f3) => ({ t: "B", op: 0x63, f3 });
  const OPS = {
    add: R(0x33, 0, 0), sub: R(0x33, 0, 0x20), sll: R(0x33, 1, 0), slt: R(0x33, 2, 0), sltu: R(0x33, 3, 0), xor: R(0x33, 4, 0),
    srl: R(0x33, 5, 0), sra: R(0x33, 5, 0x20), or: R(0x33, 6, 0), and: R(0x33, 7, 0),
    mul: R(0x33, 0, 1), mulh: R(0x33, 1, 1), mulhsu: R(0x33, 2, 1), mulhu: R(0x33, 3, 1), div: R(0x33, 4, 1), divu: R(0x33, 5, 1), rem: R(0x33, 6, 1), remu: R(0x33, 7, 1),
    addi: I(0x13, 0), slti: I(0x13, 2), sltiu: I(0x13, 3), xori: I(0x13, 4), ori: I(0x13, 6), andi: I(0x13, 7),
    slli: { t: "SH", f3: 1, f7: 0 }, srli: { t: "SH", f3: 5, f7: 0 }, srai: { t: "SH", f3: 5, f7: 0x20 },
    lb: { t: "L", f3: 0 }, lh: { t: "L", f3: 1 }, lw: { t: "L", f3: 2 }, lbu: { t: "L", f3: 4 }, lhu: { t: "L", f3: 5 },
    sb: S_(0x23, 0), sh: S_(0x23, 1), sw: S_(0x23, 2),
    beq: B(0), bne: B(1), blt: B(4), bge: B(5), bltu: B(6), bgeu: B(7),
    jal: { t: "J" }, jalr: { t: "JR" }, lui: { t: "U", op: 0x37 }, auipc: { t: "U", op: 0x17 },
    csrrw: { t: "C", f3: 1 }, csrrs: { t: "C", f3: 2 }, csrrc: { t: "C", f3: 3 }, csrrwi: { t: "CI", f3: 5 }, csrrsi: { t: "CI", f3: 6 }, csrrci: { t: "CI", f3: 7 },
    ecall: { t: "W", w: 0x00000073 }, ebreak: { t: "W", w: 0x00100073 }, mret: { t: "W", w: 0x30200073 }, wfi: { t: "W", w: 0x10500073 },
    sret: { t: "W", w: 0x10200073 }, uret: { t: "W", w: 0x00200073 }, "sfence.vma": { t: "W", w: 0x12000073 },
    fence: { t: "W", w: 0x0ff0000f }, "fence.i": { t: "W", w: 0x0000100f },
  };
  // messages en français ou en anglais (LANG, i18n.js) ; Tr et non L, nom pris par une variable plus bas
  const Tr = (fr, en) => typeof LANG !== "undefined" && LANG === "en" ? en : fr;
  class AsmError extends Error { constructor(line, msg) { super(Tr(`ligne ${line} : ${msg}`, `line ${line}: ${msg}`)); this.line = line; } }

  // découpe une ligne : commentaire # hors chaîne et hors caractère, puis opérandes séparés par des virgules
  function stripComment(s) {
    let q = null;
    for (let i = 0; i < s.length; i++) {
      const c = s[i];
      if (q) { if (c === "\\") i++; else if (c === q) q = null; continue; }
      if (c === '"' || c === "'") q = c; else if (c === "#") return s.slice(0, i);
    }
    return s;
  }
  function splitArgs(s) {
    const out = []; let cur = "", q = null, depth = 0;
    for (let i = 0; i < s.length; i++) {
      const c = s[i];
      if (q) { cur += c; if (c === "\\") { cur += s[++i] || ""; } else if (c === q) q = null; continue; }
      if (c === '"' || c === "'") { q = c; cur += c; continue; }
      if (c === "(") depth++; if (c === ")") depth--;
      if (c === "," && depth === 0) { out.push(cur.trim()); cur = ""; continue; }
      cur += c;
    }
    if (cur.trim()) out.push(cur.trim());
    return out;
  }
  function unescape(s, line) {
    const out = []; const enc = new TextEncoder();
    for (let i = 0; i < s.length; i++) {
      if (s[i] !== "\\") { const cp = s.codePointAt(i); out.push(...enc.encode(String.fromCodePoint(cp))); if (cp > 0xffff) i++; continue; }
      const c = s[++i];
      if (c === "n") out.push(10); else if (c === "t") out.push(9); else if (c === "r") out.push(13); else if (c === "0") out.push(0);
      else if (c === "\\") out.push(92); else if (c === '"') out.push(34); else if (c === "'") out.push(39);
      else if (c === "x") { out.push(parseInt(s.slice(i + 1, i + 3), 16)); i += 2; }
      else throw new AsmError(line, Tr(`échappement inconnu \\${c}`, `unknown escape \\${c}`));
    }
    return out;
  }
  // expression entière : nombres, caractères, symboles, + - * et parenthèses
  function evalExpr(src, sym, line, here) {
    const toks = src.match(/0x[0-9a-fA-F]+|0b[01]+|\d+[bf]?|'(?:\\.|[^'])'|[A-Za-z_.$][\w.$]*|[-+*()~]/g);
    if (!toks || toks.join("").replace(/\s/g, "") !== src.replace(/\s/g, "")) throw new AsmError(line, Tr(`expression illisible : ${src}`, `unreadable expression: ${src}`));
    let p = 0;
    const atom = () => {
      const t = toks[p++];
      if (t === undefined) throw new AsmError(line, Tr(`expression incomplète : ${src}`, `incomplete expression: ${src}`));
      if (t === "(") { const v = sum(); if (toks[p++] !== ")") throw new AsmError(line, Tr("parenthèse manquante", "missing parenthesis")); return v; }
      if (t === "-") return -atom(); if (t === "+") return atom(); if (t === "~") return ~atom();
      if (/^0x/.test(t)) return parseInt(t, 16); if (/^0b/.test(t)) return parseInt(t.slice(2), 2);
      if (/^\d+[bf]$/.test(t)) return sym.local(t, line, here);
      if (/^\d+$/.test(t)) return parseInt(t, 10);
      if (t[0] === "'") { const b = unescape(t.slice(1, -1), line); return b[0]; }
      const v = sym.get(t);
      if (v === undefined) throw new AsmError(line, Tr(`symbole inconnu : ${t}`, `unknown symbol: ${t}`));
      return v;
    };
    const prod = () => { let v = atom(); while (toks[p] === "*") { p++; v = Math.imul(v, atom()); } return v; };
    const sum = () => { let v = prod(); while (toks[p] === "+" || toks[p] === "-") { const o = toks[p++], w = prod(); v = o === "+" ? v + w : v - w; } return v; };
    const v = sum(); if (p !== toks.length) throw new AsmError(line, Tr(`expression illisible : ${src}`, `unreadable expression: ${src}`));
    return v | 0;
  }

  function assemble(source, files) {
    // lignes, avec les fichiers inclus (.include "lib.s") ; n° de ligne de la source de l'utilisateur
    const lines = [];
    const expand = (text, file) => text.replace(/\r/g, "").split("\n").forEach((l, i) => {
      const m = l.match(/^\s*\.include\s+"([^"]+)"/);
      if (m) { if (!files || !(m[1] in files)) throw new AsmError(i + 1, Tr(`fichier inclus inconnu : ${m[1]}`, `unknown included file: ${m[1]}`)); expand(files[m[1]], m[1]); }
      else lines.push({ text: l, line: i + 1, file });
    });
    expand(source, "");
    const sym = { tab: new Map(), locals: [], get(n) { return this.tab.get(n); },
      // étiquette numérique : 1b = la plus proche définie avant (ou à) l'instruction, 1f = la première après
      local(t, line, here) { const n = t.slice(0, -1), L = this.locals.filter((x) => x.n === n);
        const c = t.endsWith("f") ? L.find((x) => x.a > here) : [...L].reverse().find((x) => x.a <= here);
        if (!c) throw new AsmError(line, Tr(`étiquette ${t} introuvable`, `label ${t} not found`)); return c.a; } };
    const sections = { text: [], data: [] };
    const textSyms = [];
    let pass, sec, pc, err = null;
    const size = { text: 0, data: 0 };
    for (pass = 1; pass <= 2; pass++) {
      sec = "text"; pc = { text: 0, data: 0 }; const dataBase = Math.max(0x1000, (size.text + 0xfff) & ~0xfff);
      const base = (s) => s === "text" ? 0 : dataBase;
      const here = () => base(sec) + pc[sec];
      const emit = (bytes) => { if (pass === 2) sections[sec].push(...bytes); pc[sec] += bytes.length; };
      const word = (w) => emit([w & 255, (w >>> 8) & 255, (w >>> 16) & 255, (w >>> 24) & 255]);
      for (const L of lines) {
        const line = L.file ? 0 : L.line;
        let s = stripComment(L.text).trim();
        try {
          // étiquettes en tête de ligne
          let m;
          while ((m = s.match(/^([A-Za-z_.$][\w.$]*|\d+):\s*/))) {
            const n = m[1], a = here();
            if (/^\d+$/.test(n)) { if (pass === 1) sym.locals.push({ n, a }); }
            else { if (pass === 1 && sym.tab.has(n)) throw new AsmError(line, Tr(`étiquette en double : ${n}`, `duplicate label: ${n}`)); sym.tab.set(n, a); if (pass === 1 && sec === "text") textSyms.push(n); }
            s = s.slice(m[0].length);
          }
          if (!s) continue;
          const sp = s.search(/\s/), mn = (sp < 0 ? s : s.slice(0, sp)).toLowerCase(), rest = sp < 0 ? "" : s.slice(sp + 1).trim(), a = splitArgs(rest);
          // au premier passage, un symbole défini plus loin vaut 0 : seule la taille compte
          const E = (x) => { try { return evalExpr(x, sym, line, here()); } catch (e) { if (pass === 1 && /symbole inconnu|introuvable|unknown symbol|not found/.test(e.message)) return 0; throw e; } };
          const rg = (x) => { const r = REG[(x || "").trim()]; if (r === undefined) throw new AsmError(line, Tr(`registre inconnu : ${x}`, `unknown register: ${x}`)); return r; };
          const mem = (x) => { const mm = x.match(/^(.*)\(\s*([\w]+)\s*\)$/); if (!mm) throw new AsmError(line, Tr(`adresse attendue « décalage(registre) » : ${x}`, `expected an address “offset(register)”: ${x}`)); return [mm[1].trim() ? E(mm[1]) : 0, rg(mm[2])]; };
          const csr = (x) => { const c = CSR[x.trim()]; return c !== undefined ? c : E(x); };
          // directives
          if (mn[0] === ".") {
            switch (mn) {
              case ".text": sec = "text"; break;
              case ".data": case ".rodata": case ".bss": sec = "data"; break;
              case ".section": sec = /text/.test(a[0] || "") ? "text" : "data"; break;
              case ".globl": case ".global": case ".type": case ".size": case ".option": case ".file": case ".ident": break;
              case ".equ": case ".set": sym.tab.set(a[0], E(a[1])); break;
              case ".align": case ".p2align": case ".balign": {
                const n = mn === ".balign" ? E(a[0]) : 1 << E(a[0]); while (here() % n) emit(sec === "text" && (n - here() % n) >= 4 && here() % 4 === 0 ? [0x13, 0, 0, 0] : [0]); break;
              }
              case ".word": case ".long": for (const x of a) word(E(x)); break;
              case ".half": case ".short": for (const x of a) { const v = E(x); emit([v & 255, (v >>> 8) & 255]); } break;
              case ".byte": for (const x of a) emit([E(x) & 255]); break;
              case ".ascii": case ".asciz": case ".string": for (const x of a) { const mm = x.match(/^"(.*)"$/s); if (!mm) throw new AsmError(line, Tr("chaîne attendue", "expected a string")); emit(unescape(mm[1], line)); if (mn !== ".ascii") emit([0]); } break;
              case ".space": case ".zero": emit(new Array(E(a[0])).fill(0)); break;
              default: throw new AsmError(line, Tr(`directive inconnue : ${mn}`, `unknown directive: ${mn}`));
            }
            continue;
          }
          if (sec !== "text") throw new AsmError(line, Tr("instruction hors de .text", "instruction outside .text"));
          // pseudo-instructions
          const ex = (m2, args) => encode(m2, args);
          const encode = (m2, args) => {
            const o = OPS[m2]; if (!o) throw new AsmError(line, Tr(`instruction inconnue : ${m2}`, `unknown instruction: ${m2}`));
            const pcv = here();
            switch (o.t) {
              case "R": return word((o.f7 << 25) | (rg(args[2]) << 20) | (rg(args[1]) << 15) | (o.f3 << 12) | (rg(args[0]) << 7) | o.op);
              case "I": { const v = E(args[2]); chk(v, -2048, 2047); return word(((v & 0xfff) << 20) | (rg(args[1]) << 15) | (o.f3 << 12) | (rg(args[0]) << 7) | o.op); }
              case "SH": { const v = E(args[2]); chk(v, 0, 31); return word((o.f7 << 25) | (v << 20) | (rg(args[1]) << 15) | (o.f3 << 12) | (rg(args[0]) << 7) | 0x13); }
              case "L": { const [off, base2] = mem(args[1]); chk(off, -2048, 2047); return word(((off & 0xfff) << 20) | (base2 << 15) | (o.f3 << 12) | (rg(args[0]) << 7) | 0x03); }
              case "S": { const [off, base2] = mem(args[1]); chk(off, -2048, 2047); return word((((off >> 5) & 0x7f) << 25) | (rg(args[0]) << 20) | (base2 << 15) | (o.f3 << 12) | ((off & 31) << 7) | 0x23); }
              case "B": { const d = pass === 2 ? E(args[2]) - pcv : 0; chk(d, -4096, 4094);
                return word((((d >> 12) & 1) << 31) | (((d >> 5) & 0x3f) << 25) | (rg(args[1]) << 20) | (rg(args[0]) << 15) | (o.f3 << 12) | (((d >> 1) & 15) << 8) | (((d >> 11) & 1) << 7) | 0x63); }
              case "J": { const rd = args.length === 1 ? 1 : rg(args[0]), d = pass === 2 ? E(args[args.length - 1]) - pcv : 0; chk(d, -(1 << 20), (1 << 20) - 2);
                return word((((d >> 20) & 1) << 31) | (((d >> 1) & 0x3ff) << 21) | (((d >> 11) & 1) << 20) | (((d >> 12) & 0xff) << 12) | (rd << 7) | 0x6f); }
              case "JR": { let rd = 1, rs = 0, off = 0;
                if (args.length === 1) rs = rg(args[0]); else if (args.length === 2 && /\(/.test(args[1])) { rd = rg(args[0]); [off, rs] = mem(args[1]); }
                else { rd = rg(args[0]); rs = rg(args[1]); off = args[2] ? E(args[2]) : 0; }
                return word(((off & 0xfff) << 20) | (rs << 15) | (rd << 7) | 0x67); }
              case "U": { const v = E(args[1]); chk(v, -(1 << 19), (1 << 20) - 1); return word(((v & 0xfffff) << 12) | (rg(args[0]) << 7) | o.op); }
              case "C": return word((csr(args[1]) << 20) | (rg(args[2]) << 15) | (o.f3 << 12) | (rg(args[0]) << 7) | 0x73);
              case "CI": { const v = E(args[2]); chk(v, 0, 31); return word((csr(args[1]) << 20) | (v << 15) | (o.f3 << 12) | (rg(args[0]) << 7) | 0x73); }
              case "W": return word(o.w);
            }
          };
          const chk = (v, lo, hi) => { if (pass === 2 && (v < lo || v > hi)) throw new AsmError(line, Tr(`valeur ${v} hors de [${lo}, ${hi}]`, `value ${v} outside [${lo}, ${hi}]`)); };
          const hiLo = (v) => { const lo = (v << 20) >> 20; return [((v - lo) >>> 12) & 0xfffff, lo]; };
          switch (mn) {
            case "nop": ex("addi", ["zero", "zero", "0"]); break;
            case "li": { const v = pass === 2 ? E(a[1]) : (() => { try { return E(a[1]); } catch (e) { return 0x12345; } })();
              if (v >= -2048 && v <= 2047) ex("addi", [a[0], "zero", String(v)]);
              else { const [h, l] = hiLo(v); ex("lui", [a[0], String(h)]); if (l) ex("addi", [a[0], a[0], String(l)]); }
              break; }
            case "la": case "lla": { const t = pass === 2 ? E(a[1]) - here() : 0, [h, l] = hiLo(t); ex("auipc", [a[0], String(h)]); ex("addi", [a[0], a[0], String(l)]); break; }
            case "mv": ex("addi", [a[0], a[1], "0"]); break;
            case "not": ex("xori", [a[0], a[1], "-1"]); break;
            case "neg": ex("sub", [a[0], "zero", a[1]]); break;
            case "seqz": ex("sltiu", [a[0], a[1], "1"]); break;
            case "snez": ex("sltu", [a[0], "zero", a[1]]); break;
            case "j": ex("jal", ["zero", a[0]]); break;
            case "jr": ex("jalr", ["zero", a[0], "0"]); break;
            case "ret": ex("jalr", ["zero", "ra", "0"]); break;
            case "call": ex("jal", ["ra", a[0]]); break;
            case "tail": ex("jal", ["zero", a[0]]); break;
            case "beqz": ex("beq", [a[0], "zero", a[1]]); break;
            case "bnez": ex("bne", [a[0], "zero", a[1]]); break;
            case "blez": ex("bge", ["zero", a[0], a[1]]); break;
            case "bgez": ex("bge", [a[0], "zero", a[1]]); break;
            case "bltz": ex("blt", [a[0], "zero", a[1]]); break;
            case "bgtz": ex("blt", ["zero", a[0], a[1]]); break;
            case "bgt": ex("blt", [a[1], a[0], a[2]]); break;
            case "ble": ex("bge", [a[1], a[0], a[2]]); break;
            case "bgtu": ex("bltu", [a[1], a[0], a[2]]); break;
            case "bleu": ex("bgeu", [a[1], a[0], a[2]]); break;
            case "csrr": ex("csrrs", [a[0], a[1], "zero"]); break;
            case "csrw": ex("csrrw", ["zero", a[0], a[1]]); break;
            case "csrs": ex("csrrs", ["zero", a[0], a[1]]); break;
            case "csrc": ex("csrrc", ["zero", a[0], a[1]]); break;
            case "csrwi": ex("csrrwi", ["zero", a[0], a[1]]); break;
            case "csrsi": ex("csrrsi", ["zero", a[0], a[1]]); break;
            case "csrci": ex("csrrci", ["zero", a[0], a[1]]); break;
            default: ex(mn, a);
          }
        } catch (e) {
          if (e instanceof AsmError) { if (!L.file) throw e; throw new AsmError(0, Tr(`${L.file}, ligne ${L.line} : `, `${L.file}, line ${L.line}: `) + e.message.replace(/^(ligne \d+ : |line \d+: )/, "")); }
          throw e;
        }
      }
      if (pass === 2 && (pc.text !== size.text || pc.data !== size.data)) throw new AsmError(0, Tr("taille changée entre les deux passes (li dont la valeur n'est connue qu'après)", "size changed between the two passes (li whose value is only known later)"));
      size.text = pc.text; size.data = pc.data;
    }
    const dataBase = Math.max(0x1000, (size.text + 0xfff) & ~0xfff);
    if (dataBase + size.data > 0x7000) throw new AsmError(0, Tr("programme trop grand : le code et les données doivent tenir sous 0x7000 (la pile est au-dessus)", "program too large: code and data must fit below 0x7000 (the stack is above)"));
    const ram = new Uint8Array(1 << 15);
    ram.set(sections.text, 0); ram.set(sections.data, dataBase);
    const labels = textSyms.filter((n) => n === "_start" || !n.startsWith("_")).map((n) => [sym.get(n), n]).sort((x, y) => x[0] - y[0]);
    return { ram, etext: size.text, data: dataBase, end: dataBase + size.data, labels };
  }
  return { assemble, AsmError };
})();
if (typeof module !== "undefined") module.exports = RVASM;
