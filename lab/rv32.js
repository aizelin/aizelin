// Aizelin Lab : désassembleur RV32IM + Zicsr + instructions privilégiées (ecall, ebreak, mret, wfi ; sret, uret, sfence.vma illégales), et
// explication de l'effet de chaque instruction, en français ou en anglais (LANG, i18n.js).  Aucune autre dépendance.
"use strict";
// hors de la page (node) : français
const EN = typeof LANG !== "undefined" ? LANG === "en" : typeof global !== "undefined" && global.LANG === "en";

const ABI = ["zero", "ra", "sp", "gp", "tp", "t0", "t1", "t2", "s0", "s1", "a0", "a1", "a2", "a3", "a4", "a5",
  "a6", "a7", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11", "t3", "t4", "t5", "t6"];

const CSR_NAMES = {
  0x300: "mstatus", 0x301: "misa", 0x304: "mie", 0x305: "mtvec", 0x340: "mscratch", 0x341: "mepc",
  0x342: "mcause", 0x343: "mtval", 0x344: "mip", 0x3a0: "pmpcfg0", 0x3b0: "pmpaddr0", 0x3b1: "pmpaddr1",
  0x3b2: "pmpaddr2", 0x3b3: "pmpaddr3", 0xf14: "mhartid", 0x100: "sstatus", 0x104: "sie", 0x144: "sip",
};

function sext(v, bits) { const s = 32 - bits; return (v << s) >> s; }
function hex(v, n) { return (v >>> 0).toString(16).padStart(n || 8, "0"); }
function reg(i) { return ABI[i]; }
function csrName(c) { return CSR_NAMES[c] || "0x" + c.toString(16); }
function imm(v) { return v < 0 ? "-" + (-v) : String(v); }

// Classe d'une instruction : alu, mul, load, store, branch, jump, csr, system, fence, unknown.
function decode(w, pc) {
  w >>>= 0;
  const op = w & 0x7f, rd = (w >>> 7) & 31, f3 = (w >>> 12) & 7, rs1 = (w >>> 15) & 31, rs2 = (w >>> 20) & 31,
    f7 = w >>> 25;
  const d = { word: w, pc: pc >>> 0, op, rd, rs1, rs2, f3, f7, cls: "unknown", text: ".word 0x" + hex(w), uses: [], writes: null };
  const iimm = sext(w >>> 20, 12);
  switch (op) {
    case 0x37:
      d.cls = "alu"; d.mn = "lui"; d.imm = (w & 0xfffff000) | 0; d.writes = rd;
      d.text = `lui ${reg(rd)}, 0x${(w >>> 12).toString(16)}`; break;
    case 0x17:
      d.cls = "alu"; d.mn = "auipc"; d.imm = (w & 0xfffff000) | 0; d.writes = rd;
      d.text = `auipc ${reg(rd)}, 0x${(w >>> 12).toString(16)}`; break;
    case 0x6f: {
      const i = sext(((w >>> 31) << 20) | (((w >>> 12) & 0xff) << 12) | (((w >>> 20) & 1) << 11) |
        (((w >>> 21) & 0x3ff) << 1), 21);
      d.cls = "jump"; d.mn = "jal"; d.imm = i; d.target = (pc + i) >>> 0; d.writes = rd;
      d.text = rd === 0 ? `j 0x${hex(d.target, 4)}` : rd === 1 ? `jal 0x${hex(d.target, 4)}` :
        `jal ${reg(rd)}, 0x${hex(d.target, 4)}`;
      break;
    }
    case 0x67:
      d.cls = "jump"; d.mn = "jalr"; d.imm = iimm; d.uses = [rs1]; d.writes = rd;
      d.text = (rd === 0 && rs1 === 1 && iimm === 0) ? "ret" : (rd === 0 && iimm === 0) ? `jr ${reg(rs1)}` :
        `jalr ${reg(rd)}, ${imm(iimm)}(${reg(rs1)})`;
      break;
    case 0x63: {
      const i = sext(((w >>> 31) << 12) | (((w >>> 7) & 1) << 11) | (((w >>> 25) & 0x3f) << 5) |
        (((w >>> 8) & 0xf) << 1), 13);
      const mn = ["beq", "bne", null, null, "blt", "bge", "bltu", "bgeu"][f3];
      if (!mn) break;
      d.cls = "branch"; d.mn = mn; d.imm = i; d.target = (pc + i) >>> 0; d.uses = [rs1, rs2];
      d.text = (rs2 === 0 && (mn === "beq" || mn === "bne")) ? `${mn}z ${reg(rs1)}, 0x${hex(d.target, 4)}` :
        `${mn} ${reg(rs1)}, ${reg(rs2)}, 0x${hex(d.target, 4)}`;
      break;
    }
    case 0x03: {
      const mn = ["lb", "lh", "lw", null, "lbu", "lhu", null, null][f3];
      if (!mn) break;
      d.cls = "load"; d.mn = mn; d.imm = iimm; d.uses = [rs1]; d.writes = rd; d.size = [1, 2, 4, 0, 1, 2][f3];
      d.text = `${mn} ${reg(rd)}, ${imm(iimm)}(${reg(rs1)})`;
      break;
    }
    case 0x23: {
      const mn = ["sb", "sh", "sw"][f3];
      if (!mn) break;
      const i = sext(((w >>> 25) << 5) | ((w >>> 7) & 31), 12);
      d.cls = "store"; d.mn = mn; d.imm = i; d.uses = [rs1, rs2]; d.size = [1, 2, 4][f3];
      d.text = `${mn} ${reg(rs2)}, ${imm(i)}(${reg(rs1)})`;
      break;
    }
    case 0x13: {
      let mn = ["addi", "slli", "slti", "sltiu", "xori", "srli", "ori", "andi"][f3];
      let i = iimm;
      if (f3 === 1 || f3 === 5) { i = rs2; if (f3 === 5 && f7 === 0x20) mn = "srai"; }
      d.cls = "alu"; d.mn = mn; d.imm = i; d.uses = [rs1]; d.writes = rd;
      if (mn === "addi" && rd === 0 && rs1 === 0 && i === 0) d.text = "nop";
      else if (mn === "addi" && rs1 === 0) d.text = `li ${reg(rd)}, ${imm(i)}`;
      else if (mn === "addi" && i === 0) d.text = `mv ${reg(rd)}, ${reg(rs1)}`;
      else d.text = `${mn} ${reg(rd)}, ${reg(rs1)}, ${imm(i)}`;
      break;
    }
    case 0x33: {
      let mn = null;
      if (f7 === 0) mn = ["add", "sll", "slt", "sltu", "xor", "srl", "or", "and"][f3];
      else if (f7 === 0x20) mn = { 0: "sub", 5: "sra" }[f3] || null;
      else if (f7 === 1) mn = ["mul", "mulh", "mulhsu", "mulhu", "div", "divu", "rem", "remu"][f3];
      if (!mn) break;
      d.cls = f7 === 1 ? "mul" : "alu"; d.mn = mn; d.uses = [rs1, rs2]; d.writes = rd;
      d.text = (mn === "sub" && rs1 === 0) ? `neg ${reg(rd)}, ${reg(rs2)}` : `${mn} ${reg(rd)}, ${reg(rs1)}, ${reg(rs2)}`;
      break;
    }
    case 0x0f:
      d.cls = "fence"; d.mn = "fence"; d.text = "fence"; break;
    case 0x73: {
      if (f3 === 0) {
        const s = { 0x00000073: "ecall", 0x00100073: "ebreak", 0x30200073: "mret", 0x10500073: "wfi", 0x10200073: "sret", 0x00200073: "uret" }[w];
        if (s) { d.cls = "system"; d.mn = s; d.text = s; }
        else if (f7 === 0x09) { d.cls = "system"; d.mn = "sfence.vma"; d.text = "sfence.vma"; }
        break;
      }
      const mn = [null, "csrrw", "csrrs", "csrrc", null, "csrrwi", "csrrsi", "csrrci"][f3];
      if (!mn) break;
      const c = w >>> 20, cn = csrName(c);
      d.cls = "csr"; d.mn = mn; d.csr = c; d.writes = rd; d.uses = f3 < 4 ? [rs1] : []; d.zimm = rs1;
      if (mn === "csrrw" && rd === 0) d.text = `csrw ${cn}, ${reg(rs1)}`;
      else if (mn === "csrrs" && rs1 === 0) d.text = `csrr ${reg(rd)}, ${cn}`;
      else if (mn === "csrrs" && rd === 0) d.text = `csrs ${cn}, ${reg(rs1)}`;
      else if (mn === "csrrc" && rd === 0) d.text = `csrc ${cn}, ${reg(rs1)}`;
      else if (f3 >= 5) d.text = `${mn} ${reg(rd)}, ${cn}, ${rs1}`;
      else d.text = `${mn} ${reg(rd)}, ${cn}, ${reg(rs1)}`;
      break;
    }
  }
  if (d.writes === 0) d.writes = null;
  return d;
}

// Explication de l'effet, en français, avec les valeurs des registres avant l'instruction (regs) quand on les a.
function explain(d, regs) {
  if (EN) return explainEn(d, regs);
  const R = (i) => regs ? `${reg(i)} = 0x${hex(regs[i])}` : reg(i);
  const addr = (i, k) => regs ? ` (adresse 0x${hex((regs[i] + k) >>> 0)})` : "";
  switch (d.mn) {
    case "lui": return `Charge une constante dans les bits hauts : ${reg(d.rd)} ← 0x${hex(d.imm)}.`;
    case "auipc": return `${reg(d.rd)} ← pc + 0x${hex(d.imm)} (adresse relative au code).`;
    case "jal": return d.rd ? `Appel : ${reg(d.rd)} ← adresse de retour, saut à 0x${hex(d.target, 4)}.` :
      `Saut inconditionnel à 0x${hex(d.target, 4)}.`;
    case "jalr": return d.rd ? `Appel indirect : saut à ${R(d.rs1)} + ${d.imm}, ${reg(d.rd)} ← adresse de retour.` :
      (d.rs1 === 1 ? `Retour de fonction : saut à l'adresse dans ra${regs ? " (0x" + hex(regs[1]) + ")" : ""}.` :
        `Saut indirect à ${R(d.rs1)} + ${d.imm}.`);
    case "beq": case "bne": case "blt": case "bge": case "bltu": case "bgeu": {
      const c = { beq: "=", bne: "≠", blt: "<", bge: "≥", bltu: "< (non signé)", bgeu: "≥ (non signé)" }[d.mn];
      return `Branchement : si ${R(d.rs1)} ${c} ${R(d.rs2)}, saut à 0x${hex(d.target, 4)}.`;
    }
    case "lb": case "lh": case "lw": case "lbu": case "lhu":
      return `Lecture mémoire de ${d.size} octet${d.size > 1 ? "s" : ""} : ${reg(d.rd)} ← mémoire[${reg(d.rs1)} + ${d.imm}]${addr(d.rs1, d.imm)}.`;
    case "sb": case "sh": case "sw":
      return `Écriture mémoire de ${d.size} octet${d.size > 1 ? "s" : ""} : mémoire[${reg(d.rs1)} + ${d.imm}]${addr(d.rs1, d.imm)} ← ${R(d.rs2)}.`;
    case "mul": case "mulh": case "mulhsu": case "mulhu":
      return `Multiplication (extension M) : ${reg(d.rd)} ← ${R(d.rs1)} × ${R(d.rs2)}${d.mn === "mul" ? " (32 bits bas)" : " (32 bits hauts)"}.`;
    case "div": case "divu": case "rem": case "remu":
      return `${d.mn.startsWith("div") ? "Division" : "Reste"} (extension M) : ${reg(d.rd)} ← ${R(d.rs1)} ${d.mn.startsWith("div") ? "÷" : "mod"} ${R(d.rs2)}.`;
    case "ecall": return "Appel système : trap vers le noyau (cause 8 en mode U, 11 en mode M), pc ← mtvec.";
    case "ebreak": return "Point d'arrêt : trap de cause 3.";
    case "mret": return "Retour de trap : pc ← mepc, le mode redevient celui d'avant le trap (MPP).";
    case "wfi": return "Attente d'interruption (sans effet sur ce processeur).";
    case "sret": case "uret": case "sfence.vma": return "Instruction d'un mode que ce processeur n'a pas (S ; N pour uret, retirée de l'ISA) : instruction illégale, trap de cause 2 avec mtval = 0 (depuis isa-conf2 ; avant, sfence.vma et uret étaient sans effet).";
    case "fence": return "Barrière mémoire (sans effet sur ce processeur à un seul cœur).";
    case "csrrw": case "csrrs": case "csrrc": case "csrrwi": case "csrrsi": case "csrrci": {
      const v = { csrrw: "remplacé par", csrrs: "bits mis à 1 par", csrrc: "bits mis à 0 par",
        csrrwi: "remplacé par", csrrsi: "bits mis à 1 par", csrrci: "bits mis à 0 par" }[d.mn];
      const src = d.mn.endsWith("i") ? String(d.zimm) : R(d.rs1);
      const rd = d.rd ? `${reg(d.rd)} ← ancienne valeur de ${csrName(d.csr)} ; ` : "";
      return `Registre de contrôle (Zicsr) : ${rd}${csrName(d.csr)} ${v} ${src}.`;
    }
  }
  if (d.cls === "alu") {
    const ops = { add: "+", sub: "−", xor: "xor", or: "or", and: "and", sll: "<<", srl: ">> (logique)", sra: ">> (arithmétique)",
      slt: "< (1 ou 0)", sltu: "< non signé (1 ou 0)", addi: "+", xori: "xor", ori: "or", andi: "and", slli: "<<",
      srli: ">> (logique)", srai: ">> (arithmétique)", slti: "< (1 ou 0)", sltiu: "< non signé (1 ou 0)" };
    if (d.text.startsWith("li ")) return `Constante : ${reg(d.rd)} ← ${d.imm}.`;
    if (d.text.startsWith("mv ")) return `Copie : ${reg(d.rd)} ← ${R(d.rs1)}.`;
    if (d.text === "nop") return "Aucune opération.";
    const b = d.uses.length === 2 ? R(d.rs2) : String(d.imm);
    return `Calcul (ALU) : ${reg(d.rd)} ← ${R(d.rs1)} ${ops[d.mn] || d.mn} ${b}.`;
  }
  return "Mot non reconnu comme instruction RV32IM/Zicsr.";
}

function explainEn(d, regs) {
  const R = (i) => regs ? `${reg(i)} = 0x${hex(regs[i])}` : reg(i);
  const addr = (i, k) => regs ? ` (address 0x${hex((regs[i] + k) >>> 0)})` : "";
  switch (d.mn) {
    case "lui": return `Loads a constant into the upper bits: ${reg(d.rd)} ← 0x${hex(d.imm)}.`;
    case "auipc": return `${reg(d.rd)} ← pc + 0x${hex(d.imm)} (address relative to the code).`;
    case "jal": return d.rd ? `Call: ${reg(d.rd)} ← return address, jump to 0x${hex(d.target, 4)}.` :
      `Unconditional jump to 0x${hex(d.target, 4)}.`;
    case "jalr": return d.rd ? `Indirect call: jump to ${R(d.rs1)} + ${d.imm}, ${reg(d.rd)} ← return address.` :
      (d.rs1 === 1 ? `Function return: jump to the address in ra${regs ? " (0x" + hex(regs[1]) + ")" : ""}.` :
        `Indirect jump to ${R(d.rs1)} + ${d.imm}.`);
    case "beq": case "bne": case "blt": case "bge": case "bltu": case "bgeu": {
      const c = { beq: "=", bne: "≠", blt: "<", bge: "≥", bltu: "< (unsigned)", bgeu: "≥ (unsigned)" }[d.mn];
      return `Branch: if ${R(d.rs1)} ${c} ${R(d.rs2)}, jump to 0x${hex(d.target, 4)}.`;
    }
    case "lb": case "lh": case "lw": case "lbu": case "lhu":
      return `Memory read of ${d.size} byte${d.size > 1 ? "s" : ""}: ${reg(d.rd)} ← memory[${reg(d.rs1)} + ${d.imm}]${addr(d.rs1, d.imm)}.`;
    case "sb": case "sh": case "sw":
      return `Memory write of ${d.size} byte${d.size > 1 ? "s" : ""}: memory[${reg(d.rs1)} + ${d.imm}]${addr(d.rs1, d.imm)} ← ${R(d.rs2)}.`;
    case "mul": case "mulh": case "mulhsu": case "mulhu":
      return `Multiplication (M extension): ${reg(d.rd)} ← ${R(d.rs1)} × ${R(d.rs2)}${d.mn === "mul" ? " (low 32 bits)" : " (high 32 bits)"}.`;
    case "div": case "divu": case "rem": case "remu":
      return `${d.mn.startsWith("div") ? "Division" : "Remainder"} (M extension): ${reg(d.rd)} ← ${R(d.rs1)} ${d.mn.startsWith("div") ? "÷" : "mod"} ${R(d.rs2)}.`;
    case "ecall": return "System call: trap to the kernel (cause 8 in U mode, 11 in M mode), pc ← mtvec.";
    case "ebreak": return "Breakpoint: trap with cause 3.";
    case "mret": return "Return from trap: pc ← mepc, the mode goes back to the one before the trap (MPP).";
    case "wfi": return "Wait for interrupt (no effect on this processor).";
    case "sret": case "uret": case "sfence.vma": return "Instruction of a mode this processor does not have (S; N for uret, withdrawn from the ISA): illegal instruction, trap of cause 2 with mtval = 0 (since isa-conf2; before, sfence.vma and uret had no effect).";
    case "fence": return "Memory fence (no effect on this single-core processor).";
    case "csrrw": case "csrrs": case "csrrc": case "csrrwi": case "csrrsi": case "csrrci": {
      const v = { csrrw: "replaced by", csrrs: "bits set by", csrrc: "bits cleared by",
        csrrwi: "replaced by", csrrsi: "bits set by", csrrci: "bits cleared by" }[d.mn];
      const src = d.mn.endsWith("i") ? String(d.zimm) : R(d.rs1);
      const rd = d.rd ? `${reg(d.rd)} ← old value of ${csrName(d.csr)}; ` : "";
      return `Control register (Zicsr): ${rd}${csrName(d.csr)} ${v} ${src}.`;
    }
  }
  if (d.cls === "alu") {
    const ops = { add: "+", sub: "−", xor: "xor", or: "or", and: "and", sll: "<<", srl: ">> (logical)", sra: ">> (arithmetic)",
      slt: "< (1 or 0)", sltu: "< unsigned (1 or 0)", addi: "+", xori: "xor", ori: "or", andi: "and", slli: "<<",
      srli: ">> (logical)", srai: ">> (arithmetic)", slti: "< (1 or 0)", sltiu: "< unsigned (1 or 0)" };
    if (d.text.startsWith("li ")) return `Constant: ${reg(d.rd)} ← ${d.imm}.`;
    if (d.text.startsWith("mv ")) return `Copy: ${reg(d.rd)} ← ${R(d.rs1)}.`;
    if (d.text === "nop") return "No operation.";
    const b = d.uses.length === 2 ? R(d.rs2) : String(d.imm);
    return `Computation (ALU): ${reg(d.rd)} ← ${R(d.rs1)} ${ops[d.mn] || d.mn} ${b}.`;
  }
  return "Word not recognised as an RV32IM/Zicsr instruction.";
}

// ---------------------------------------------------------------------------------------------------------
// Mode débutant : rôle des registres, valeurs en décimal, et ce que fait l'instruction dit en français.
const REG_ROLES = EN ? { zero: "always 0", ra: "return address", sp: "stack pointer", gp: "global pointer", tp: "thread pointer" } :
  { zero: "toujours 0", ra: "adresse de retour", sp: "pointeur de pile", gp: "pointeur global", tp: "pointeur de tâche" };
const REG_KINDS = EN ? { t: "temporary", s: "saved", a: "argument or result" } : { t: "temporaire", s: "sauvegardé", a: "argument ou résultat" };
function regRole(i) { const n = ABI[i]; return REG_ROLES[n] || REG_KINDS[n[0]] || ""; }
function dec(v) { const s = v | 0; return (Math.abs(s) < 1e6 ? s : v >>> 0).toLocaleString(EN ? "en-US" : "fr-FR"); }
// valeur d'un registre pour un débutant : une adresse connue est nommée, un caractère placé dans les bits 23..16
// (ce que le port de sortie attend) est montré comme tel, le reste en décimal
function decv(v) {
  v >>>= 0;
  if (v === 0x1001200c) return EN ? "the address of the output port" : "l'adresse du port de sortie";
  if (v >= 0x10012000 && v < 0x10013000) return EN ? "an address in the output port's area" : "une adresse de la zone du port de sortie";
  const ch = v >>> 16;
  if (v && (v & 0xff00ffff) === 0 && ch >= 32 && ch < 127)
    return EN ? `${dec(v)}, that is “${String.fromCharCode(ch)}” in bits 23..16` : `${dec(v)}, soit « ${String.fromCharCode(ch)} » dans les bits 23..16`;
  return dec(v);
}
// signification courte d'une valeur, pour la grille des registres (vide si rien de particulier)
function valHint(v) {
  v >>>= 0;
  if (v === 0x1001200c) return EN ? "address of the output port" : "adresse du port de sortie";
  if (v >= 0x10012000 && v < 0x10013000) return EN ? "output port area" : "zone du port de sortie";
  const ch = v >>> 16;
  if (v && (v & 0xff00ffff) === 0 && ch >= 32 && ch < 127) return EN ? `“${String.fromCharCode(ch)}” in bits 23..16` : `« ${String.fromCharCode(ch)} » dans les bits 23..16`;
  return "";
}
// « à » et « de » devant un lieu nommé avec son article (le port → au port, du port)
function aLieu(p) { return p.startsWith("le ") ? "au " + p.slice(3) : p.startsWith("les ") ? "aux " + p.slice(4) : "à " + p; }
function deLieu(p) { return p.startsWith("le ") ? "du " + p.slice(3) : p.startsWith("les ") ? "des " + p.slice(4) : "de " + p; }
const CSR_ROLES = EN ? { mstatus: "processor status", misa: "processor description", mtvec: "address of the trap handler",
  mepc: "address of the interrupted instruction", mcause: "cause of the last trap", mtval: "faulting value of the last trap",
  mscratch: "kernel's spare slot", mie: "enabled interrupts", mip: "pending interrupts", mhartid: "core number" } : { mstatus: "état du processeur", misa: "description du processeur", mtvec: "adresse du gestionnaire de traps",
  mepc: "adresse de l'instruction interrompue", mcause: "cause du dernier trap", mtval: "valeur fautive du dernier trap",
  mscratch: "case de secours du noyau", mie: "interruptions autorisées", mip: "interruptions en attente", mhartid: "numéro du cœur" };
function csrRole(c) { const n = csrName(c); return CSR_ROLES[n] || (n.startsWith("pmp") ? (EN ? "memory protection" : "protection mémoire") : ""); }
// d : instruction décodée ; regs : registres avant l'instruction (facultatif, pour citer les valeurs) ; ctx.label(a) :
// étiquette du programme à l'adresse a ; ctx.place(a) : nom du lieu en mémoire (« la pile, 8 octets sous le sommet »).
function plain(d, regs, ctx) {
  ctx = ctx || {};
  if (EN) return plainEn(d, regs, ctx);
  const R = (i) => i === 0 ? "0" : regs ? `${reg(i)} (${decv(regs[i])})` : reg(i);
  const where = (t) => {
    const l = ctx.label && ctx.label(t);
    if (l) return `à « ${l} »`;
    const n = ((t - d.pc) | 0) / 4;
    return n === 0 ? "sur place (boucle sans fin)" : n > 0 ? `${n} instruction${n > 1 ? "s" : ""} plus loin` : `${-n} instruction${n < -1 ? "s" : ""} plus haut`;
  };
  const addr = () => regs ? ((regs[d.rs1] + (d.imm | 0)) >>> 0) : null;
  // lieu d'un accès mémoire : nommé si l'on connaît les registres, sinon l'adresse calculée
  const loc = (pre) => { const a = addr(); if (a !== null && ctx.place) return `${pre} ${ctx.place(a)}`;
    return d.imm ? `à l'adresse ${reg(d.rs1)} + ${d.imm}` : `à l'adresse contenue dans ${reg(d.rs1)}`; };
  const size = { 1: "un octet", 2: "deux octets", 4: "un mot de 4 octets" }[d.size];
  switch (d.mn) {
    case "lui": return `mettre ${dec(d.imm)} dans ${reg(d.rd)}` + ((d.imm >>> 0) === 0x10012000 ? " (début de la zone du port de sortie)" : " (partie haute d'une grande valeur)");
    case "auipc": return `calculer dans ${reg(d.rd)} une adresse proche de cette instruction`;
    case "jal": return d.rd === 0 ? `sauter ${where(d.target)}` : `appeler la fonction ${where(d.target).replace(/^à /, "")}`;
    case "jalr": return d.text === "ret" ? "revenir à la fonction appelante" : d.rd === 0 ? `sauter à l'adresse contenue dans ${reg(d.rs1)}` : `appeler la fonction dont l'adresse est dans ${reg(d.rs1)}`;
    case "beq": case "bne": case "blt": case "bge": case "bltu": case "bgeu": {
      const c = { beq: "=", bne: "≠", blt: "<", bge: "≥", bltu: "< (sans signe)", bgeu: "≥ (sans signe)" }[d.mn];
      return `si ${R(d.rs1)} ${c} ${R(d.rs2)}, sauter ${where(d.target)}`;
    }
    case "lb": case "lh": case "lw": case "lbu": case "lhu": return `lire ${size} en mémoire ${loc("dans")}, et le mettre dans ${reg(d.rd)}`;
    case "sb": case "sh": case "sw": {
      const a = addr();
      if (a === 0x1001200c && regs) { const ch = (regs[d.rs2] >>> 16) & 0xff; return `envoyer ${ch >= 32 && ch < 127 ? `la lettre « ${String.fromCharCode(ch)} »` : ch === 10 ? "un retour à la ligne" : `l'octet ${ch}`} au port de sortie`; }
      return `écrire ${R(d.rs2)} en mémoire (${size}) ${loc("dans")}`;
    }
    case "addi":
      if (d.text === "nop") return "ne rien faire";
      if (d.text.startsWith("li ")) return `mettre ${dec(d.imm)} dans ${reg(d.rd)}`;
      if (d.text.startsWith("mv ")) return `copier ${R(d.rs1)} dans ${reg(d.rd)}`;
      if (d.rd === d.rs1) return d.imm >= 0 ? `ajouter ${dec(d.imm)} à ${R(d.rd)}` : `retirer ${dec(-d.imm)} de ${R(d.rd)}`;
      return `${reg(d.rd)} = ${R(d.rs1)} + ${dec(d.imm)}`;
    case "add": return `${reg(d.rd)} = ${R(d.rs1)} + ${R(d.rs2)}`;
    case "sub": return `${reg(d.rd)} = ${R(d.rs1)} − ${R(d.rs2)}`;
    case "mul": return `${reg(d.rd)} = ${R(d.rs1)} × ${R(d.rs2)} (multiplication)`;
    case "mulh": case "mulhsu": case "mulhu": return `${reg(d.rd)} = partie haute de ${R(d.rs1)} × ${R(d.rs2)}`;
    case "div": case "divu": return `${reg(d.rd)} = ${R(d.rs1)} ÷ ${R(d.rs2)} (division entière)`;
    case "rem": case "remu": return `${reg(d.rd)} = reste de ${R(d.rs1)} ÷ ${R(d.rs2)}`;
    case "slli": case "sll": return `${reg(d.rd)} = ${R(d.rs1)} décalé vers la gauche de ${d.mn === "slli" ? d.imm + " bits (× " + dec(2 ** d.imm) + ")" : R(d.rs2) + " bits"}`;
    case "srli": case "srai": case "srl": case "sra": return `${reg(d.rd)} = ${R(d.rs1)} décalé vers la droite de ${d.mn.endsWith("i") ? d.imm + " bits (÷ " + dec(2 ** d.imm) + ")" : R(d.rs2) + " bits"}`;
    case "andi": case "and": return `${reg(d.rd)} = ${R(d.rs1)} ET ${d.mn === "andi" ? dec(d.imm) : R(d.rs2)} (bit à bit)`;
    case "ori": case "or": return `${reg(d.rd)} = ${R(d.rs1)} OU ${d.mn === "ori" ? dec(d.imm) : R(d.rs2)} (bit à bit)`;
    case "xori": case "xor": return `${reg(d.rd)} = ${R(d.rs1)} OU exclusif ${d.mn === "xori" ? dec(d.imm) : R(d.rs2)} (bit à bit)`;
    case "slti": case "sltiu": case "slt": case "sltu": return `${reg(d.rd)} = 1 si ${R(d.rs1)} < ${d.mn.startsWith("slti") ? dec(d.imm) : R(d.rs2)}, sinon 0`;
    case "ecall": return "demander un service : trap volontaire (appel système)";
    case "ebreak": return "point d'arrêt : trap volontaire";
    case "mret": return "revenir du gestionnaire de trap à l'instruction interrompue";
    case "wfi": return "attendre une interruption (sans effet ici)";
    case "sret": case "uret": case "sfence.vma": return "instruction d'un mode que ce processeur n'a pas : trap « instruction illégale »";
    case "fence": return "barrière mémoire (sans effet sur ce processeur)";
    case "csrrw": case "csrrs": case "csrrc": case "csrrwi": case "csrrsi": case "csrrci": {
      const n = csrName(d.csr), role = csrRole(d.csr), what = `le registre de contrôle ${n}${role ? ` (${role})` : ""}`;
      if (d.text.startsWith("csrr ")) return `lire ${what} dans ${reg(d.rd)}`;
      if (d.text.startsWith("csrw ")) return `écrire ${R(d.rs1)} dans ${what}`;
      return `modifier ${what}` + (d.rd ? `, ancienne valeur dans ${reg(d.rd)}` : "");
    }
  }
  return "ce mot n'est pas une instruction : trap « instruction illégale »";
}
// la même chose en anglais ; ctx.place(a) rend alors « the stack, 8 bytes below its top »
function plainEn(d, regs, ctx) {
  const R = (i) => i === 0 ? "0" : regs ? `${reg(i)} (${decv(regs[i])})` : reg(i);
  const where = (t) => {
    const l = ctx.label && ctx.label(t);
    if (l) return `to “${l}”`;
    const n = ((t - d.pc) | 0) / 4;
    return n === 0 ? "to itself (endless loop)" : n > 0 ? `${n} instruction${n > 1 ? "s" : ""} ahead` : `${-n} instruction${n < -1 ? "s" : ""} back`;
  };
  const addr = () => regs ? ((regs[d.rs1] + (d.imm | 0)) >>> 0) : null;
  const loc = (pre) => { const a = addr(); if (a !== null && ctx.place) return `${pre} ${ctx.place(a)}`;
    return d.imm ? `at address ${reg(d.rs1)} + ${d.imm}` : `at the address held in ${reg(d.rs1)}`; };
  const size = { 1: "a byte", 2: "two bytes", 4: "a 4-byte word" }[d.size];
  switch (d.mn) {
    case "lui": return `put ${dec(d.imm)} in ${reg(d.rd)}` + ((d.imm >>> 0) === 0x10012000 ? " (start of the output port's area)" : " (upper part of a large value)");
    case "auipc": return `compute in ${reg(d.rd)} an address close to this instruction`;
    case "jal": return d.rd === 0 ? `jump ${where(d.target)}` : `call the function ${where(d.target).replace(/^to /, "")}`;
    case "jalr": return d.text === "ret" ? "return to the calling function" : d.rd === 0 ? `jump to the address held in ${reg(d.rs1)}` : `call the function whose address is in ${reg(d.rs1)}`;
    case "beq": case "bne": case "blt": case "bge": case "bltu": case "bgeu": {
      const c = { beq: "=", bne: "≠", blt: "<", bge: "≥", bltu: "< (unsigned)", bgeu: "≥ (unsigned)" }[d.mn];
      return `if ${R(d.rs1)} ${c} ${R(d.rs2)}, jump ${where(d.target)}`;
    }
    case "lb": case "lh": case "lw": case "lbu": case "lhu": return `read ${size} from memory ${loc("in")}, and put it in ${reg(d.rd)}`;
    case "sb": case "sh": case "sw": {
      const a = addr();
      if (a === 0x1001200c && regs) { const ch = (regs[d.rs2] >>> 16) & 0xff; return `send ${ch >= 32 && ch < 127 ? `the letter “${String.fromCharCode(ch)}”` : ch === 10 ? "a line break" : `the byte ${ch}`} to the output port`; }
      return `write ${R(d.rs2)} to memory (${size}) ${loc("in")}`;
    }
    case "addi":
      if (d.text === "nop") return "do nothing";
      if (d.text.startsWith("li ")) return `put ${dec(d.imm)} in ${reg(d.rd)}`;
      if (d.text.startsWith("mv ")) return `copy ${R(d.rs1)} into ${reg(d.rd)}`;
      if (d.rd === d.rs1) return d.imm >= 0 ? `add ${dec(d.imm)} to ${R(d.rd)}` : `subtract ${dec(-d.imm)} from ${R(d.rd)}`;
      return `${reg(d.rd)} = ${R(d.rs1)} + ${dec(d.imm)}`;
    case "add": return `${reg(d.rd)} = ${R(d.rs1)} + ${R(d.rs2)}`;
    case "sub": return `${reg(d.rd)} = ${R(d.rs1)} − ${R(d.rs2)}`;
    case "mul": return `${reg(d.rd)} = ${R(d.rs1)} × ${R(d.rs2)} (multiplication)`;
    case "mulh": case "mulhsu": case "mulhu": return `${reg(d.rd)} = upper part of ${R(d.rs1)} × ${R(d.rs2)}`;
    case "div": case "divu": return `${reg(d.rd)} = ${R(d.rs1)} ÷ ${R(d.rs2)} (integer division)`;
    case "rem": case "remu": return `${reg(d.rd)} = remainder of ${R(d.rs1)} ÷ ${R(d.rs2)}`;
    case "slli": case "sll": return `${reg(d.rd)} = ${R(d.rs1)} shifted left by ${d.mn === "slli" ? d.imm + " bits (× " + dec(2 ** d.imm) + ")" : R(d.rs2) + " bits"}`;
    case "srli": case "srai": case "srl": case "sra": return `${reg(d.rd)} = ${R(d.rs1)} shifted right by ${d.mn.endsWith("i") ? d.imm + " bits (÷ " + dec(2 ** d.imm) + ")" : R(d.rs2) + " bits"}`;
    case "andi": case "and": return `${reg(d.rd)} = ${R(d.rs1)} AND ${d.mn === "andi" ? dec(d.imm) : R(d.rs2)} (bitwise)`;
    case "ori": case "or": return `${reg(d.rd)} = ${R(d.rs1)} OR ${d.mn === "ori" ? dec(d.imm) : R(d.rs2)} (bitwise)`;
    case "xori": case "xor": return `${reg(d.rd)} = ${R(d.rs1)} XOR ${d.mn === "xori" ? dec(d.imm) : R(d.rs2)} (bitwise)`;
    case "slti": case "sltiu": case "slt": case "sltu": return `${reg(d.rd)} = 1 if ${R(d.rs1)} < ${d.mn.startsWith("slti") ? dec(d.imm) : R(d.rs2)}, else 0`;
    case "ecall": return "ask for a service: deliberate trap (system call)";
    case "ebreak": return "breakpoint: deliberate trap";
    case "mret": return "return from the trap handler to the interrupted instruction";
    case "wfi": return "wait for an interrupt (no effect here)";
    case "sret": case "uret": case "sfence.vma": return "instruction of a mode this processor does not have: “illegal instruction” trap";
    case "fence": return "memory fence (no effect on this processor)";
    case "csrrw": case "csrrs": case "csrrc": case "csrrwi": case "csrrsi": case "csrrci": {
      const n = csrName(d.csr), role = csrRole(d.csr), what = `the control register ${n}${role ? ` (${role})` : ""}`;
      if (d.text.startsWith("csrr ")) return `read ${what} into ${reg(d.rd)}`;
      if (d.text.startsWith("csrw ")) return `write ${R(d.rs1)} into ${what}`;
      return `modify ${what}` + (d.rd ? `, old value in ${reg(d.rd)}` : "");
    }
  }
  return "this word is not an instruction: “illegal instruction” trap";
}

if (typeof module !== "undefined") module.exports = { decode, explain, hex, ABI, plain, regRole, dec, decv, aLieu, deLieu };
