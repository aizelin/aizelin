// Aizelin Lab : désassembleur RV32IM + Zicsr + instructions privilégiées (ecall, ebreak, mret, wfi), et
// explication en français de l'effet de chaque instruction.  Aucune dépendance.
"use strict";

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
  const d = { word: w, op, rd, rs1, rs2, f3, f7, cls: "unknown", text: ".word 0x" + hex(w), uses: [], writes: null };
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
        const s = { 0x00000073: "ecall", 0x00100073: "ebreak", 0x30200073: "mret", 0x10500073: "wfi" }[w];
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

if (typeof module !== "undefined") module.exports = { decode, explain, hex, ABI };
