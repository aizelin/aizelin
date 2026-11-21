import re
d = str(__import__("pathlib").Path(__file__).resolve().parent.parent / "proofs" / "sail") + "/"
c = open(d + "SailEquivMem.v", encoding="utf-8").read()
a = c.index("  Theorem equiv_LW ")
b = c.index("  Qed.", a) + len("  Qed.")
t = c[a:b]
t = t.replace("Theorem equiv_LW ", "Theorem equiv_LW_U ", 1)
t = t.replace("st cur_privilege = Machine ->", "st cur_privilege = User ->\n    s.(mpmode) = Spec.Machine.User ->", 1)
old = "(forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b\"00\") : mword 2)) ->"
assert t.count(old) == 1
t = t.replace(old, "run (pmpCheck (Physaddr (zero_extend' 34 va)) 4 (Load Data) User) st = Some (None, st) ->")
t = t.replace("intros off va addr Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.", "intros off va addr Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.")
t = t.replace("runm_execute_LW imm rs1 rd st mem reg", "runm_execute_LW_U imm rs1 rd st mem reg")
assert "runm_execute_LW_U" in t

a2 = c.index("  Theorem equiv_SW ")
b2 = c.index("  Qed.", a2) + len("  Qed.")
t2 = c[a2:b2]
t2 = t2.replace("Theorem equiv_SW ", "Theorem equiv_SW_U ", 1)
t2 = t2.replace("st cur_privilege = Machine ->", "st cur_privilege = User ->" + chr(10) + "    s.(mpmode) = Spec.Machine.User ->", 1)
assert t2.count(old) == 1
t2 = t2.replace(old, "run (pmpCheck (Physaddr (zero_extend' 34 va)) 4 (Store Data) User) st = Some (None, st) ->")
t2 = t2.replace("intros off va addr Hrel Hmr Hc Hmp Hal Hp Hm Hw Hpal Hh Hg Hs.", "intros off va addr Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hw Hpal Hh Hg Hs.")
t2 = t2.replace("runm_execute_SW imm rs2 rs1 st mem reg", "runm_execute_SW_U imm rs2 rs1 st mem reg")
assert "runm_execute_SW_U" in t2
hdr = '''(** * Équivalence du modèle Sail et de la spécification pour LW et SW en mode U

    [equiv_LW_U] : comme [SailEquivMem.equiv_LW], mais le privilège courant de Sail est User (et le mode de la machine de la
    spécification aussi), [MPRV] = 0, pas de MMU (le modèle compilé n'a pas l'extension S), et la PMP de Sail est quelconque pourvu
    que [pmpCheck] accepte l'accès : [run (pmpCheck (Physaddr a) 4 (Load Data) User) st = Some (None, st)], que
    [SailPmpRel2.pmpCheck_user_of_pmp_ok] établit sous [pmp_csr_rel] (réglages des deux processus : [SailPmpSys2.sail_p0_data], [sail_p1_data]).  Côté spécification, [pmp_gate] accepte
    l'accès (hypothèse indépendante : [rel] ne relie pas les CSR, voir la portée dans le cadrage).  Les autres hypothèses sont
    celles de [equiv_LW] (adresse alignée sur quatre octets, région PMA lisible, [htif_tohost_base = None], [load_Z] défini).
    Conclusion identique : les deux exécutions réussissent, [rel] et la mémoire de la spécification sont conservés.

    [equiv_SW_U] : de même pour SW (région PMA inscriptible, [run (pmpCheck (Physaddr a) 4 (Store Data) User) st = Some (None, st)],
    [store_bytes 4] rendant [m2]), sous les restrictions de [SailMemUserW.runm_execute_SW_U].

    Axiomes : ceux de [equiv_LW] et [equiv_SW]. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Memory coqutil.Word.Bitwidth coqutil.Word.Bitwidth32 coqutil.Word.LittleEndianList.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Utility.FreeMonad.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv
  Aizelin.Sail.SailBits Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailMemAccess Aizelin.Sail.SailMemAccessW Aizelin.Sail.SailSpecMem
  Aizelin.Sail.SailEquivMem Aizelin.Sail.SailMemUserL2 Aizelin.Sail.SailMemUserW.
Import Defs.
Local Open Scope Z_scope.

Section T.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

'''
open(d + "SailEquivMemU.v", "w", encoding="utf-8").write(hdr + t + "\n\n" + t2 + "\nEnd T.\n")
