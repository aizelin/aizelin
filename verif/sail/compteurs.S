// Recoupement des compteurs mcycle et minstret (et de leurs moitiés hautes, et des compteurs hpm) entre le modèle officiel Sail,
// la spécification extraite de Coq, le matériel (Verilator) et QEMU (docs/spec-sail-preuve-cadrage.md §5 septies).
// Lancé comme un test d'architecture : EXTS="" EXTRA=verif/sail/compteurs.S SAIL=… SPEC_RUN=… scripts/arch-test.sh ; les signatures
// (hw.sig, spec.sig, sail.sig, qemu.sig) sont ensuite lues telles quelles (le compte rendu « DIFF » de arch-test.sh est attendu).
// Chaque cas range deux mots dans la signature : (valeur lue, 0) s'il ne lève rien, (mcause, mtval) s'il lève un trap.
#include "model_test.h"

#define CASE(...) li a0, 0xdeadbeef; li a1, 0; __VA_ARGS__; sw a0, 0(s1); sw a1, 4(s1); addi s1, s1, 8

  .section .text.init
  .globl rvtest_entry_point
rvtest_entry_point:
  la t0, handler
  csrw mtvec, t0
  la s1, begin_signature

  // 1, 2 : écart entre deux lectures successives (le csrr compte pour 1, plus les deux nop)
  CASE(csrr t2, 0xB02; nop; nop; csrr t3, 0xB02; sub a0, t3, t2)   // 1  minstret : écart entre deux lectures
  CASE(csrr t2, 0xB00; nop; nop; csrr t3, 0xB00; sub a0, t3, t2)   // 2  mcycle : écart entre deux lectures
  // 3, 4 : lu 0 ?
  CASE(csrr a0, 0xB02; sltiu a0, a0, 1)   // 3  minstret lu 0 ? (1 si oui)
  CASE(csrr a0, 0xB00; sltiu a0, a0, 1)   // 4  mcycle lu 0 ? (1 si oui)
  // 5 à 8 : écriture ignorée ou non (la valeur est remise à 0 ensuite)
  CASE(li t0, 0x1234; csrw 0xB02, t0; csrr a0, 0xB02; csrw 0xB02, x0)      // 5  minstret := 0x1234 puis lu
  CASE(li t0, 0x1234; csrw 0xB00, t0; csrr a0, 0xB00; csrw 0xB00, x0)      // 6  mcycle := 0x1234 puis lu
  CASE(li t0, -1; csrw 0xB82, t0; csrr a0, 0xB82; csrw 0xB82, x0)          // 7  minstreth := -1 puis lu
  CASE(li t0, -1; csrw 0xB80, t0; csrr a0, 0xB80; csrw 0xB80, x0)          // 8  mcycleh := -1 puis lu
  // 9, 10 : moitiés hautes lues telles quelles
  CASE(csrr a0, 0xB82)                // 9  minstreth
  CASE(csrr a0, 0xB80)                // 10 mcycleh
  // 11 à 14 : compteurs hpm après des instructions, avec et sans sélection d'événement
  CASE(nop; nop; nop; nop; csrr a0, 0xB03)                                  // 11 mhpmcounter3 après quatre nop
  CASE(nop; nop; nop; nop; csrr a0, 0xB83)                                  // 12 mhpmcounter3h
  CASE(li t0, 1; csrw 0x323, t0; nop; nop; nop; nop; csrr a0, 0xB03; csrw 0x323, x0)   // 13 mhpmevent3 := 1 puis mhpmcounter3
  CASE(li t0, 1; csrw 0x323, t0; csrr a0, 0x323; csrw 0x323, x0)            // 14 mhpmevent3 := 1 puis relu
  // 15 : le compteur minstret après une écriture à 0, un addi, puis lu (écart)
  CASE(csrw 0xB02, x0; addi t1, x0, 1; csrr a0, 0xB02)                      // 15 addi ; csrr minstret (après raz)
  RVMODEL_HALT

  .align 6
handler:
  csrr a0, mcause
  csrr a1, mtval
  csrr t6, mepc
  addi t6, t6, 4
  csrw mepc, t6
  mret

  .data
  RVMODEL_DATA_BEGIN
  .fill 40, 4, 0xdeadbeef
  RVMODEL_DATA_END
  .align 2
scratch:
  .word 0
