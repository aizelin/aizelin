// Recoupement de WFI en mode Utilisateur (et en mode Machine) entre le modèle officiel Sail (configuration du cœur), la spécification extraite de Coq,
// le matériel (Verilator) et QEMU (docs/spec-sail-preuve-cadrage.md §5 septies, WFI).
// Lancé comme un test d'architecture : EXTS="" EXTRA=verif/sail/wfi-u.S SAIL=… SPEC_RUN=… scripts/arch-test.sh ; les signatures
// (hw.sig, spec.sig, sail.sig, qemu.sig) sont ensuite lues telles quelles (le compte rendu « DIFF » de arch-test.sh est attendu).
// Trois mots par cas : (cause du trap levé par wfi, ou 0xdeadbeef s'il n'y en a pas ; mtval ; adresse de la trappe relative au wfi, 0 s'il n'y a pas de trap).
//   cas 1 : passage en mode U, mstatus.TW = 0, wfi
//   cas 2 : passage en mode U, mstatus.TW = 1, wfi
//   cas 3 : mode M, wfi (témoin : retiré sans effet partout) : (0xdeadbeef, 0, 0)
// La PMP est ouverte à tout l'espace (entrée 0 en TOR, RWX : le cœur ne gère pas NAPOT) pour que le mode U puisse chercher ses instructions.  Le code U ne touche à aucun registre s2-s5 :
// le gestionnaire de trap (mode M) y range la cause, mtval et mepc ; l'ecall final du code U rend la main au mode M.
#include "model_test.h"

#define UCASE(TWSET)                                                  \
  li s3, 0xdeadbeef; li s4, 0; li s5, 0;                              \
  la s2, 9f;                                                          \
  li t0, (3 << 11); csrc mstatus, t0;                                 \
  li t0, (1 << 21); TWSET mstatus, t0;                                \
  la t0, 8f; csrw mepc, t0;                                           \
  mret;                                                               \
8: wfi;                                                               \
  ecall;                                                              \
9: la t0, 8b; beqz s5, 7f; sub s5, s5, t0;                           \
7: sw s3, 0(s1); sw s4, 4(s1); sw s5, 8(s1); addi s1, s1, 12

  .section .text.init
  .globl rvtest_entry_point
rvtest_entry_point:
  la t0, handler
  csrw mtvec, t0
  la s1, begin_signature
  // PMP : toute la mémoire, RWX (TOR), pour le mode U
  li t0, -1
  csrw pmpaddr0, t0
  li t0, 0x0f
  csrw pmpcfg0, t0
  UCASE(csrc)                                  // 1  mode U, TW = 0
  UCASE(csrs)                                  // 2  mode U, TW = 1
  li t0, (1 << 21); csrc mstatus, t0
  li s3, 0xdeadbeef; li s4, 0; li s5, 0
  wfi                                          // 3  mode M
  sw s3, 0(s1); sw s4, 4(s1); sw s5, 8(s1); addi s1, s1, 12
  RVMODEL_HALT

  .align 6
handler:
  csrr t6, mcause
  li t5, 8
  bne t6, t5, 1f
  // ecall du mode U : retour au mode M, au point de reprise s2
  csrw mepc, s2
  li t5, (3 << 11)
  csrs mstatus, t5
  mret
1:
  // trap levé par wfi (ou autre) : on range la cause, mtval et mepc, on saute l'instruction, retour au mode U
  mv s3, t6
  csrr s4, mtval
  csrr s5, mepc
  addi t6, s5, 4
  csrw mepc, t6
  mret

  .data
  RVMODEL_DATA_BEGIN
  .fill 12, 4, 0xdeadbeef
  RVMODEL_DATA_END
  .align 2
scratch:
  .word 0
