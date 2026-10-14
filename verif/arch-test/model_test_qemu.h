// Modèle « QEMU » (machine virt, UART ns16550 en 0x10000000, test finisher en 0x100000) :
// la fin du test imprime la signature (un mot de 8 chiffres hexadécimaux par ligne) puis
// éteint la machine.
#ifndef _COMPLIANCE_MODEL_H
#define _COMPLIANCE_MODEL_H
#include "model_common.h"
#define RVMODEL_HALT                                                 \
  la t0, begin_signature;                                            \
  la t1, end_signature;                                              \
  li t2, 0x10000000;                                                 \
1: bgeu t0, t1, 5f;                                                  \
  lw t3, 0(t0);                                                      \
  li t4, 8;                                                          \
2: srli t5, t3, 28;                                                  \
  li t6, 10;                                                         \
  blt t5, t6, 3f;                                                    \
  addi t5, t5, 39;                                                   \
3: addi t5, t5, 48;                                                  \
  sb t5, 0(t2);                                                      \
  slli t3, t3, 4;                                                    \
  addi t4, t4, -1;                                                   \
  bnez t4, 2b;                                                       \
  li t5, 10;                                                         \
  sb t5, 0(t2);                                                      \
  addi t0, t0, 4;                                                    \
  j 1b;                                                              \
5: li t0, 0x100000;                                                  \
  li t1, 0x5555;                                                     \
  sw t1, 0(t0);                                                      \
6: j 6b;
#endif
