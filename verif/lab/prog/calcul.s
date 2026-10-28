#@ programme calcul|Suite de Fibonacci (additions), puis factorielles de 1 à 12 (mul) écrites en décimal (divu, remu) : l'unité d'exécution et l'extension M.
#@ attendu 1 1 2 3 5 8 13 21 34 55 89 144\n1 2 6 24 120 720 5040 40320 362880 3628800 39916800 479001600\n
#@ cycles 34200
    .text
    .globl _start
_start:
    li    sp, 0x8000
    # Fibonacci : s0, s1 = deux termes consécutifs, s2 = nombre de termes restants
    li    s0, 1
    li    s1, 1
    li    s2, 12
1:  mv    a0, s0
    call  putu
    add   t0, s0, s1
    mv    s0, s1
    mv    s1, t0
    addi  s2, s2, -1
    li    a0, ' '
    bnez  s2, 2f
    li    a0, '\n'
2:  call  putc
    bnez  s2, 1b
    # factorielles : s0 = n, s1 = n!, s2 = dernier n
    li    s0, 1
    li    s1, 1
    li    s2, 12
3:  mul   s1, s1, s0
    mv    a0, s1
    call  putu
    li    a0, ' '
    bne   s0, s2, 4f
    li    a0, '\n'
4:  call  putc
    addi  s0, s0, 1
    ble   s0, s2, 3b
fin:
    j     fin

    .include "lib.s"
