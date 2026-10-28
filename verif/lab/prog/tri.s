#@ programme tri|Trie en mémoire un tableau de dix nombres (tri à bulles : lw, sw, comparaisons) et l'écrit avant et après.
#@ attendu tableau : 42 7 19 3 88 21 5 64 11 30\nen ordre : 3 5 7 11 19 21 30 42 64 88\n
#@ cycles 29800
    .text
    .globl _start
_start:
    li    sp, 0x8000
    la    a0, s_avant
    call  puts
    call  affiche
    # tri à bulles : s0 = nombre de passes restantes ; chaque passe compare les voisins et les échange
    li    s0, 9
1:  la    t0, tab
    mv    t1, s0
2:  lw    t2, 0(t0)
    lw    t3, 4(t0)
    ble   t2, t3, 3f
    sw    t3, 0(t0)
    sw    t2, 4(t0)
3:  addi  t0, t0, 4
    addi  t1, t1, -1
    bnez  t1, 2b
    addi  s0, s0, -1
    bnez  s0, 1b
    la    a0, s_apres
    call  puts
    call  affiche
fin:
    j     fin

# affiche : écrit les dix nombres du tableau séparés par des espaces, puis un retour à la ligne.
affiche:
    addi  sp, sp, -16
    sw    ra, 12(sp)
    sw    s0, 8(sp)
    sw    s1, 4(sp)
    la    s0, tab
    li    s1, 10
1:  lw    a0, 0(s0)
    call  putu
    addi  s0, s0, 4
    addi  s1, s1, -1
    li    a0, ' '
    bnez  s1, 2f
    li    a0, '\n'
2:  call  putc
    bnez  s1, 1b
    lw    s1, 4(sp)
    lw    s0, 8(sp)
    lw    ra, 12(sp)
    addi  sp, sp, 16
    ret

    .include "lib.s"

    .data
tab:
    .word 42, 7, 19, 3, 88, 21, 5, 64, 11, 30
s_avant:
    .asciz "tableau : "
s_apres:
    .asciz "en ordre : "
