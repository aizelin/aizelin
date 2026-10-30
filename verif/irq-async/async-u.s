#@ programme async-u|interruption du timer à une position asynchrone dans une boucle du mode U, sous la PMP, avec fautes d'accès et ecall : scripts/irq-async.sh
#@ cycles 12000
# Variante de async.s (scripts/irq-async.sh avec PROG=async-u) : la boucle tourne en mode U, sous la PMP (régions de
# verif/lab/prog/pmp.s : code R X, données et pile R W, port R W, le reste interdit), où les interruptions du mode M
# sont toujours permises, MIE n'y comptant pas.  Chaque tour fait un chargement et un rangement refusés par la PMP
# (fautes de cause 5 et 7, que le gestionnaire saute : mepc + 4) et un ecall (cause 8, même traitement) ; le fil du
# timer se lève donc aussi pendant ces traps, ou au moment où l'instruction fautive arrive au retrait.  Après 12 tours,
# un ecall avec a0 = 1 termine le programme (boucle « fin » en mode M).  Le gestionnaire ne modifie que t0 et t1, qu'il
# sauve ; l'interruption (bit 31 de mcause) range mepc et mcause, masque MTIE (le fil reste levé : une seule
# interruption par exécution) et reprend en mode U.  Code à 0, données à 0x1000, pile du mode U sous 0x2000.
    .text
    .globl _start
_start:
    li    sp, 0x8000
    la    t0, gestion
    csrw  mtvec, t0
    li    t0, 0x400
    csrw  pmpaddr0, t0
    li    t0, 0x800
    csrw  pmpaddr1, t0
    li    t0, 0x04004803
    csrw  pmpaddr2, t0
    li    t0, 0x04004804
    csrw  pmpaddr3, t0
    li    t0, 0x0B080B0D
    csrw  pmpcfg0, t0
    li    t0, 0x80
    csrs  mie, t0
    li    t0, 0x1800
    csrc  mstatus, t0
    la    t0, umain
    csrw  mepc, t0
    li    sp, 0x2000
    mret

# programme du mode U
umain:
    la    s0, tab
    li    s1, 0x4000
    li    s2, 3
    li    s3, 0
    li    s4, 12
    li    a0, 0
boucle:
    lw    a1, 0(s0)
    add   a2, a1, s2
    sw    a2, 4(s0)
    lw    a3, 0(s1)
    mul   a4, a2, s2
    sw    a4, 0(s1)
    xor   a5, a4, a1
    ecall
    divu  a6, a5, s2
    addi  s3, s3, 1
    blt   s3, s4, boucle
    li    a0, 1
    ecall
1:  j     1b

# gestionnaire (mode M, mtvec direct).  Interruption (bit 31 de mcause) : mepc et mcause rangés dans vu, MTIE remis à
# 0, reprise à mepc.  ecall avec a0 = 1 : fin.  Autre trap (fautes 5 et 7, ecall) : reprise après l'instruction.
    .align 2
gestion:
    addi  sp, sp, -8
    sw    t0, 0(sp)
    sw    t1, 4(sp)
    la    t1, vu
    csrr  t0, mcause
    bltz  t0, 2f
    li    t1, 8
    bne   t0, t1, 1f
    li    t1, 1
    beq   a0, t1, fin
1:  csrr  t0, mepc
    addi  t0, t0, 4
    csrw  mepc, t0
    j     3f
2:  sw    t0, 4(t1)
    csrr  t0, mepc
    sw    t0, 0(t1)
    li    t0, 0x80
    csrc  mie, t0
3:  lw    t1, 4(sp)
    lw    t0, 0(sp)
    addi  sp, sp, 8
    mret
fin:
    j     fin

    .data
    .align 2
tab:   .word 9, 0
vu:    .word 0, 0
