#@ programme async|interruption du timer à une position asynchrone : boucle de toutes les classes d'instructions (scripts/irq-async.sh)
#@ cycles 7000
# Interruptions du timer à une position asynchrone (scripts/irq-async.sh).  Les interruptions sont ouvertes dès le
# départ (mie.MTIE, mstatus.MIE) ; le banc règle le comparateur du CLINT à N (+mtimecmp, verif/lab/tb_lab.v) : le fil
# du timer se lève au cycle N, pendant la boucle, et l'interruption tombe sur l'instruction qui arrive alors au retrait.
# La boucle contient chaque classe d'instructions : chargements (dont un suivi de son usage, et un d'une adresse
# rangée juste avant), rangements, mul/div de l'extension M, branchements pris et non pris, appel et retour, accès à
# une CSR, lui/auipc, opérations entre registres.  Le gestionnaire range mepc et mcause, masque MTIE (le fil reste
# levé : une seule interruption par exécution) et reprend à mepc ; il ne modifie que t0 et t1, qu'il sauve.
# Aucune sortie sur le port : la trace se rejoue contre la spécification (registres, rangements, interruption).
# Code à 0, données à 0x1000, pile sous 0x8000 (verif/lab/prog/link.ld).
    .text
    .globl _start
_start:
    li    sp, 0x8000
    la    t0, gestion
    csrw  mtvec, t0
    li    t0, 0x80
    csrs  mie, t0
    csrsi mstatus, 8
    la    s0, tab
    li    s1, 0x12345
    li    s2, 7
    li    s3, 0
    li    s4, 12
    li    a3, 0
boucle:
    lw    a0, 0(s0)
    addi  a0, a0, 3
    sw    a0, 4(s0)
    lw    a1, 4(s0)
    lbu   a2, 1(s0)
    sb    a2, 8(s0)
    lh    a4, 2(s0)
    sh    a4, 10(s0)
    mul   t2, s1, s2
    mulh  t3, s1, t2
    mulhu t4, t2, s1
    div   t5, t2, s2
    rem   t6, t2, s2
    divu  a5, s1, s2
    remu  a6, s1, s2
    beq   t5, s1, 1f
    addi  a3, a3, 100
1:  andi  t0, s3, 1
    bne   t0, zero, 2f
    addi  a3, a3, 1
2:  jal   ra, ajoute
    csrr  a7, mscratch
    add   a7, a7, a0
    csrw  mscratch, a7
    lui   s5, 0x12345
    auipc s6, 0
    xor   s1, s1, t2
    srli  s1, s1, 3
    or    s1, s1, s5
    sltu  s7, s1, s2
    addi  s3, s3, 1
    blt   s3, s4, boucle
    # fin : registres de la boucle rangés (comparés aussi au bus par la spécification)
    sw    s1, 12(s0)
    sw    a7, 16(s0)
    sw    a3, 20(s0)
fin:
    j     fin

ajoute:
    addi  a3, a3, 1
    ret

# gestionnaire (mtvec, mode direct) : mepc et mcause rangés dans vu, MTIE remis à 0, reprise à mepc
    .align 2
gestion:
    addi  sp, sp, -8
    sw    t0, 0(sp)
    sw    t1, 4(sp)
    la    t1, vu
    csrr  t0, mepc
    sw    t0, 0(t1)
    csrr  t0, mcause
    sw    t0, 4(t1)
    li    t0, 0x80
    csrc  mie, t0
    lw    t1, 4(sp)
    lw    t0, 0(sp)
    addi  sp, sp, 8
    mret

    .data
    .align 2
tab:   .word 0x11223344, 0, 0, 0, 0, 0
vu:    .word 0, 0
