#@ programme async-trap|interruption du timer à une position asynchrone dans une boucle qui prend des traps (ecall, ebreak) : scripts/irq-async.sh
#@ cycles 10000
# Variante de async.s (scripts/irq-async.sh avec PROG=async-trap) : la boucle prend deux traps synchrones par tour
# (ecall, ebreak ; le gestionnaire les compte et reprend après l'instruction, mepc + 4).  Le fil du timer peut donc se
# lever pendant le gestionnaire d'un trap, où MIE vaut 0 : l'interruption attend et se prend dès mret, à l'instruction
# qui suit le trap ; ou au moment où ecall ou ebreak arrive au retrait : la spécification admet alors l'interruption
# comme le trap (verif/spec/spec_check.ml suit les deux issues), et la lecture de mcause par le gestionnaire les
# départage.  Le gestionnaire ne modifie que t0 et t1, qu'il sauve ; après l'interruption, il masque MTIE (le fil reste
# levé : une seule interruption par exécution).  Code à 0, données à 0x1000, pile sous 0x8000 (verif/lab/prog/link.ld).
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
    li    s2, 5
    li    s3, 0
    li    s4, 12
    li    a3, 0
boucle:
    lw    a0, 0(s0)
    addi  a0, a0, 1
    sw    a0, 0(s0)
    ecall
    mul   t2, a0, s2
    ebreak
    div   t3, t2, s2
    beq   t3, a0, 1f
    addi  a3, a3, 1
1:  csrr  a4, mscratch
    addi  a4, a4, 1
    csrw  mscratch, a4
    addi  s3, s3, 1
    blt   s3, s4, boucle
    sw    a3, 4(s0)
    sw    a4, 8(s0)
fin:
    j     fin

# gestionnaire (mtvec, mode direct).  Trap synchrone (bit 31 de mcause à 0) : compté dans vu + 8, reprise après
# l'instruction.  Interruption : mepc et mcause rangés dans vu, MTIE remis à 0, reprise à mepc.
    .align 2
gestion:
    addi  sp, sp, -8
    sw    t0, 0(sp)
    sw    t1, 4(sp)
    la    t1, vu
    csrr  t0, mcause
    bltz  t0, 1f
    lw    t0, 8(t1)
    addi  t0, t0, 1
    sw    t0, 8(t1)
    csrr  t0, mepc
    addi  t0, t0, 4
    csrw  mepc, t0
    j     2f
1:  sw    t0, 4(t1)
    csrr  t0, mepc
    sw    t0, 0(t1)
    li    t0, 0x80
    csrc  mie, t0
2:  lw    t1, 4(sp)
    lw    t0, 0(sp)
    addi  sp, sp, 8
    mret

    .data
    .align 2
tab:   .word 7, 0, 0
vu:    .word 0, 0, 0
