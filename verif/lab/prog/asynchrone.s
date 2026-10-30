#@ programme asynchrone|Interruption du timer à un instant fixé par le banc (mtimecmp = N), au milieu d'une suite de chargements et de rangements : le matériel laisse finir chaque accès à la mémoire et prend l'interruption à la première instruction qui n'y accède pas, ce que la spécification permet. Le programme écrit ensuite mepc, ce qu'il désigne, et le tour de boucle où l'interruption est tombée.
#@ attendu interruptions ouvertes, boucle de lw et de sw\ninterruption 7 en 00000050 (calcul : première instruction sans accès mémoire), tour 10\nfin\n
#@ cycles 47750
#@ banc +mtimecmp=46e4
# Interruption asynchrone : les interruptions sont ouvertes (mie.MTIE, mstatus.MIE) avant la boucle, et le banc règle le
# comparateur du CLINT à N (option +mtimecmp de verif/lab/tb_lab.v, ligne « #@ banc ») : le fil du timer se lève au
# cycle N = 18 148 (0x46e4), juste avant le retrait du premier sw du dixième tour.  Le matériel ne remplace jamais un
# chargement ni un rangement par une interruption (scripts/irq-async.sh le mesure sur chaque position d'une boucle) :
# il les laisse finir et prend l'interruption à « calcul », la première instruction sans accès à la mémoire ; la
# spécification le permet (PrivPlatform.sat_step_irq : une interruption en attente peut attendre).  Le gestionnaire
# range mepc, mcause et le numéro du tour, masque MTIE (le fil reste levé) et reprend à mepc.  N dépend du minutage du
# programme : le recalculer s'il change (retrait du premier sw du dixième tour, moins un cycle, sur une exécution sans
# interruption).
# Sail n'a pas le temps du matériel (son CLINT compte les instructions) : pas de ligne « # sail » pour cette trace.
    .text
    .globl _start
_start:
    li    sp, 0x8000
    la    t0, gestion
    csrw  mtvec, t0
    la    a0, s_debut
    call  puts
    li    t0, 0x80
    csrs  mie, t0
    csrsi mstatus, 8
    la    s0, tab
    li    s3, 0
    li    s4, 30
boucle:
    lw    a1, 0(s0)
    sw    a1, 4(s0)
    lw    a2, 4(s0)
    sw    a2, 8(s0)
    lw    a3, 8(s0)
    sw    a3, 12(s0)
calcul:
    add   a4, a1, a3
    addi  s3, s3, 1
    blt   s3, s4, boucle
    # résultats : cause, mepc et ce qu'il désigne, tour
    la    s1, vu
    la    a0, s_irq
    call  puts
    lw    a0, 4(s1)
    slli  a0, a0, 1
    srli  a0, a0, 1
    call  putu
    la    a0, s_en
    call  puts
    lw    a0, 0(s1)
    call  puthex
    lw    t0, 0(s1)
    la    t1, calcul
    la    a0, s_calcul
    beq   t0, t1, 1f
    la    a0, s_autre
1:  call  puts
    la    a0, s_tour
    call  puts
    lw    a0, 8(s1)
    addi  a0, a0, 1
    call  putu
    li    a0, '\n'
    call  putc
    la    a0, s_fin
    call  puts
fin:
    j     fin

# gestionnaire (mtvec, mode direct) : mepc, mcause et le tour (s3) rangés dans vu, MTIE remis à 0, reprise à mepc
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
    sw    s3, 8(t1)
    li    t0, 0x80
    csrc  mie, t0
    lw    t1, 4(sp)
    lw    t0, 0(sp)
    addi  sp, sp, 8
    mret

    .include "lib.s"

    .data
    .align 2
tab:      .word 0x2a, 0, 0, 0
vu:       .word 0, 0, 0
s_debut:  .asciz "interruptions ouvertes, boucle de lw et de sw\n"
s_irq:    .asciz "interruption "
s_en:     .asciz " en "
s_calcul: .asciz " (calcul : première instruction sans accès mémoire)"
s_autre:  .asciz " (pas calcul)"
s_tour:   .asciz ", tour "
s_fin:    .asciz "fin\n"
