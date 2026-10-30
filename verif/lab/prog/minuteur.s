#@ programme minuteur|Interruptions du timer sans accès au CLINT : le banc lève le fil du timer dès le démarrage (mtimecmp = 0, la valeur de reset du CLINT de Sail), et le programme ne fait qu'ouvrir et fermer les interruptions (mie.MTIE, mstatus.MIE). En mode M, l'interruption en attente reste masquée tant que MIE vaut 0, puis elle est prise juste avant l'instruction qui suit l'ouverture (trois fois) ; en mode U, elle est prise dès la première instruction, car MIE n'y compte pas. Le gestionnaire écrit la cause, mepc et le mode d'origine, masque MTIE (le fil reste levé) et reprend à mepc, sans + 4.
#@ attendu MIE = 0 : en attente, masquée\ninterruption 7 en 0000006c, mode M\ninterruption 7 en 0000006c, mode M\ninterruption 7 en 0000006c, mode M\ninterruption 7 en 000000a0, mode U\nmode U : bonjour\ntrap 8 : ecall du mode U\nfin\n
#@ cycles 70900
#@ banc +mtimecmp=0
#@ region-u umain gestion code utilisateur|code exécuté en mode utilisateur, sous la PMP (mêmes régions que pmp.s)
# Le fil du timer (MTIP) vient du comparateur du CLINT (hw/rtl/clint.v), que le banc règle à 0 juste après le reset
# (option +mtimecmp de verif/lab/tb_lab.v, ligne « #@ banc ») : le fil est levé pendant toute l'exécution et le
# programme n'accède jamais au CLINT.  Ce comparateur est hors de la plateforme de la spécification exécutable, où le
# fil est un oracle : la trace se rejoue donc contre la spécification (scripts/spec-check.sh), et contre Sail avec son
# CLINT, dont mtimecmp vaut 0 au reset (scripts/sail-lab.py l'ajoute à la configuration du cœur pour cette trace).
# Une interruption est prise quand MTIE et MTIP valent 1 et que le mode est U,
# ou M avec MIE = 1 ; elle prend la place de l'instruction suivante (mepc = son adresse, mcause = 0x80000007,
# MPIE ← MIE, MIE ← 0, MPP ← mode), et mret reprend à mepc avec MIE ← MPIE.
    .text
    .globl _start
_start:
    li    sp, 0x8000
    la    t0, gestion
    csrw  mtvec, t0
    # PMP du mode U, comme pmp.s : [0, 0x1000) code R X, [0x1000, 0x2000) données et pile R W, le port de sortie R W,
    # le reste interdit (en mode U, sans entrée qui couvre l'adresse, tout accès est refusé, le fetch compris)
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
    # MTIE = 1 avec MIE = 0 : l'interruption du timer est en attente mais masquée en mode M
    li    t0, 0x80
    csrs  mie, t0
    la    a0, s_masquee
    call  puts
    # trois fois : MTIE = 1 (le gestionnaire l'a remis à 0), puis MIE = 1 ; l'interruption prend la place de
    # l'instruction qui suit csrsi (mepc = suite) ; après mret, MIE vaut 1 et MTIE 0 : pas de nouvelle interruption
    li    s1, 3
boucle:
    li    t0, 0x80
    csrs  mie, t0
    csrsi mstatus, 8
suite:
    csrci mstatus, 8
    addi  s1, s1, -1
    bnez  s1, boucle
    # descente en mode U avec MTIE = 1 (MIE vaut 0) : en mode U, les interruptions du mode M sont toujours permises ;
    # elle prend la place de la première instruction du mode U (mepc = umain, MPP = 0)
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
    la    a0, s_u
    call  puts
    ecall
1:  j     1b

# gestionnaire (mode M, mtvec en mode direct).  Interruption (bit 31 de mcause) : « interruption <code> en <mepc>,
# mode <MPP> », puis MTIE ← 0 (le fil du timer reste levé : sans cela, l'interruption serait reprise dès mret) et
# reprise à mepc, l'instruction interrompue ne s'étant pas exécutée.  ecall du mode U (cause 8) : fin du programme.
# Il sauve tous les registres qu'il modifie, t0 à t4 compris (putc, putu, puthex).
    .align 2
gestion:
    addi  sp, sp, -32
    sw    ra, 28(sp)
    sw    a0, 24(sp)
    sw    s0, 20(sp)
    sw    t0, 16(sp)
    sw    t1, 12(sp)
    sw    t2, 8(sp)
    sw    t3, 4(sp)
    sw    t4, 0(sp)
    csrr  s0, mcause
    bgez  s0, 2f
    la    a0, s_irq
    call  puts
    slli  a0, s0, 1
    srli  a0, a0, 1
    call  putu
    la    a0, s_en
    call  puts
    csrr  a0, mepc
    call  puthex
    la    a0, s_mode
    call  puts
    csrr  t0, mstatus
    srli  t0, t0, 11
    andi  t0, t0, 3
    li    a0, 'M'
    bnez  t0, 1f
    li    a0, 'U'
1:  call  putc
    li    a0, '\n'
    call  putc
    li    t0, 0x80
    csrc  mie, t0
    lw    t4, 0(sp)
    lw    t3, 4(sp)
    lw    t2, 8(sp)
    lw    t1, 12(sp)
    lw    t0, 16(sp)
    lw    s0, 20(sp)
    lw    a0, 24(sp)
    lw    ra, 28(sp)
    addi  sp, sp, 32
    mret
2:  la    a0, s_ecall
    call  puts
    la    a0, s_fin
    call  puts
fin:
    j     fin

    .include "lib.s"

    .data
s_masquee: .asciz "MIE = 0 : en attente, masquée\n"
s_irq:     .asciz "interruption "
s_en:      .asciz " en "
s_mode:    .asciz ", mode "
s_u:       .asciz "mode U : bonjour\n"
s_ecall:   .asciz "trap 8 : ecall du mode U\n"
s_fin:     .asciz "fin\n"
