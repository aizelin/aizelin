#@ programme pmp|Mode utilisateur et protection mémoire : en mode machine, le programme découpe la mémoire en quatre régions (PMP, mode TOR) puis descend en mode U ; là il écrit sur le port de sortie (permis), puis tente un rangement et un chargement dans une région interdite (fautes de cause 7 et 5, mtval = l'adresse) et rend la main par ecall (cause 8).
#@ attendu mode M : PMP configurée\nmode U : bonjour\ntrap 7 en 00004000\ntrap 5 en 00004000\ntrap 8 : ecall du mode U\nfin\n
#@ cycles 37900
#@ region-u umain gestion code utilisateur|code exécuté en mode utilisateur, sous la PMP (régions en tête de pmp.s)
# Régions du mode U (pmpcfg0 : un octet par entrée, A = TOR (0x08) | X (4) | W (2) | R (1) ; masque WARL 0x0F0F0F0F
# du cœur : ni NA4, ni NAPOT, ni verrou) ; une entrée TOR couvre [pmpaddr précédent, pmpaddr) :
#   0 : [0, 0x1000)                 code              R X   (0x0D)
#   1 : [0x1000, 0x2000)            données et pile   R W   (0x0B)
#   2 : [0x2000, 0x1001200c)        tout le reste     aucun (0x08)
#   3 : [0x1001200c, 0x10012010)    port de sortie    R W   (0x0B)
# Le mode M n'est pas concerné (aucune entrée verrouillée).  Ce sont les règles que KernelUSys.user_store_confined
# et user_load_confined utilisent pour le noyau vérifié ; ici le programme est nu, seul le théorème du processeur
# (KamiPrivEnd.p4mm_priv_sound) couvre son exécution.
    .text
    .globl _start
_start:
    li    sp, 0x8000
    la    t0, gestion
    csrw  mtvec, t0
    li    t0, 0x400          # 0x1000 / 4 (pmpaddr : adresse divisée par 4)
    csrw  pmpaddr0, t0
    li    t0, 0x800          # 0x2000 / 4
    csrw  pmpaddr1, t0
    li    t0, 0x04004803     # 0x1001200c / 4
    csrw  pmpaddr2, t0
    li    t0, 0x04004804     # 0x10012010 / 4
    csrw  pmpaddr3, t0
    li    t0, 0x0B080B0D
    csrw  pmpcfg0, t0
    la    a0, s_m
    call  puts
    # descente en mode U : MPP = 0 (bits 12 et 11 de mstatus), mepc = umain, mret ; pile du mode U dans la région 1
    li    t0, 0x1800
    csrc  mstatus, t0
    la    t0, umain
    csrw  mepc, t0
    li    sp, 0x2000
    mret

# programme du mode U : le port de sortie est permis (région 3), l'adresse 0x4000 ne l'est pas (région 2)
umain:
    la    a0, s_u
    call  puts
    li    t0, 0x4000
    li    t1, 0x1234
    sw    t1, 0(t0)
    lw    a0, 0(t0)
    ecall
1:  j     1b

# gestionnaire de trap (mode M) : « trap <mcause> en <mtval> » et reprise après l'instruction fautive ; l'ecall du
# mode U termine le programme.  Il sauve tous les registres qu'il modifie, t0 à t4 compris (putc, putu, puthex) :
# le programme du mode U reprend avec ses registres intacts.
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
    li    t0, 8
    beq   s0, t0, 2f
    la    a0, s_trap
    call  puts
    mv    a0, s0
    call  putu
    la    a0, s_en
    call  puts
    csrr  a0, mtval
    call  puthex
    li    a0, '\n'
    call  putc
    csrr  t0, mepc
    addi  t0, t0, 4
    csrw  mepc, t0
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
    .align 2
s_m:     .asciz "mode M : PMP configurée\n"
s_u:     .asciz "mode U : bonjour\n"
s_trap:  .asciz "trap "
s_en:    .asciz " en "
s_ecall: .asciz "trap 8 : ecall du mode U\n"
s_fin:   .asciz "fin\n"
