#@ programme trap|Exceptions en mode machine : ecall, ebreak, instruction illégale, saut vers une adresse mal alignée ; le gestionnaire lit mcause et repart après l'instruction fautive (mepc + 4, mret). Lit aussi misa, et montre qu'un lw mal aligné ne fait pas de trap.
#@ attendu misa = 40101100\ntrap 11 : ecall\ntrap 3 : ebreak\ntrap 2 : instruction illégale\ntrap 0 : saut mal aligné\nlw en 0x1 : 97000081\nfin\n
#@ cycles 44300
# Un chargement mal aligné n'est pas une exception sur ce cœur : la norme laisse le choix entre faire l'accès et lever
# une exception, et le cœur fait l'accès (comme QEMU et Sail sur les tests misalign-l* de riscv-arch-test) ; lw en
# 0x1 rend les octets 1 à 4 de l'image, 81 00 00 97 (fin de « lui sp, 0x8 », début de « auipc »), soit 0x97000081.
    .text
    .globl _start
_start:
    li    sp, 0x8000
    la    t0, gestion
    csrw  mtvec, t0
    la    a0, s_misa
    call  puts
    csrr  a0, misa
    call  puthex
    li    a0, '\n'
    call  putc
    ecall
    ebreak
    .word 0x00000000
    # saut vers 2 octets plus loin que l'étiquette : cible mal alignée, trap de cause 0 avant le saut ; le
    # gestionnaire repart à l'instruction qui suit jr (mepc + 4)
    la    t0, fin
    addi  t0, t0, 2
    jr    t0
    la    a0, s_lw
    call  puts
    lw    a0, 1(zero)
    call  puthex
    li    a0, '\n'
    call  putc
    la    a0, s_fin
    call  puts
fin:
    j     fin

# gestionnaire de trap (mtvec, mode direct) : écrit « trap <mcause> : <nom> », puis reprend après l'instruction.
    .align 2
gestion:
    addi  sp, sp, -16
    sw    ra, 12(sp)
    sw    a0, 8(sp)
    sw    s0, 4(sp)
    la    a0, s_trap
    call  puts
    csrr  s0, mcause
    mv    a0, s0
    call  putu
    li    a0, ' '
    call  putc
    li    a0, ':'
    call  putc
    li    a0, ' '
    call  putc
    la    t0, noms
    slli  t1, s0, 2
    add   t0, t0, t1
    lw    a0, 0(t0)
    call  puts
    li    a0, '\n'
    call  putc
    csrr  t0, mepc
    addi  t0, t0, 4
    csrw  mepc, t0
    lw    s0, 4(sp)
    lw    a0, 8(sp)
    lw    ra, 12(sp)
    addi  sp, sp, 16
    mret

    .include "lib.s"

    .data
    .align 2
noms:
    .word s_saut, s_autre, s_illegale, s_ebreak, s_autre, s_autre, s_autre, s_autre
    .word s_autre, s_autre, s_autre, s_ecall
s_misa:    .asciz "misa = "
s_trap:    .asciz "trap "
s_lw:      .asciz "lw en 0x1 : "
s_fin:     .asciz "fin\n"
s_ecall:   .asciz "ecall"
s_ebreak:  .asciz "ebreak"
s_illegale: .asciz "instruction illégale"
s_saut:    .asciz "saut mal aligné"
s_autre:   .asciz "autre"
