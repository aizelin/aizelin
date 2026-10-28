#@ programme ampoule|Allume et éteint l'ampoule huit fois (bit 23 du port) ; chaque écriture fait aussi avancer le compteur des LED.
#@ attendu \x80\x00\x80\x00\x80\x00\x80\x00\x80\x00\x80\x00\x80\x00\x80\x00fin\n
#@ cycles 10400
# L'octet envoyé vaut 0x80 (ampoule allumée) ou 0x00 (éteinte) : ce ne sont pas des caractères, le terminal du PC
# ne les affiche pas.  Les LED 0 à 5 montrent l'inverse du nombre d'écritures, la LED 7 l'inverse de l'ampoule.
    .text
    .globl _start
_start:
    li    sp, 0x8000
    li    s0, 16
1:  andi  a0, s0, 1
    xori  a0, a0, 1
    slli  a0, a0, 7
    call  putc
    addi  s0, s0, -1
    bnez  s0, 1b
    la    a0, msg
    call  puts
fin:
    j     fin

    .include "lib.s"

    .data
msg:
    .asciz "fin\n"
