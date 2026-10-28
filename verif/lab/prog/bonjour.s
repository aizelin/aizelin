#@ programme bonjour|Écrit « Bonjour, Aizelin ! » octet par octet sur le port de sortie : chargements d'octets, boucle, appels.
#@ attendu Bonjour, Aizelin !\n
#@ cycles 10400
    .text
    .globl _start
_start:
    li    sp, 0x8000
    la    a0, msg
    call  puts
fin:
    j     fin

    .include "lib.s"

    .data
msg:
    .asciz "Bonjour, Aizelin !\n"
