# Aizelin Lab, programmes nus : sorties sur le port 0x1001200c de system.v.
# Chaque écriture sur ce port allume l'ampoule si le bit 23 vaut 1 (LED 7 = son inverse), fait avancer le compteur
# des LED 0 à 5 et, sur la carte, envoie l'octet des bits 23..16 sur la liaison série (scripts/add-uart.py :
# 10 bits de 27 cycles, un octet écrit pendant une trame en cours est perdu).  putc attend donc la fin de la trame.
# Registres : putc modifie t0, t1, t2 ; putu et puthex modifient aussi t3, t4 ; puts garde tout sauf a0 et t*.

# tours de la boucle d'attente de putc : au moins 270 cycles entre deux écritures (contrôlé par scripts/lab-prog.sh)
    .equ  PAUSE, 64

# putc : envoie l'octet a0.
putc:
    lui   t0, 0x10012
    slli  t1, a0, 16
    sw    t1, 12(t0)
    li    t2, PAUSE
1:  addi  t2, t2, -1
    bnez  t2, 1b
    ret

# puts : envoie la chaîne terminée par un octet nul à l'adresse a0.
puts:
    addi  sp, sp, -8
    sw    ra, 4(sp)
    sw    s0, 0(sp)
    mv    s0, a0
1:  lbu   a0, 0(s0)
    beqz  a0, 2f
    call  putc
    addi  s0, s0, 1
    j     1b
2:  lw    s0, 0(sp)
    lw    ra, 4(sp)
    addi  sp, sp, 8
    ret

# putu : écrit a0 en décimal ; les chiffres viennent de remu et divu (extension M), du dernier au premier.
putu:
    addi  sp, sp, -32
    sw    ra, 28(sp)
    sw    s0, 24(sp)
    mv    s0, sp
    li    t3, 10
1:  remu  t4, a0, t3
    divu  a0, a0, t3
    addi  t4, t4, '0'
    sb    t4, 0(s0)
    addi  s0, s0, 1
    bnez  a0, 1b
2:  addi  s0, s0, -1
    lbu   a0, 0(s0)
    call  putc
    bne   s0, sp, 2b
    lw    s0, 24(sp)
    lw    ra, 28(sp)
    addi  sp, sp, 32
    ret

# puthex : écrit a0 en hexadécimal, huit chiffres.
puthex:
    addi  sp, sp, -16
    sw    ra, 12(sp)
    sw    s0, 8(sp)
    sw    s1, 4(sp)
    mv    s0, a0
    li    s1, 8
1:  srli  a0, s0, 28
    slli  s0, s0, 4
    li    t3, 10
    blt   a0, t3, 2f
    addi  a0, a0, 'a' - 10 - '0'
2:  addi  a0, a0, '0'
    call  putc
    addi  s1, s1, -1
    bnez  s1, 1b
    lw    s1, 4(sp)
    lw    s0, 8(sp)
    lw    ra, 12(sp)
    addi  sp, sp, 16
    ret
