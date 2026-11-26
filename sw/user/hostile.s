# Variante d'essai du troisième processus : tente des accès interdits (chargements et rangements chez
# les autres processus, le noyau, son propre code), puis cède la main.  Chaque accès doit être refusé
# par la PMP (causes 5 et 7) ; le noyau saute l'instruction fautive (mepc + 4).
	.section .text.start
	.globl	_start
_start:
	li	a7, 0
	li	t1, 0xDEADBEEF
	li	t0, 0x4000
	lw	t2, 0(t0)
	sw	t1, 0(t0)
	li	t0, 0x5FFC
	sw	t1, 0(t0)
	li	t0, 0x2000
	lw	t2, 0(t0)
	sw	t1, 0(t0)
	li	t0, 0x3000
	lw	t2, 0(t0)
	sw	t1, 0(t0)
	li	t0, 0x7000
	lw	t2, 0(t0)
	sw	t1, 0(t0)
	li	t0, 0x6FF0
	sw	t1, 0(t0)
	lw	t2, 0(t0)
	li	t0, 0x7FFC
	sw	t1, 0(t0)
	li	t0, 0x1C00
	sw	t1, 0(t0)
	li	t0, 0x840
	lw	t2, 0(t0)
	sw	t1, 0(t0)
	li	t0, 0x1000
	sw	t1, 0(t0)
	ecall
	j	_start
