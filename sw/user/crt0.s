# Démarrage d'un processus : pile en haut de sa partition (symbole du script d'édition de liens),
# puis main ; si main revient, on cède la main indéfiniment.
	.section .text.start
	.globl	_start
_start:
	la	sp, __stack_top
	call	main
1:	li	a7, 0
	ecall
	j	1b
