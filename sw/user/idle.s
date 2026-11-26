# Troisième processus (N = 3) : cède la main indéfiniment, sans endpoint, sans pile.
# Code à 0x1C00 (région R-X [0x1C00, 0x1E00) de sa PMP) ; sa pile n est pas utilisée.
# Deux sites ecall (0x1C04, 0x1C0C), donc deux points de reprise (0x1C08, 0x1C10) : le pc seul distingue
# les deux tours de la boucle (mesure de l'automate de proofs/kernel/KOut.v).
	.section .text.start
	.globl	_start
_start:
	li	a7, 0
	ecall
	li	a7, 0
	ecall
	j	_start
