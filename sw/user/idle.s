# Troisième processus (N = 3) : cède la main indéfiniment, sans endpoint, sans pile.
# Code à 0x1C00 (région R-X [0x1C00, 0x1E00) de sa PMP) ; sa pile [0x6000, 0x7000) n est pas utilisée.
	.section .text.start
	.globl	_start
_start:
	li	a7, 0
	ecall
	j	_start
