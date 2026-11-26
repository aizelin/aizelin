# Demarrage nu du verifieur d'empreinte : pile sous le descripteur, puis main ; boucle a la fin.
	.section .text.start
	.globl	_start
_start:
	la	sp, __stack_top
	call	main
_halt:	j	_halt
