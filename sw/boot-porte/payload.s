# Charge de test : ecrit « Hello payload\n » sur le port, puis boucle. Placee a 0x2000.
	.section .text
	.globl	_payload
_payload:
	li	t0, 0x1001200c
	li	t1, 4718592
	sw	t1, 0(t0)
	li	t1, 6619136
	sw	t1, 0(t0)
	li	t1, 7077888
	sw	t1, 0(t0)
	li	t1, 7077888
	sw	t1, 0(t0)
	li	t1, 7274496
	sw	t1, 0(t0)
	li	t1, 2097152
	sw	t1, 0(t0)
	li	t1, 7340032
	sw	t1, 0(t0)
	li	t1, 6356992
	sw	t1, 0(t0)
	li	t1, 7929856
	sw	t1, 0(t0)
	li	t1, 7077888
	sw	t1, 0(t0)
	li	t1, 7274496
	sw	t1, 0(t0)
	li	t1, 6356992
	sw	t1, 0(t0)
	li	t1, 6553600
	sw	t1, 0(t0)
	li	t1, 655360
	sw	t1, 0(t0)
_end:	j	_end
