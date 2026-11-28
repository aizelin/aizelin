# Relais (N = 3, processus 2) : reçoit sur l'endpoint 0 (venant du producteur) et renvoie sur l'endpoint 1
# (vers le consommateur).  Aucun accès mémoire, aucune pile : tout passe par les registres.
# Code à 0x1C00 (région R-X [0x1C00, 0x1E00) de sa PMP).  recv laisse a1 inchangé si la file est vide :
# on y met d'abord la sentinelle 0xFFFFFFFF.  Pas de yield : chaque ecall rend déjà la main, et un recv sur
# file vide en tient lieu ; le relais suit ainsi le débit du producteur (un caractère tous les deux tours).
# Deux sites ecall : 0x1C0C (recv), 0x1C20 (send) ; points de reprise 0x1C10 et 0x1C24.
	.section .text.start
	.globl	_start
_start:
	li	a1, -1
	li	a0, 0
	li	a7, 2
	ecall			# recv(0) -> a1
	li	t0, -1
	beq	a1, t0, _start
	li	a0, 1
	li	a7, 1
	ecall			# send(1, a1)
	j	_start
