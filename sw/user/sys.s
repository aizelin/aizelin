# Appels système du micronoyau (voir docs/j6-programmes-utilisateur.md).
# Convention : numéro dans a7, endpoint dans a0, valeur dans a1 ; `ecall` entre dans le noyau.
# send : a0 = endpoint, a1 = valeur.  Ni retour ni erreur : un envoi refusé est sans effet.
# recv : a0 = endpoint ; le message arrive dans a1 ; file vide ou accès refusé => a1 inchangé,
#        donc on le charge d'abord de la sentinelle 0xFFFFFFFF et on la rend telle quelle.
# yield : ecall avec un numéro inconnu = « Compute id », cède la main au suivant.
	.text
	.globl	sys_send
	.type	sys_send, @function
sys_send:
	li	a7, 1
	ecall
	ret
	.size	sys_send, .-sys_send

	.globl	sys_recv
	.type	sys_recv, @function
sys_recv:
	li	a1, -1
	li	a7, 2
	ecall
	mv	a0, a1
	ret
	.size	sys_recv, .-sys_recv

	.globl	sys_yield
	.type	sys_yield, @function
sys_yield:
	li	a7, 0
	ecall
	ret
	.size	sys_yield, .-sys_yield
