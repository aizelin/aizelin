# Initialisation en mode M (point d'entrée : adresse 0) -- code prouvé au niveau ISA (KernelBoot.boot_correct,
# KernelBootRT.boot_RT ; scripts/check-boot.sh compare l'assemblage à boot_words).
# Plan mémoire : voir docs/j6-programmes-utilisateur.md (§ Image du système).
#   0x00D8 bloc final de l amorce (boot_irq : MTIE, MPIE, mret)
#   0x0060 / 0x009C routines de réglage PMP du producteur / du consommateur (C4c, KernelPmpSnip)
#   0x0100 trap_entry (mtvec)   0x01A8 trap_exit   0x0250 tremplin   0x0280 noyau compilé
#   0x0800 bloc {cur, np}   0x0840 contextes   0x0A00 files   0x0A40/50/60 tables
#   0x1000-0x1800 pile du noyau (les arguments de kernel_trap sont à 0x1800)
#   0x2000 producteur   0x3000 consommateur (code, lecture et exécution seulement) ; piles : sommets 0x6000 / 0x8000
# PMP du producteur (le premier processus) ; à chaque sortie du noyau, trap_exit appelle la routine du processus
# qui reprend (mot 0 de son contexte).  Producteur : pmpaddr0..3 = 0x2000, 0x3000, 0x4000, 0x6000 (en mots),
# pmpcfg0 = 0x0B000D00 : entrée 1 TOR R-X [0x2000,0x3000), entrée 3 TOR RW [0x4000,0x6000), entrées 0 et 2 éteintes.
	.section .text.boot
	.globl	_boot
_boot:
	li	t0, 0x100
	csrw	mtvec, t0
	li	t0, 0x840
	csrw	mscratch, t0
	li	t0, 0x2000
	csrw	mepc, t0
	li	t0, 0x800
	csrw	pmpaddr0, t0
	li	t0, 0xC00
	csrw	pmpaddr1, t0
	li	t0, 0x1000
	csrw	pmpaddr2, t0
	li	t0, 0x1800
	csrw	pmpaddr3, t0
	li	t0, 0x0B000D00
	csrw	pmpcfg0, t0
	j	boot_irq
# Fin de l'amorce (interruptions, option (a), tir unique) : au lieu de « csrw mstatus, zero ; mret », saut dans le vide
# laissé après les routines PMP (0xd8, KernelBoot.v) : MTIE = 1 (mie), mstatus = 0 (MPP = U, MIE = MPIE = 0), puis mret
# (en mode U l'interruption est prise quel que soit MIE ; la seule écriture de mstatus de l'image passe par x0).  Le premier trap (ecall ou interruption) désarme le minuteur.
	.section .text.boot2
boot_irq:
	li	t0, 0x80
	csrw	mie, t0
	csrw	mstatus, zero
	mret
