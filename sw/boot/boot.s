# Initialisation en mode M (point d'entrée : adresse 0) -- code NON prouvé, relu à la main.
# Plan mémoire : voir docs/j6-programmes-utilisateur.md (§ Image du système).
#   0x0100 trap_entry (mtvec)   0x01A8 trap_exit   0x0240 tremplin   0x0280 noyau compilé
#   0x0800 bloc {cur, np}   0x0840 contextes   0x0A00 files   0x0A40/50/60 tables
#   0x1000-0x1800 pile du noyau (les arguments de kernel_trap sont à 0x1800)
#   0x2000 producteur   0x3000 consommateur (code, lecture et exécution seulement) ; piles : sommets 0x6000 / 0x8000
# PMP (modes OFF/TOR seulement) : entrée 0 [0,0x2000) interdit ; entrée 1 [0x2000,0x4000) R-X (code et
# rodata des programmes utilisateur) ; entrée 2 [0x4000,0x10012000) RW (piles utilisateur dans la RAM) ;
# entrée 3 [0x10012000,0x10013000) RW (port de sortie).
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
	li	t0, 0x1000
	csrw	pmpaddr1, t0
	li	t0, 0x4004800
	csrw	pmpaddr2, t0
	li	t0, 0x4004C00
	csrw	pmpaddr3, t0
	li	t0, 0x0B0B0D08
	csrw	pmpcfg0, t0
	csrw	mstatus, zero
	mret
