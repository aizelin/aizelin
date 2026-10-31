// Catalogue des écarts du cœur d'Aizelin à l'ISA RISC-V mis au jour par le modèle officiel Sail (docs/spec-sail.md),
// avec des cas témoins.  Lancé comme un test d'architecture : EXTRA=verif/sail/ecarts-isa.S scripts/arch-test.sh
// (matériel, QEMU, spécification extraite de Coq avec SPEC_RUN, Sail avec SAIL).
//
// Chaque cas range deux mots dans la signature : (valeur lue, 0) s'il ne lève rien, (mcause, mtval) s'il lève un trap
// (le gestionnaire les range et saute l'instruction fautive).  Avant chaque cas, a0 = 0xdeadbeef et a1 = 0.
//
// Depuis isa-conf (2026-10-28), les écarts des cas 1 à 13, 19, 27 à 40, 42 et 43 sont corrigés dans le matériel et la
// spécification : CSR inexistantes en trap (carte de Sail), CSR existantes sans registre lues 0, MSIP en lecture seule,
// mtvec.MODE et pmpcfg0 légalisés, champs réservés de fence/fence.i ignorés, mtval d'une instruction de 16 bits.  Ce
// qui diffère encore de Sail : mcycle compté par Sail, lu 0 par le cœur (41, écart restant) ; et des choix laissés par l'ISA : mtval à 0 sur un trap d'accès CSR (1 à 5, 16, 17, 38 à 40 : Sail y met le
// mot), mcause WLRL (18), bits hauts de pmpaddr (20), menvcfg.FIOM figé (28).
// Depuis isa-conf2 (2026-10-30), cas 44 à 55 : espace SYSTEM hors Zicsr ; sfence.vma (14), uret (44) et sret en mode M
// (55, que la spécification ne définissait pas) lèvent l'instruction illégale, mtval 0 (Sail y met le mot : même choix
// que pour les traps d'accès CSR).  QEMU 8.2 a le mode S par défaut : le lancer avec QEMU_CPU=rv32,c=false,h=false,s=false.
// isa-conf2 lot B puis C : TW et MPRV écrivables (15) ; cas 56 à 58 : MPRV effectif sur les accès aux données du mode M
// (avec MPP = U, aucune entrée PMP allumée : accès refusé ; avec MPP = M : permis) et conservé par un mret qui reste en
// mode M.  Chaque cas remet MPRV à 0 avant de ranger sa signature.
#include "model_test.h"

#define CASE(...) li a0, 0xdeadbeef; li a1, 0; __VA_ARGS__; sw a0, 0(s1); sw a1, 4(s1); addi s1, s1, 8

  .section .text.init
  .globl rvtest_entry_point
rvtest_entry_point:
  la t0, handler
  csrw mtvec, t0
  la s1, begin_signature
  li t0, 0x1800                       // MPP := M
  csrs mstatus, t0

  // 1 à 6 : CSR inexistantes sur ce cœur (ni N ni S ; compteur de performance non implémenté)
  CASE(.word 0x00002573)              // 1  csrr a0, ustatus (0x000)
  CASE(.word 0x10202573)              // 2  csrr a0, sedeleg (0x102)
  CASE(.word 0x10002573)              // 3  csrr a0, sstatus (0x100)
  CASE(.word 0x10402573)              // 4  csrr a0, sie (0x104)
  CASE(.word 0x14402573)              // 5  csrr a0, sip (0x144)
  CASE(.word 0xB0302573)              // 6  csrr a0, mhpmcounter3 (0xB03)
  // 7 : mip.MSIP posé par instruction CSR (lecture seule dans l'ISA)
  CASE(csrsi mip, 8; csrr a0, mip; csrci mip, 8)
  // 8 : MODE de mtvec (vectorisé non implémenté) : bits bas relus
  CASE(la t0, handler; addi t0, t0, 1; csrw mtvec, t0; csrr a0, mtvec; andi a0, a0, 3; la t0, handler; csrw mtvec, t0)
  // 9 à 12 : fence et fence.i à champs réservés non nuls
  CASE(.word 0x0FF0050F)              // 9  fence iorw, iorw avec rd = a0 (a0 doit rester 0xdeadbeef)
  CASE(.word 0x0FF2800F)              // 10 fence iorw, iorw avec rs1 = x5
  CASE(.word 0x1FF0000F)              // 11 fence avec fm = 0001 (réservé)
  CASE(.word 0x0010150F)              // 12 fence.i avec imm = 1 et rd = a0
  // 13 : instruction illégale codée sur 16 bits (deux bits bas = 01) : mtval
  CASE(.word 0x30200471)
  // 14 : sfence.vma sans mode S
  CASE(.word 0x12000073)
  // 15 : MPRV (bit 17) et TW (bit 21) de mstatus
  CASE(li t0, 0x220000; csrs mstatus, t0; csrr a0, mstatus; csrc mstatus, t0; li t1, 0x220000; and a0, a0, t1)
  // 16 et 17 : traps d'accès CSR : mtval
  CASE(csrr a0, cycle)                // 16 lecture de cycle (compteurs absents)
  CASE(csrw mhartid, x0)              // 17 écriture de mhartid (lecture seule)
  // 18 : mcause (WLRL) écrit avec un code réservé
  CASE(li t0, 0x15; csrw mcause, t0; csrr a0, mcause)
  // 19 : pmpcfg0 avec W sans R (réservé)
  CASE(li t0, 0x0A; csrw pmpcfg0, t0; csrr a0, pmpcfg0; csrw pmpcfg0, x0)
  // 20 : pmpaddr0 au-delà de 32 bits d'adresse physique
  CASE(li t0, -1; csrw pmpaddr0, t0; csrr a0, pmpaddr0; csrw pmpaddr0, x0)
  // témoins : doivent concorder partout
  CASE(csrr a0, misa)                 // 21 misa
  CASE(li t0, 0x123; csrw mepc, t0; csrr a0, mepc)   // 22 mepc (bits bas à 0 sans C)
  CASE(ebreak)                        // 23 ebreak : mcause 3, mtval 0
  CASE(ecall)                         // 24 ecall depuis M : mcause 11
  CASE(.word 0x00000000)              // 25 mot nul : mcause 2, mtval 0
  CASE(.word 0xFFFFFFFF)              // 26 mot illégal de 32 bits : mcause 2, mtval = le mot
  // 27 à 35 (isa-conf) : CSR existantes sans registre dans le cœur : écrites à -1 puis relues
  CASE(li t0, -1; csrw 0x306, t0; csrr a0, 0x306; csrw 0x306, x0)    // 27 mcounteren
  CASE(li t0, -1; csrw 0x30A, t0; csrr a0, 0x30A; csrw 0x30A, x0)    // 28 menvcfg
  CASE(li t0, -1; csrw 0x310, t0; csrr a0, 0x310; csrw 0x310, x0)    // 29 mstatush
  CASE(li t0, -1; csrw 0x31A, t0; csrr a0, 0x31A; csrw 0x31A, x0)    // 30 menvcfgh
  CASE(li t0, -1; csrw 0x323, t0; csrr a0, 0x323; csrw 0x323, x0)    // 31 mhpmevent3
  CASE(li t0, -1; csrw 0xB03, t0; csrr a0, 0xB03; csrw 0xB03, x0)    // 32 mhpmcounter3
  CASE(li t0, -1; csrw 0xB83, t0; csrr a0, 0xB83; csrw 0xB83, x0)    // 33 mhpmcounter3h
  CASE(li t0, -1; csrw 0x3A1, t0; csrr a0, 0x3A1; csrw 0x3A1, x0)    // 34 pmpcfg1 (entrées 4 à 7 absentes)
  CASE(li t0, -1; csrw 0x3B4, t0; csrr a0, 0x3B4; csrw 0x3B4, x0)    // 35 pmpaddr4
  // 36 à 41 (isa-conf) : lectures
  CASE(csrr a0, 0xF11)                // 36 mvendorid
  CASE(csrr a0, 0xF15)                // 37 mconfigptr
  CASE(csrr a0, 0x7A0)                // 38 tselect : inexistante (pas de module de débogage)
  CASE(csrr a0, 0x320)                // 39 mcountinhibit : inexistante dans Sail
  CASE(csrr a0, 0xB01)                // 40 0xB01 : inexistante (mtime n'est pas une CSR)
  CASE(csrr a0, 0xB00; sltiu a0, a0, 1)   // 41 mcycle lu 0 ? (écart restant : Sail compte)
  // 42 et 43 (isa-conf) : légalisations
  CASE(la t0, handler; addi t0, t0, 2; csrw mtvec, t0; csrr a0, mtvec; andi a0, a0, 3; la t0, handler; csrw mtvec, t0)   // 42 mtvec.MODE = 2 (réservé)
  CASE(li t0, 0x0E; csrw pmpcfg0, t0; csrr a0, pmpcfg0; csrw pmpcfg0, x0)   // 43 pmpcfg0 : TOR, W et X sans R
  // 44 à 55 (isa-conf2) : espace SYSTEM hors Zicsr, en mode M ; rd = a0 quand le champ est libre
  CASE(.word 0x00200073)              // 44 uret (extension N retirée)
  CASE(.word 0x22000073)              // 45 hfence.vvma (pas d'hyperviseur)
  CASE(.word 0x0000100F)              // 46 fence.i (témoin ; pas de wfi : QEMU y attend une interruption)
  CASE(.word 0x30208073)              // 47 mret avec rs1 = x1 (champ réservé)
  CASE(.word 0x00300073)              // 48 funct12 = 3, funct3 = 0 (inexistant)
  CASE(.word 0x00000573)              // 49 ecall avec rd = a0
  CASE(.word 0x00100573)              // 50 ebreak avec rd = a0
  CASE(.word 0x10500573)              // 51 wfi avec rd = a0
  CASE(.word 0x12000573)              // 52 sfence.vma avec rd = a0
  CASE(.word 0x00004073)              // 53 funct3 = 4 (réservé)
  CASE(.word 0x7B200073)              // 54 dret (pas de mode débogage)
  CASE(.word 0x10200073)              // 55 sret en mode M (pas de mode S ; la spécification ne la définissait pas)
  // 56 à 58 (isa-conf2, lot C) : MPRV
  CASE(li t0, 0x20000; csrs mstatus, t0; li t1, 0x1800; csrc mstatus, t1; lw a0, 0(zero); csrc mstatus, t0)   // 56 MPP = U : faute de chargement, mtval 0
  CASE(li t3, 0x1234; la t2, scratch; sw t3, 0(t2); li t0, 0x20000; csrs mstatus, t0; li t1, 0x1800; csrs mstatus, t1; lw a0, 0(t2); csrc mstatus, t0)   // 57 MPP = M : permis
  CASE(li t0, 0x20000; csrs mstatus, t0; li t1, 0x1800; csrs mstatus, t1; la t2, 1f; csrw mepc, t2; mret; 1: csrr a0, mstatus; csrc mstatus, t0; li t1, 0x20000; and a0, a0, t1)   // 58 mret vers M : MPRV gardé
  RVMODEL_HALT

  .align 6
handler:
  csrr a0, mcause
  csrr a1, mtval
  csrr t6, mepc
  addi t6, t6, 4
  csrw mepc, t6
  mret

  .data
  RVMODEL_DATA_BEGIN
  .fill 116, 4, 0xdeadbeef
  RVMODEL_DATA_END
  .align 2
scratch:
  .word 0
