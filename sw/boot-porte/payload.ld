/* Charge de test : code a 0x2000 (la memoire d instructions du RTL ne couvre que 0x0000-0x3FFF : un fetch plus haut revient en 0 ; verifieur 0x0000-0x1FFF, charge 0x2000-0x2FFF, pile sous 0x3F00, descripteur 0x3F00-0x3FFF). */
ENTRY(_payload)
MEMORY { PAY (rx) : ORIGIN = 0x2000, LENGTH = 0x1000 }
SECTIONS { .text : { *(.text*) } > PAY }
