/* L'initialisation commence à l'adresse 0 (vecteur de reset) ; le bloc final (boot_irq) est à 0xd8, après les
   routines de réglage PMP des deux processus (0x60 et 0x9C). */
ENTRY(_boot)
SECTIONS { . = 0; .text : { *(.text.boot) } . = 0xd8; .text2 : { *(.text.boot2) } }
