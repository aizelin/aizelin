/* L'initialisation commence à l'adresse 0 (vecteur de reset). */
ENTRY(_boot)
SECTIONS { . = 0; .text : { *(.text.boot) } }
