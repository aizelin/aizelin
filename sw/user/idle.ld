/* Troisième processus : code à 0x1C00 (R-X), pile [0x6000, 0x7000) (RW, non utilisée). */
ENTRY(_start)
MEMORY { PART (rx) : ORIGIN = 0x1C00, LENGTH = 0x200 }
SECTIONS { .text : { *(.text.start) *(.text*) } > PART }
