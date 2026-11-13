/* Édition de liens des programmes de test : code à 0x10000, pas de gp (aucune relaxation vers gp). */
ENTRY(ext1)
SECTIONS {
  . = 0x10000;
  .text : { *(.text*) }
  .rodata : { *(.rodata*) *(.srodata*) }
  .data : { *(.data*) *(.sdata*) }
  .bss : { *(.bss*) *(.sbss*) *(COMMON) }
}
