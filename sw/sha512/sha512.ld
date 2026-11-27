/* Verifieur : code et rodata a 0x0000 (reset), pile sous 0x3F00 ; 0x3F00-0x3FFF : descripteur, verdict, empreinte ; charge a 0x4000. */
ENTRY(_start)
MEMORY { CODE (rx) : ORIGIN = 0x0, LENGTH = 0x2000 }
SECTIONS {
  .text : { *(.text.start) *(.text*) } > CODE
  .rodata : { *(.rodata*) *(.sdata2*) *(.srodata*) } > CODE
  .data : { *(.data*) *(.sdata*) } > CODE
  .bss : { *(.bss*) *(.sbss*) *(COMMON) } > CODE
  ASSERT(SIZEOF(.data) + SIZEOF(.bss) == 0, "donnees mutables interdites")
  __stack_top = 0x3F00;
}
