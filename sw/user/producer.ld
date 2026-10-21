/* Producer : code et rodata à 0x2000 (région R-X de la PMP) ; pile dans la région RW (RAM 0x4000-0x8000), sommet à 0x6000. */
ENTRY(_start)
MEMORY { PART (rx) : ORIGIN = 0x2000, LENGTH = 0x1000 }
SECTIONS {
  .text : { *(.text.start) *(.text*) } > PART
  .rodata : { *(.rodata*) *(.sdata2*) *(.srodata*) } > PART
  .data : { *(.data*) *(.sdata*) } > PART
  .bss : { *(.bss*) *(.sbss*) *(COMMON) } > PART
  ASSERT(SIZEOF(.data) + SIZEOF(.bss) == 0, "donnees mutables interdites : la region du code est en lecture seule")
  __stack_top = 0x6000;
}
