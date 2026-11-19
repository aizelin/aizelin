ENTRY(gcd)
MEMORY { PART (rx) : ORIGIN = 0x2000, LENGTH = 0x1000 }
SECTIONS {
  .text : { *(.text*) } > PART
  .rodata : { *(.rodata*) *(.sdata2*) *(.srodata*) } > PART
  .data : { *(.data*) *(.sdata*) } > PART
  .bss : { *(.bss*) *(.sbss*) *(COMMON) } > PART
  ASSERT(SIZEOF(.data) + SIZEOF(.bss) == 0, "donnees mutables interdites")
}
