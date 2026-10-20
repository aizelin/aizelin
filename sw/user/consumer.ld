/* Partition de consumer : 16 Kio à 0x8000 ; pile au sommet. */
ENTRY(_start)
MEMORY { PART (rwx) : ORIGIN = 0x8000, LENGTH = 0x4000 }
SECTIONS {
  .text : { *(.text.start) *(.text*) } > PART
  .rodata : { *(.rodata*) *(.sdata2*) *(.srodata*) } > PART
  .data : { *(.data*) *(.sdata*) } > PART
  .bss : { *(.bss*) *(.sbss*) *(COMMON) } > PART
  __stack_top = ORIGIN(PART) + LENGTH(PART);
}
