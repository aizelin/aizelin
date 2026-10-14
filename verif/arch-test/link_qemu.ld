/* Même script que link_hw.ld, base 0x80000000 (RAM de la machine virt de QEMU). */
OUTPUT_ARCH("riscv")
ENTRY(rvtest_entry_point)
SECTIONS
{
  . = 0x80000000;
  .text.init : { *(.text.init) }
  .text : { *(.text) }
  . = ALIGN(0x1000);
  .data : { *(.data) }
  .tohost : { *(.tohost) }
  .bss : { *(.bss) }
  _end = .;
}
