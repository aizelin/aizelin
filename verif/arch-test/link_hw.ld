/* Édition de liens pour le système de démonstration : RAM de 32 Ko à l'adresse 0, le cœur copie
   les 1024 premiers mots (4 Ko) dans sa mémoire programme au démarrage. */
OUTPUT_ARCH("riscv")
ENTRY(rvtest_entry_point)
SECTIONS
{
  . = 0x0;
  .text.init : { *(.text.init) }
  .text : { *(.text) }
  . = ALIGN(0x1000);
  .data : { *(.data) }
  .tohost : { *(.tohost) }
  .bss : { *(.bss) }
  _end = .;
}
