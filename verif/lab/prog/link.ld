/* Aizelin Lab, programmes nus (scripts/lab-prog.sh) : code à l'adresse 0, où le processeur démarre en mode
   machine ; le cœur copie le début de la RAM dans sa mémoire programme au démarrage (pgmInit).  Données à partir
   de 0x1000, pile sous 0x8000 (fin de la RAM de 32 Kio de system.v). */
OUTPUT_ARCH("riscv")
ENTRY(_start)
SECTIONS
{
  . = 0x0;
  .text : { *(.text) }
  _etext = .;
  . = ALIGN(0x1000);
  _data = .;
  .data : { *(.data) *(.rodata*) *(.sdata*) }
  .bss : { *(.bss) *(.sbss*) }
  _end = .;
}
