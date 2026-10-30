**Français** · [English](README.en.md)

**Résultat du dernier essai (sans carte)** : simulation du flux série = « Hello from CompCert » en boucle ; synthèse et
placement-routage sur LFE5UM5G-85F/CABGA381 terminent, le réseau d'horloge divisée atteint 5,90 MHz pour une exigence de 3,125 MHz,
`ecppack` produit `system.bit`. `nextpnr` signale une broche `uart_tx` non placée tant que `UART_PIN` n'est pas fourni.

## Carte : ECP5-5G Evaluation Board (LFE5UM5G-85F-EVN)

Relevé du 2026-10-30, sans carte : rien n'a encore été essayé sur le matériel.

- **Horloge** : la broche A10 reçoit les 12 MHz de la puce FTDI (FT2232H) quand le cavalier **JP2** est fermé ; la carte
  n'a pas d'oscillateur de 25 MHz. `hw/rtl/ecp5_top.v` divise par 8 : le système tourne à 1,5 MHz, et
  `scripts/fpga-demo.sh` calcule le diviseur série pour cette fréquence (`CLK_HZ=1500000` : 13 cycles par bit à
  115 200 bauds, écart de 0,16 % ; simulation du flux série avec ce diviseur, Verilog d'`isa-conf` et image vérifiée :
  « Hello from CompCert » en boucle). Jusqu'au 2026-10-30, le sommet et le script supposaient 25 MHz : la carte aurait
  émis à environ 55 300 bauds au lieu de 115 200.
- **Port série** (`UART_PIN`), deux montages :
  1. `UART_PIN=P3` (banc 6) : voie B de la FT2232H, c'est-à-dire un second port COM sur le câble USB déjà branché.
     Elle n'est pas reliée au FPGA à la livraison : retirer R22 et R23, poser deux résistances de 0 Ω en R34 et R35, et
     configurer la voie B en UART dans l'EEPROM de la puce (FT_Prog, ou l'outil libre `fixFT2232_ecp5evn`), car elle
     est en mode FIFO par défaut.
  2. `UART_PIN=C6` (banc 0) : broche 1 du connecteur PMOD, reliée à l'entrée RX d'un adaptateur USB-série 3,3 V,
     masse sur la broche 5. Aucune modification de la carte. Le PMOD est alimenté par VCCIO0, la tension du banc 0, où
     se trouve déjà l'horloge A10 en LVCMOS33 : vérifier sur la carte que VCCIO0 est à 3,3 V.

  Exemple : `UART_PIN=C6 bash scripts/fpga-demo.sh` (le script ajoute `LOCATE COMP "uart_tx" SITE "C6"` et
  `IO_TYPE=LVCMOS33` aux contraintes de bedrock2, `ecp5evn.lpf`).
- **Placement** (2026-10-30, `nextpnr-ecp5` seul sur la netlist du 2026-10-21 de `fpga-demo.sh`, d'avant `isa-conf`,
  graine 1) : avec `uart_tx` sur P3 (site X0/Y92/PIOC) comme sur C6 (X11/Y0/PIOA), placement et routage terminent
  sans broche non placée ; l'horloge divisée atteint 5,94 MHz (P3) et 5,81 MHz (C6), pour 1,5 MHz utilisés.
- **Sources** : définition de la carte dans LiteX (`litex_boards/platforms/lattice_ecp5_evn.py` : `clk12` sur A10, `serial`
  avec tx sur P3 et rx sur P2, message sur R22/R23/R34/R35 et l'EEPROM, connecteur PMOD), exemple `ecp5_evn` de
  Project Trellis (JP2), bancs des broches lus dans la base de Trellis (`iodb.json` du LFE5UM5G-85F) ; le manuel de la
  carte (Lattice FPGA-EB-02017) n'a pas pu être lu : à confirmer avant de modifier la carte.
