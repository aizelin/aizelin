**Français** · [English](README.md)

**Résultat du dernier essai (sans carte)** : simulation du flux série = « Hello from CompCert » en boucle ; synthèse et
placement-routage sur LFE5UM5G-85F/CABGA381 terminent, le réseau d'horloge divisée atteint 5,90 MHz pour une exigence de 3,125 MHz,
`ecppack` produit `system.bit`. `nextpnr` signale une broche `uart_tx` non placée tant que `UART_PIN` n'est pas fourni.

**Simulation de la netlist placée-routée (2026-11-07)** : la netlist écrite par `nextpnr` (`--write`, `UART_PIN=C6`) donne, une fois simulée avec les modèles de
cellules de Yosys corrigés, la même sortie que le RTL octet pour octet sur 12 000 000 cycles ; ce n'est pas un essai sur carte (brochage, horloge, UART physique
restent à tester) : [docs/fpga-postpnr-sim.md](../../docs/fpga-postpnr-sim.md).

**Aller-retour du flux binaire** : `scripts/bit-roundtrip.sh system.bit system.config` relit le flux (`ecpunpack`), le réencode (`ecppack`) et retrouve les mêmes octets ; une configuration privée d'un arc donne un autre flux. La signification des bits vient de la base Trellis et reste admise.

**Netlist routée ≡ netlist de Yosys** : `python3 scripts/t5-struct.py system.json routed.json` (la seconde écrite par `nextpnr --write`) compare les deux netlists aux 3 009 bascules, aux blocs RAM, aux multiplieurs et aux sorties : 0 écart, sous la sémantique des cellules décrite en tête du script. Si `../outils/nextpnr-netlist-check` existe (ou `$OUTILS`), le script lui délègue (mutants `bbparam`, `bbpin` et `all` en plus) ; `OUTILS=interne` garde le contrôle interne. Le module de tête doit s'appeler `top` pour le contrôle interne (l'outil a `--top`).

## Écart ouvert : aucun essai sur carte

**Rien d'Aizelin n'a tourné sur une vraie puce.** La simulation de la netlist routée ne couvre que la logique, en
supposant justes les modèles de cellules (tirés de la base Trellis, reconstruite par rétro-ingénierie). Restent non
exercés : la lecture du flux binaire par la puce, la tenue temporelle réelle, l'horloge, le reset à la mise sous tension,
les broches et l'UART physiques (écarts T5 et T10 de [docs/tcb.md](../../docs/tcb.md)).

**Carte retenue : ECP5-5G Evaluation Board** (`LFE5UM5G-85F-EVN`), la moins chère des cartes 85F en vente. Aizelin (flux à 32 Kio de RAM) y
occupe 49 % des cellules et 24 blocs RAM sur 208 ; puce en vitesse -8 (la plus rapide des ECP5) ; aucun portage ;
36 E/S libres (connecteur Raspberry Pi : 28, PMOD : 8 ; tension du banc du connecteur Raspberry Pi à vérifier) ; flash
SPI de 16 Mo. Ni Ethernet, ni microSD, ni DDR sur la carte : des modules sur les connecteurs les remplacent.

Prix du 2026-11-16, TTC, en France :

| Carte | Puce | Prix | Portage | Remarques |
|---|---|---|---|---|
| **ECP5-5G Evaluation Board** (Lattice) | LFE5UM5G-85F-8BG381 | **163,85 €** chez Farnell (136,54 € HT), 169,10 € chez DigiKey | aucun | Farnell : sur commande, délai fabricant de 6 semaines ; DigiKey et Mouser en rupture ; variante `-EVNG` (même carte) ≈ 190 $ HT, en stock chez Arrow ; bloc 12 V et câble USB fournis |
| Colorlight i9 v7.2 + Ext Board (Muse Lab) | LFE5U-45F-6BG381C | ≈ 75 € (relevé du 2026-11-08) | `.lpf` de l'i9, `--45k`, `CLK_HZ=3125000` | la moins chère, mais pleine à 94 % (voir ci-dessous) et en vitesse -6 : aucune place pour un ajout au processeur ou au système |
| ECPIX-5 85F (LambdaConcept) | LFE5UM5G-85F | rupture | oui | Ethernet Gigabit, 512 Mo de DDR3L, microSD, 8 PMOD, JTAG et série USB intégrés |
| ULX3S 85F (Radiona) | LFE5U-85F-6BG381C | 275 $ + 18 $ de port, TVA en sus | oui | SDRAM, microSD, ESP32, CAN ; pas de PHY Ethernet ; vitesse -6 |
| OrangeCrab 85F, ButterStick | 85F | ≈ 185 à 290 € (relevé du 2026-11-08) | oui | obsolètes, en rupture ou plus chères |

Modules pour l'EVN (ordres de grandeur) : adaptateur USB-série 3,3 V (3 à 8 €, montage `UART_PIN=C6`), module Ethernet
LAN8720 en RMII (3 à 6 €, le contrôleur Ethernet reste dans le FPGA), module microSD en SPI (2 à 5 €), analyseur logique
8 voies compatible sigrok (8 à 12 €).

Les puces 12F et 25F (24 288 LUT4) sont trop petites. **Aizelin dans un 45F** : essai du 2026-11-08 (`nextpnr-ecp5
--45k --package CABGA381 --speed 6`, router1, sur le `system.json` actuel, brochage de l'EVN) : 41 307 cellules sur 43 848
(94 %), 24 DP16KD sur 108, routage terminé en 70 min (6 min sur la 85F ; router2 reste bloqué sur un fil), horloge divisée
à 3,56 MHz pour 3,125 MHz exigés (quartz de 25 MHz divisé par 8). À refaire avec le brochage de l'i9 avant d'acheter. Pour
plus de marge sans toucher au Verilog ni aux preuves, la synthèse avec `-nowidelut` réduirait la division combinatoire
(≈ 46 % des LUT) : ≈ 32 000 LUT estimés (73 %), extrapolés de modules isolés, non mesurés. Changer de carte demande de
refaire la simulation série, la simulation après routage (banc figé pour 12 MHz : `UART_DIV`, `DIV` de `tb_top.v`), T5 et
l'aller-retour du flux binaire.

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
  **Flux complet** le même jour (`UART_PIN=C6 bash scripts/fpga-demo.sh`, Verilog du lot A d'`isa-conf2`, image
  vérifiée, 16 min) : simulation série à 13 cycles par bit = « Hello from CompCert » en boucle ; 42 840 cellules
  logiques sur 83 640 (51 %), 3 007 bascules, 24 blocs RAM DP16KD, 15 broches ; horloge divisée à 5,86 MHz ;
  `ecppack` produit `system.bit` (890 Ko). **Refait sur le Verilog final** (2026-11-03, `isa-conf2` clos, clone neuf
  `~/risc-v-fresh17` à `f8d6237`, 11 min) : même sortie série ; 41 307 cellules logiques (49 %), 3 009 bascules,
  24 blocs RAM DP16KD, 15 broches ; horloge divisée à 5,86 MHz ; `system.bit` de 875 Ko. Flux du système à 32 Kio de RAM ; il est à refaire sur le Verilog courant (RAM de 64 Kio) avant tout essai sur la
  carte.
- **Sources** : liste des cartes d'openFPGALoader (`ecp5_evn`), définition de la carte dans LiteX (`litex_boards/platforms/lattice_ecp5_evn.py` : `clk12` sur A10, `serial`
  avec tx sur P3 et rx sur P2, message sur R22/R23/R34/R35 et l'EEPROM, connecteur PMOD), exemple `ecp5_evn` de
  Project Trellis (JP2), bancs des broches lus dans la base de Trellis (`iodb.json` du LFE5UM5G-85F) ; le manuel de la
  carte (Lattice FPGA-EB-02017) n'a pas pu être lu : à confirmer avant de modifier la carte.

## Essai sur carte : marche à suivre

Jamais exécutée sur le matériel.

1. Cavalier JP2 fermé (horloge de 12 MHz sur A10), bloc 12 V sur la prise J37, câble mini-USB (J2) vers le PC.
2. Flux binaire : `UART_PIN=C6 bash scripts/fpga-demo.sh` (ou `P3`), qui produit `$OUT/fpga/system.bit`
   (`scripts/demo.sh` d'abord pour l'image : `$OUT/program?.hex`).
3. Programmation par la voie A de la FT2232H (JTAG) avec openFPGALoader, qui connaît la carte sous le nom `ecp5_evn` :
   `openFPGALoader -b ecp5_evn system.bit` charge la SRAM du FPGA (perdu à l'extinction),
   `openFPGALoader -b ecp5_evn -f system.bit` écrit la flash SPI. Sous Windows, ou dans WSL après `usbipd attach`.
4. Lecture : terminal série à 115 200 bauds, 8N1, sur le port COM de l'adaptateur (montage C6) ou de la voie B
   (montage P3, EEPROM reconfigurée). Attendu : « Hello from CompCert » en boucle, et les LED 0 à 5 qui changent à
   chaque caractère.
