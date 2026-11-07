# Simulation de la netlist placée-routée du sommet de carte

**Français** · [English](fpga-postpnr-sim.en.md)

Étape prise à la place d'une partie de l'essai sur carte (ECP5-5G Evaluation Board, pas encore reçue). Elle répond à la question : le circuit que
`nextpnr` produit pour la LFE5UM5G-85F, une fois placé et routé, fait-il ce que fait le RTL ? **Oui, en simulation** (2026-11-07) : mêmes
transitions des broches de sortie (LED, port série, SPI, ampoule) pendant les 300 000 premiers cycles, et **même sortie complète, octet pour octet
(2 798 octets, « Hello from CompCert » en boucle), sur 12 000 000 cycles de l'horloge de 12 MHz**.

Reproduction : `HEXDIR=<dossier de program?.hex de l'image vérifiée> scripts/fpga-postpnr-sim.sh` (rejoué d'un seul tenant le 2026-11-08 : 14 min, 3,6 Go à la compilation Verilator, 16 messages comparés ;
outils dans `scripts/fpga-postpnr/`). Sommet simulé : `top` de `hw/rtl/ecp5_top.v` (horloge de 12 MHz divisée par 8, `system` de bedrock2, `mkTop` du
Verilog final d'`isa-conf2`, image vérifiée, `UART_PIN=C6`, 41 307 cellules logiques, horloge divisée à 5,86 MHz).

## Méthode

`nextpnr-ecp5 --write routed.json` écrit la netlist après placement-routage ; Yosys la relit (`read_json`, `write_verilog`) et Verilator la simule avec
les modèles de cellules ECP5 de Yosys 0.33 (`share/yosys/ecp5/cells_sim.v`, `DP16KD` complété par `scripts/mk-dp16kd-sim.py`, `MULT18X18D` par
`eqy/mult18x18d-model.v`). **Ces modèles ne lisent pas correctement le format de `nextpnr`** : pris tels quels, la netlist routée ne redémarre pas
(deux transitions de sortie, puis rien). Le tableau donne les écarts trouvés et la correction de chacun (`scripts/fpga-postpnr/`).

| Cellule | Écart | Correction |
|---|---|---|
| `TRELLIS_COMB`, mode `CCU2` | `wire FCO = …` déclare un fil local qui masque la sortie : retenues coupées | `assign FCO = …` (`patch_cells.py`) |
| `TRELLIS_FF` | le paramètre `SD` est ignoré : à `SD=0` (2 030 bascules) la donnée est sur la broche `M`, à `SD=1` sur `DI` (constat sur la netlist, pas sur un document) | `Q <= (SD=="0") ? M : DI` (`patch_cells.py`) |
| `TRELLIS_IO` | `B` est un `inout` toujours piloté : le modèle écrit les entrées du sommet ; `DCCA` absent | modèles `TRELLIS_IO_IN`, `TRELLIS_IO_OUT`, `DCCA` (`io_model.v`) |
| `DP16KD` | les broches de commande constantes ne sont pas connectées, leur valeur est portée par les paramètres `*MUX` (`"0"`, `"1"`, nom de la broche, `"INV"`) : le modèle lisait `CEA` à 0, le port A était mort | connexions explicites (`fix_dp16kd.py`) |
| `TRELLIS_COMB` | `IS_Z1` n'est pas écrit par `nextpnr`, alors que 6 355 cellules utilisent `FXA`/`FXB` (multiplexeur LUT6) : évaluées comme des LUT5 | `IS_Z1=1` (`fix_z1.py`) |
| `TRELLIS_COMB` | les entrées `A`..`D` non connectées valent **1** : `nextpnr` déconnecte les entrées de LUT constantes et réécrit `INITVAL` comme si elles valaient 1 (les `CCU2C` de Yosys à `INIT0=96aa` avec `C0=0`, `D0=1` deviennent `66aa`, ceux à `C0=D0=1` restent `96aa`) ; 89 199 liaisons | liées à 1 (`fix_z1.py`) |
| paramètres | `DATAMUX_*`, `C*MUX` (multiplieurs), etc., que les modèles ne déclarent pas | retirés (`strip_params.py`) : sans effet dans la configuration utilisée (multiplieurs combinatoires, `C=0`) |

L'avant-dernière ligne (entrées non connectées à 1) a été établie par la session qui prépare l'équivalence formelle routé ↔ Yosys (T5) ; le défaut
`IS_Z1` et les broches des `DP16KD` ont été trouvés en comparant la netlist routée à celle d'avant routage.

## Ce que ce résultat dit, et ne dit pas

- La netlist avant placement-routage (`synth_ecp5`) donne exactement la trace du RTL ; la netlist après placement-routage aussi. Le routage ne change donc pas
  le comportement observé sur les broches, **sous les hypothèses des modèles de cellules**.
- Hypothèses non vérifiées contre le silicium : une entrée non pilotée vaut 1 (convention de Project Trellis / `nextpnr`, déduite ici de la netlist),
  la signification de `SD`, le comportement de `DCCA` sans `CE`, celui des blocs RAM (`scripts/mk-dp16kd-sim.py`).
- Une simulation n'est pas une preuve : l'outil d'équivalence en cours pour le routage est celui de T5 (`docs/tcb.md`) ; les deux résultats
  reposent sur les mêmes hypothèses de modèle de cellules.
- Rien ici ne couvre le brochage réel (`UART_PIN`), la tension du banc 0, l'horloge de 12 MHz de la puce FTDI (JP2), l'UART physique, la mise sous
  tension ni la programmation (`openFPGALoader`) : cela reste à faire sur la carte (`hw/fpga/README.md`).
