# Couverture Verilator des simulations RTL

**Français** · [English](couverture.en.md)

Mesure de ce que les programmes aléatoires exercent réellement dans le Verilog engendré (`mkTop.v`) et dans `system.v` : couverture de lignes et de bascules de Verilator (`--coverage-line --coverage-toggle --coverage-max-width 1024`, pour compter aussi les 330 bits des CSR et les 1 024 bits du banc de registres). C'est une mesure de test, pas une preuve.

## Usage

`COV=1` sur les deux scripts de simulation du RTL engendré ; sans `COV`, la commande Verilator et les sorties sont inchangées (sources C++ engendrées et sorties identiques à celles de `main`, vérifié sur 3 graines de `rv32i-random.sh` et 2 exécutions de `rvfi-sim.sh`).

| Script | Couverture écrite dans |
|---|---|
| `COV=1 scripts/rv32i-random.sh [graines] [instructions] [première]` | `tmp/rv32i-random/cov/` |
| `COV=1 scripts/rvfi-sim.sh` (variables habituelles : `VARIANTS`, `SEEDS`, `IMGS`…) | `$OUT/cov/` |

Avec `COV=1`, le simulateur est construit par `--cc --exe --build` avec `verif/cov/main.cpp` (boucle de `--binary`, plus l'écriture de `coverage.dat` à la fin : le `main` engendré par Verilator 5.020 ne l'écrit pas). Chaque exécution écrit `coverage.dat` dans son dossier ; `scripts/cov-report.py DOSSIER coverage.dat...` les fusionne (`verilator_coverage --write`), annote les sources (`--annotate`, seuil 1 : une ligne marquée `%` n'a jamais servi) et écrit `resume.txt` :

- par module, lignes couvertes / total et bits basculés / total (instances fusionnées) ;
- règles de `mkTop` jamais tirées (`WILL_FIRE_RL_*` jamais basculé) ;
- plages de lignes jamais exécutées, signaux constants pendant toute la campagne.

`cov-report.py` sert aussi à fusionner deux campagnes (par exemple les deux scripts).

## Ce que compte la mesure

- `mkTop.v` sort de `bsc` : presque tout le chemin de données est en `assign` (non compté par la couverture de lignes de Verilator 5.020, qui n'a pas de couverture d'expressions). Ses lignes comptées sont les `case` des multiplexeurs et les mises à jour de registres ; la couverture de bascules est la plus parlante pour lui.
- `tb` (banc) et les modules de bibliothèque de `bsc` (`FIFO2`, `SizedFIFO`, `RegFile`) sont comptés avec le reste.

## Résultats (Verilog de `main`, IADDR = 14)

- A : `COV=1 scripts/rvfi-sim.sh` par défaut, variantes `base CSR TRAP IRQ TIMER PMP` × 5 graines × 600 instructions ; 30 / 30 exécutions sans écart au moniteur.
- B : `COV=1 scripts/rv32i-random.sh` par défaut, 50 graines de base ; 50 / 50 concordantes. Bascules de B mesurées sans `--coverage-max-width 1024` (registres de plus de 256 bits exclus) : non reportées.

| Module | Lignes A | Bascules A | Lignes B |
|---|---|---|---|
| `mkTop` | 1 680 / 1 793 (93,7 %) | 29 015 / 31 380 (92,5 %) | 1 665 / 1 793 (92,9 %) |
| `system` | 12 / 28 (42,9 %) | 240 / 286 (83,9 %) | 12 / 28 |
| `clint` | 10 / 12 (83,3 %) | 177 / 235 (75,3 %) | 8 / 12 |
| `ram` | 37 / 37 | 308 / 308 | 37 / 37 |
| `mkBramInst` | 6 / 6 | 253 / 313 (80,8 %) | 6 / 6 |
| `FIFO2` (`rqs`, `rss`) | 34 / 46 (73,9 %) | 238 / 289, 139 / 141 | 34 / 46 |
| `RegFile` | 11 / 25 (44,0 %) | 204 / 278 (73,4 %) | 11 / 25 |

## Zones jamais exercées

- **Règle `repLdZ`** (réponse d'un chargement de destination x0, par analogie avec `wbNmZ`) : jamais tirée dans les mesures A et B ci-dessus, `gen.py` n'engendrant pas ce cas. Depuis, `gen.py` change en x0 une partie des chargements vers x30 (`ld_rd`, sans tirage en plus) : sur 50 graines de base, 50/50 concordent et `repLdZ` tire. Dans B seul, `reqLdF` et `reqStF` (accès en faute) ne tirent pas non plus : seules les variantes `TRAP` et `PMP` les exercent.
- **Instruction en attente (`proc_m13_stalled`)** : le calcul du pc suivant pour une branche, `JAL` ou `JALR` en attente (`mkTop.v` 4111-4143), la lecture de rs1 pour x1 à x28 sauf x10 (3887-3970) et la redirection qui en découle (écriture de `w2d` par le port 0, bascule d'époque : 1077-1079, 1363-1364) n'ont jamais servi. Seul un chargement attend à cet endroit : ces chemins sont vraisemblablement inatteignables (non prouvé).
- **CSR** (bascules de `proc_m13_priv`, 319 / 330 bits) : `MSIP` jamais (en lecture seule depuis isa-conf), 8 bits de `pmpcfg0`, le bit 0 de `mepc` (toujours nul), 1 bit de `mscratch` ou `mtvec`. `pmpaddr0` à `pmpaddr3`, `mcause`, `mtval`, `MIE`, `MPIE`, `MPP`, le mode U, `TW` et `MPRV` ont tous basculé.
- **`system.v`** : SPI (165-180) et registre des LED (188-191) jamais écrits par les programmes aléatoires ; écriture de `mtime` dans le CLINT (282-283) jamais faite (les programmes n'écrivent que `mtimecmp`).
- **Banc de registres et prédicteur** : 999 / 1 024 bits de `proc_m4_rf` ; BTB 168 / 256 bits de cibles, 144 / 232 bits d'étiquettes ; bits hauts du pc constants (programmes dans 64 Kio).
- **Artefacts** : lignes 5075-5103 de `mkTop.v` (`else` implicite d'un `if (x$EN)` dont l'enable vaut toujours 1), `CLR` et avertissements de débordement de `FIFO2`, avertissements d'adresse de `RegFile` : sans portée.
- **MulDiv** : combinatoire en `assign` dans `mkTop.v`, sans module ni ligne propres ; la mesure ne l'isole pas.

## Limites

- Mesure faite avec le Verilog figé de `verif/formal/gen/` (celui de `main`, IADDR = 14) et le `system.v` de `main` (correctifs `0008` et `0010` de bedrock2), hors du clone `~/risc-v`.
- Images de `lab-prog.sh` (`IMGS` de `rvfi-sim.sh`), `spec-random.sh`, `demo.sh`, `arch-test.sh` : non mesurés (même construction Verilator, `COV` non ajouté).
- Une ligne ou un bit couverts ne disent pas que le résultat est juste : le verdict reste celui de chaque script (comparaison à l'interpréteur de `gen.py`, moniteur RVFI).
