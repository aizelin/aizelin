# J9 : étude ASIC du cœur (sky130, flux libre)

**Français** · [English](j9-asic.en.md)

Étude seulement : aucune fabrication, aucun achat. Relevé du 2026-10-30, branche `j9-asic`.

## 1. Objet et périmètre

Le jalon J9 du plan prévoyait « OpenLane 2, sky130 ou gf180, simulation gate-level ; sortie : GDS qui passe DRC/LVS ». Faute de fonderie (C5 du plan de fin de projet), il est réduit à une **étude** : faire passer le cœur d'Aizelin dans un flux RTL → GDS libre avec un PDK ouvert, mesurer cellules, surface, fréquence, puissance et état DRC/LVS, et dire ce que ces chiffres impliquent pour une fabrication sur navette.

**Entrée.** Le Verilog que `bsc` engendre depuis le processeur Kami (`scripts/regen-verilog.sh`), celui des tests et de la synthèse ECP5 : `mkTop.v` (processeur pipeliné `p4mm` et FIFO d'interface mémoire) et `mkBramInst.v` (mémoire d'instructions). Deux tailles de mémoire d'instructions existent :

- `IADDR=10` (2^10 mots, 4 Kio), défaut de `hw/rtl/generated`, celle de la synthèse ECP5 (`scripts/pnr-ecp5.sh`, ≈ 49 700 LUT4, 5,8 MHz) ;
- `IADDR=12` (2^12 mots, 16 Kio), celle de la démonstration et du **théorème final** (`KHw.hw_system` porte sur `p4mm` avec 2^12 mots d'instructions et 2^15 octets de RAM, `docs/tcb.md`, entrée J8 du 2026-10-25).

L'étude porte sur les deux : `IADDR=12` est le cœur du système prouvé, `IADDR=10` sert à comparer avec l'ECP5. La logique est la même, seules changent la largeur des index et la taille de la mémoire.

## 2. Outils

| Outil | Version | Rôle |
|---|---|---|
| LibreLane | 3.0.16 (`01ddb25`) | flux RTL → GDS (successeur d'OpenLane 2, FOSSi Foundation) |
| PDK | sky130A, open_pdks `8afc834…` (épinglé par LibreLane, téléchargé par ciel) | cellules `sky130_fd_sc_hd`, macros SRAM `sky130_sram_macros` |
| Yosys, OpenROAD, Magic, Netgen, KLayout | ceux de l'environnement Nix de LibreLane 3.0.16 (versions relevées en §5) | synthèse, placement-routage, DRC, LVS |
| nix-portable | v012 | environnement Nix sans droits d'administrateur |

**Pourquoi LibreLane plutôt qu'OpenROAD-flow-scripts.** Les deux enchaînent Yosys et OpenROAD. Le flux « Classic » de LibreLane enchaîne d'office la vérification de fin de flux qui est l'objet de la « sortie » de J9 : DRC par Magic **et** par KLayout, LVS par Netgen, comparaison XOR des GDS de Magic et de KLayout, contrôle des antennes, STA sur neuf coins. LibreLane épingle aussi la version du PDK qu'il a qualifiée (`librelane/pdk_hashes.yaml`), qu'il télécharge par ciel, et intègre des macros (vues LEF, GDS, `.lib`, modèle Verilog) par simple configuration.

**Pourquoi sky130.** PDK ouvert le plus utilisé, avec des macros SRAM OpenRAM livrées dans le PDK (`sky130_sram_macros`) et des navettes passées et actuelles (§8). GF180MCU (navettes wafer.space) et IHP SG13G2 auraient été possibles ; non mesurés, l'étude s'en tient au PDK par défaut de LibreLane.

**Installation sans `sudo`** (`scripts/asic-setup.sh`) : le compte WSL n'a pas de `sudo` sans mot de passe, Docker n'est pas installé. nix-portable exécute Nix dans un espace de noms utilisateur (`bwrap`) avec un magasin dans `~/asic-tools/.nix-portable` ; les binaires viennent du cache de la FOSSi Foundation (clé publique dans `scripts/asic-env.sh`). Le condensé de nix-portable est épinglé tel que relevé au premier téléchargement (la page de version n'en publie pas). Tout est sous `~/asic-tools`, rien sous `/tmp` (`TMPDIR` y est redirigé).

## 3. Partition : ce qui est compté

Le système de la démonstration (`system.v` de bedrock2, corrigé par `scripts/fix-system-ram.py`) se compose de `mkTop` (le cœur) et d'un banc : RAM de 2^15 octets (32 Kio, quatre bancs d'octets lus par `$readmemh`), CLINT, émetteur série, SPI et GPIO. Le cœur lui-même contient deux mémoires :

| Mémoire | Où | Taille | Traitement dans l'étude |
|---|---|---|---|
| banc de registres (32 × 32) | `mkTop`, registre `proc_m4_rf` de 1 024 bits | 128 octets | **compté dans le cœur**, en bascules (comme sur l'ECP5) |
| tampon de prédiction de branchement (BTB), registres d'étage, CSR | `mkTop` | (bascules comptées en §5) | **compté dans le cœur**, en bascules |
| mémoire d'instructions | `mkBramInst` (`RegFile` de bsc, 2^IADDR × 32, lecture synchrone par le registre `bram_data` ; un seul port de lecture utilisé sur cinq) | 4 Kio (`IADDR=10`) ou 16 Kio (`IADDR=12`) | **macros SRAM du PDK placées dans le dessin du cœur** : 2 ou 8 × `sky130_sram_2kbyte_1rw1r_32x512_8` (OpenRAM, 683,1 × 416,54 µm chacune, soit 0,2845 mm²) |
| RAM du système | `system.v`, hors de `mkTop` | 32 Kio | **hors du dessin** : surface estimée seulement, 16 macros de 2 Kio (4,55 mm²) ; byte-enable par `wmask0` |

Pourquoi des macros : en bascules, 16 Kio font 131 072 bits, soit environ 131 000 `dfxtp` de sky130 (≈ 20 µm² chacune, plus le multiplexeur de lecture) : de l'ordre de 3 à 4 mm² pour la seule mémoire d'instructions, plus que le cœur. Pourquoi la macro de 2 Kio : c'est la plus utilisée des macros OpenRAM de sky130 (navettes Caravel), à deux ports (une écriture, une lecture), ce qui évite toute hypothèse sur l'exclusion entre l'écriture du chargement initial et la lecture du fetch. Le dépôt OpenRAM propose aussi une macro de 16 Kio (`sky130_sram_16kbyte_1rw1r_32x4096_8`), hors des tailles qu'il déclare prises en charge (1, 2 et 4 Kio) : non utilisée.

L'enveloppe (`scripts/asic-bram.py`) garde l'interface de `mkBramInst` : écriture par le port 0 de la macro choisie par les bits de poids fort de l'index, lecture par le port 1 ; le banc lu est mémorisé dans `sel` (1 à 3 bits), la sortie de la macro est présentée au cycle qui suit la lecture (`pend`) puis gardée dans `hold` (32 bits), comme `bram_data` : 34 à 36 bascules dans l'enveloppe, contre 32 (`bram_data`) dans le `mkBramInst` engendré. Le reste de `mkTop.v` et `FIFO2.v` sont pris **tels que `bsc` les engendre**.

## 4. Méthode

**Contrôle de la partition, avant tout flux** (`scripts/asic-sim.sh`, banc `hw/asic/sim/tb_bus.v`, Verilator 5.020). Le système de la démonstration (`system.v` corrigé, RAM chargée avec l'image `program0..3.hex` conforme à `proofs/kernel/KImageWords.v` selon `hex-to-coq.py --check`) est simulé deux fois, avec le `mkBramInst` de `bsc` puis avec l'enveloppe et le modèle comportemental des macros livré dans le PDK. Le banc imprime chaque requête du processeur sur le bus (cycle, sens, adresse, masque, donnée) et chaque caractère du port de sortie. Sur 3 000 000 de cycles avec `IADDR=12` : **509 274 requêtes (274 960 lectures, 234 314 écritures) et 703 caractères (« Hello from CompCert » répété), identiques ligne à ligne**, que les valeurs indéfinies du modèle OpenRAM (sortie hors de sa fenêtre de validité) soient simulées à 0 ou à 1, sans aucun avertissement de lecture et d'écriture simultanées à la même adresse. Contrôle du contrôle : avec une enveloppe naïve qui lit directement la sortie de la macro (sans le registre `hold`), les journaux divergent dès la première requête qui suit le chargement des 4 096 mots de programme (cycle 4 193).

Ce contrôle a corrigé la première version de l'enveloppe : le modèle OpenRAM ne garde pas sa sortie au-delà du cycle qui suit la lecture, alors que le registre `bram_data` de `bsc` la garde jusqu'à la lecture suivante.

**Flux** (`scripts/asic-flow.sh`, configuration `hw/asic/core12/config.json`) : le flux « Classic » de LibreLane, de la vérification lint par Verilator à la DRC, au LVS et aux contrôles de temps, sans autre étape retirée que les deux de la §9. Choix de configuration et ce qui les a motivés :

- **Période d'horloge de 120 ns** (8,33 MHz). La STA avant placement donne un chemin critique de 100,5 ns au coin typique (tt, 25 °C, 1,80 V), 211 ns au coin lent (ss, 100 °C, 1,60 V) et 61 ns au coin rapide (ff, −40 °C, 1,95 V) : la division combinatoire, comme sur l'ECP5. LibreLane ne bloque que sur les violations du coin typique (`TIMING_VIOLATION_CORNERS = *tt*` pour sky130) ; 120 ns laisse une marge au coin typique après routage. Les marges des autres coins sont relevées telles quelles (§5).
- **Redimensionnement aux coins typique et rapide seulement** (`RSZ_CORNERS`) : avec les neuf coins, l'optimisation des temps après l'arbre d'horloge cherchait à combler la violation d'environ 90 ns du coin lent, impossible sans changer le RTL, et tournait sans fin. Le coin rapide reste dans la liste pour la réparation du hold.
- **Plan de masse** : deux rangées de quatre macros, en bas (orientation N) et en haut (orientation FS, retournée), sorties de lecture tournées vers une bande centrale de 900 µm de haut où se placent les cellules standard ; puce de 3,075 × 1,895 mm. Deux plans antérieurs ont échoué au routage global (débordement après 50 itérations) : deux colonnes de quatre macros autour d'un canal central de 500 puis 700 µm (1,99 × 2,06 puis 2,23 × 2,28 mm). Une carte de congestion (routage global d'OpenROAD avec `-allow_congestion`) montrait environ 11 000 GCell en débordement dans la bande centrale, sur les fils du banc de registres en bascules (`proc_m4_rf`, 1 024 bits et ses multiplexeurs de lecture) ; avec les rangées haute et basse, il n'en restait que 222, groupées dans l'interstice entre deux macros.
- **Densité de placement de 22 %** (`PL_TARGET_DENSITY_PCT`) : à 35 %, avec une marge de capacité du routage global réduite à 15 %, le routage détaillé laissait 117 229 violations (courts-circuits sur met1 et met2) après sa première itération d'optimisation. La logique, très connectée, a besoin d'être étalée ; la bande centrale le permet. Le routage global peut finir avec une congestion résiduelle (`GRT_ALLOW_CONGESTION`), que le routage détaillé résorbe.
- **Pas de reroutage après la réparation des antennes** (`DRT_ANTENNA_REPAIR_ITERS = 0`) : le reroutage incrémental qui suit l'insertion de diodes restait bloqué plus d'une heure sur un seul cœur. Les antennes sont réparées au routage global seulement ; les violations restantes sont comptées (§5).
- **Alimentation des macros** : `PDN_MACRO_CONNECTIONS = proc_m1_bram\.ram.* VPWR VGND vccd1 vssd1` (réseaux du dessus, puis broches des macros).

## 5. Résultats

Cœur `core12` (mémoire d'instructions de 2^12 mots), Verilog de `main` au commit `626a9ea` (régénéré le 2026-10-30 sur `476bf77`, même matériel ; `mkTop.v` sans commentaires `c330a467…`), LibreLane 3.0.16, sky130A `8afc834…`. Le Verilog de `main` a changé depuis (lots A et B d'`isa-conf2`, fusionnés en `ce13eca` et `4023c4a` ; le lot C est à venir) : les chiffres ci-dessous ne le couvrent pas. Ces lots touchent des traps et des CSR, pas la division ; l'ordre de grandeur ne devrait pas bouger, mais ce n'est pas mesuré.

**Synthèse** (Yosys 0.62, ABC, `sky130_fd_sc_hd`) : 40 095 cellules, dont 2 841 bascules (`dfxtp`) et 8 macros SRAM ; 0,399 mm² de cellules standard, dont 0,060 mm² de bascules.

**Après placement et routage** (OpenROAD 2026-02-17) :

| Mesure | Valeur |
|---|---|
| Puce (die) | 3,075 × 1,895 mm = **5,83 mm²** (cœur 5,73 mm²) |
| Macros SRAM (8 × 2 Kio) | 2,28 mm² (39 % de la puce) |
| Cellules logiques (hors remplissage, puits et diodes) | ≈ 52 900 : 36 199 combinatoires, 2 841 bascules, 1 055 inverseurs, 12 040 tampons de réparation des temps, 725 cellules de l'arbre d'horloge |
| Surface des cellules standard | 0,580 mm², dont 0,058 mm² de cellules de puits (`tapvpwrvgnd`) ; occupation 16,8 % |
| Cellules physiques ajoutées | 684 935 `decap`, 60 746 `fill`, 46 275 `tapvpwrvgnd`, 1 248 diodes d'antenne |
| Routage | 5,30 m de fils, 487 516 vias ; **0 violation** du routeur détaillé (13 itérations : 75 842 → 0) |
| Antennes | 523 réseaux encore en violation après le routage (réparation au routage global seulement, §4) |
| Règles électriques | 24 510 violations de pente maximale, 877 de capacité maximale, 61 de sortance maximale (non réparées : redimensionnement aux coins tt et ff seulement, fils longs d'une puce de 3 mm) |
| Puissance estimée (coin typique, activité par défaut d'OpenROAD, 8,33 MHz) | **6,7 mW** : 5,4 mW interne, 1,1 mW de commutation, 0,15 mW de fuite |
| GDS | écrit par Magic (182 Mo après retrait des sous-cellules orphelines) et par KLayout ; comparaison XOR des deux : **0 différence** |
| DRC KLayout (jeu `sky130A_mr.drc` du PDK, GDS complet, intérieur des macros SRAM compris) | **0 violation** (`scripts/asic-drc.sh`, 19 min, 1 Go) ; contrôle du contrôle : un GDS de deux rectangles de met1 espacés de 0,05 µm donne une violation `m1.2` |
| DRC Magic | **partielle** (2026-11-05, §9) : par tuiles de 100 µm sur le GDS allégé et sans l’intérieur des macros SRAM ; 360 violations `li.6`, toutes dues à l’allègement ; la DRC du dessin complet dépasse 19 Go (mémoire et swap) |
| LVS (Netgen) | **non fait** : l'extraction de Magic travaille sur le même dessin (l'écriture du LEF seule dépassait 7,5 Go) |
| LVS KLayout (jeu `sky130.lvs` du PDK, `scripts/asic-lvs.sh`, variante allégée `NOFILL=1`, §9) | **les netlists correspondent** (2026-11-05) : 111 broches de tête, tous les sous-circuits de cellules et le cœur `mkTop` ; macros SRAM en boîtes noires ; sans les cellules de découplage, de remplissage, à constante, les diodes et `or4b_2` (limites en §9) |
| Simulation aux portes de la netlist routée (`scripts/asic-gatesim.sh`) | **identique au RTL** sur 3 000 000 de cycles : 509 274 requêtes et 703 caractères, `x` du modèle SRAM à 0 ou à 1 |

**Temps** (STA d'OpenSTA après extraction RC, période demandée 120 ns, coins `nom_*`) :

| Coin | Chemin critique | Marge de setup | Fréquence atteinte | Marge de hold |
|---|---|---|---|---|
| typique (tt, 25 °C, 1,80 V) | 140,4 ns | −17,2 ns | **7,3 MHz** | +0,16 ns |
| lent (ss, 100 °C, 1,60 V) | 282,7 ns | −157,0 ns | 3,6 MHz | +0,44 ns |
| rapide (ff, −40 °C, 1,95 V) | 88,4 ns | +33,7 ns | 11,6 MHz | +0,01 ns |

La fréquence atteinte est l'inverse de (période − marge). Le chemin critique part d'une bascule du pipeline et finit sur une autre en traversant la division combinatoire ; il passe de 100,5 ns avant placement à 140,4 ns après routage, à cause des fils (puce de 3 mm de large). Avec les coins `min_*` et `max_*` (dispersion des parasites), le pire coin typique donne −20,2 ns. Le hold n'est violé qu'au coin `max_ff` (−0,004 ns).

## 6. Comparaison avec l'ECP5

| | ECP5 LFE5UM5G-85F ([j2-synthese-ecp5.md](j2-synthese-ecp5.md), [j3b-zicsr-traps.md](j3b-zicsr-traps.md)) | sky130, cette étude |
|---|---|---|
| Mémoire d'instructions | 2^10 mots, en RAM répartie (2 560 `TRELLIS_DPR16X4`) ou en blocs RAM selon la synthèse | 2^12 mots, 8 macros SRAM |
| Logique du cœur | 49 371 LUT4, 2 837 bascules, 10 multiplieurs `MULT18X18D` (`mkTop` seul) | 36 199 cellules combinatoires et 2 841 bascules après routage (multiplieur en cellules) ; 0,40 mm² après synthèse |
| Fréquence | 5,8 MHz (système complet placé-routé) | 7,3 MHz au coin typique, 3,6 MHz au coin lent, 11,6 MHz au coin rapide |
| Ce qui limite | la division combinatoire | la division combinatoire, puis les fils |

Les deux cibles ne se comparent qu'en ordre de grandeur : une LUT4 n'est pas une cellule standard, le multiplieur de l'ECP5 est un bloc dur, et la fréquence de l'ECP5 est celle d'un seul coin de nextpnr. Ce qui est commun : la fréquence est fixée par la division en un cycle (patch `kami/0005`, diviseur de largeur n), d'où la piste « diviseur multi-cycle » de `PLAN.fr.md`. Les bascules se correspondent exactement : 2 841 − 36 (enveloppe : `sel`, `pend`, `hold`) = 2 805 = 2 837 − 32 (`bram_data`).

## 7. Hors preuve et limites

**Rien de ce jalon n'est couvert par les théorèmes.** Le théorème final (`KHw.hw_system` et ses compléments, `docs/tcb.md`) porte sur le processeur Kami `p4mm` ; entre lui et le GDS il y a, comme pour l'ECP5 :

- l'extraction Kami → Bluespec → Verilog (écart **T3**), inchangée ;
- la synthèse par Yosys (écart **T4**), ici celle de l'environnement de LibreLane, avec la bibliothèque `sky130_fd_sc_hd` et ABC ;
- le placement, l'arbre d'horloge, le routage et la mise en GDS par OpenROAD, Magic et KLayout : même nature que l'écart **T5** (nextpnr pour l'ECP5), aucun de ces outils n'est vérifié ;
- l'enveloppe `mkBramInst` en macros SRAM (`scripts/asic-bram.py`), écrite ici, et les macros OpenRAM elles-mêmes (dessin, modèle comportemental, temps de la bibliothèque `.lib`) : contrôlées par simulation seulement (§4) ;
- les contrôles de fin de flux (DRC Magic et KLayout, LVS Netgen, STA d'OpenSTA) sont des outils de vérification non prouvés eux aussi ; un DRC ou un LVS « propre » n'est pas une preuve.

**Aucun écart de `docs/tcb.md` n'est fermé ni ouvert** : T4 et T5 décrivent déjà « la synthèse et le placement-routage ne sont pas vérifiés » ; J9 en fait une seconde instance, technologique, sans changer ce qui est supposé du matériel prouvé.

**Limites de l'étude.** Le système autour du cœur n'est pas dessiné : RAM de 32 Kio, CLINT, émetteur série, SPI et GPIO de `system.v`, plots d'entrée-sortie, anneau d'alimentation et protection ESD (§3 donne seulement la surface de la RAM en macros). Les temps et la puissance viennent de la STA et de l'estimation d'OpenROAD sur les bibliothèques du PDK, sans simulation électrique ni activité mesurée ; la macro SRAM n'a qu'une bibliothèque de temps (TT, 1,8 V, 25 °C), reprise pour tous les coins. Aucun essai sur silicium, évidemment.

**La « sortie » de J9 n'est atteinte qu'en partie.** Le GDS passe la DRC de KLayout et la comparaison XOR, mais **la DRC de Magic n’a été faite que par tuiles, sur le dessin allégé et hors de l’intérieur des macros (§9), et le LVS de Netgen n’a pas été fait** : sur ce dessin (850 000 instances, dont 685 000 cellules de découplage qui comblent une puce occupée à 17 % ; 5,3 m de fils), Magic dépasse la mémoire de la machine (13 Go et 8 Go de swap, partagés avec deux autres sessions). Le LVS a été fait avec KLayout (2026-11-05, §9), en variante allégée et avec les macros SRAM en boîtes noires : ni les alimentations des cellules de remplissage, ni les composants des constantes, des diodes et de `or4b_2`, ni l'intérieur des macros ne sont comparés. L'équivalence entre la netlist routée et le RTL n'est établie qu'en simulation (§5), sur un programme, comme pour l'ECP5. Il reste aussi 523 réseaux en violation d'antenne (réparation au routage global seulement) et les violations de pente et de capacité de la §5 : un dessin à fabriquer demanderait de les réparer, et une marge de temps positive au coin typique (période d'environ 145 ns, ou un diviseur multi-cycle).

## 8. Fabrication

Rien n'a été commandé. Ordres de grandeur relevés le 2026-10-30 sur les pages des services (prix publics, susceptibles de changer ; aucune offre n'a été demandée) :

| Service | Procédé | Surface offerte | Prix public | Calendrier affiché |
|---|---|---|---|---|
| [Tiny Tapeout](https://www.tinytapeout.com/specs/analog) | sky130A (navettes « SKY 26a–c ») ; aussi IHP et GF180 | tuile d'environ 160 × 100 µm ([FAQ](https://tinytapeout.com/faq/)), quelques tuiles par projet | 70 € la tuile (page « Analog specs ») ; un seul exemplaire de la puce partagée par projet | selon la navette |
| [wafer.space, GF180MCU Run 3](https://www.crowdsupply.com/wafer-space/gf180mcu-run-3) | GF180MCU (180 nm, 5 niveaux de métal) | emplacement entier 3,93 × 5,12 mm (20,14 mm²), demi 9,9 mm², quart 1,94 × 2,53 mm (4,90 mm²) ; 1 000 puces nues par emplacement | entier 7 000 $ (prévente, close le 2026-09-30) puis 8 000 $ ; quart 2 000 $ puis 3 000 $ ; mise en boîtier COB + 1 500 $ | GDS au plus tard le 2026-12-16, livraison annoncée au 2e trimestre 2027 |
| chipIgnite (Efabless, Caravel) | sky130 | zone utilisateur de 10 mm² | 9 750 $ en 2021 (100 puces en boîtier) | Efabless a fermé début 2025 ([eeNews Europe](https://www.eenewseurope.com/en/tiny-tapeout-sees-industrial-boost-as-it-recovers-from-efabless-closure/)) ; pas d'offre équivalente vérifiée ici |

Tiny Tapeout annonce environ deux fois moins de densité sur GF180 que sur sky130 ([wafer.space](https://tinytapeout.com/news/wafer-space-partnership/)) : une surface sky130 se double à peu près pour GF180, et les macros SRAM OpenRAM de sky130 n'existent pas telles quelles en GF180 (il faudrait celles de GF180MCU).

**Ce que la surface mesurée implique.** Le cœur seul fait 5,83 mm² en sky130, dont 2,28 mm² de SRAM. Le système de la démonstration demande en plus la RAM de 32 Kio (16 macros de 2 Kio, 4,55 mm² hors canaux) et ses périphériques : environ 11 mm² sans les plots, plus que la zone utilisateur de Caravel (10 mm²). Pour Tiny Tapeout, le cœur seul représente quelque 360 tuiles de 160 × 100 µm : hors de l'esprit du service, fait pour des projets d'une à quelques tuiles. Sur GF180MCU, à densité moitié moindre, il faudrait de l'ordre de 20 mm² pour le cœur et la RAM : un emplacement entier de wafer.space (20,14 mm²) serait juste, à condition d'avoir des macros SRAM GF180 et un plan de masse plus serré que celui-ci (17 % d'occupation des cellules, choisi pour que le routage passe sans effort). Pistes pour réduire : banc de registres en latches ou en SRAM à plusieurs ports, diviseur multi-cycle, meilleur placement des macros.

## 9. Reproduction

Depuis Windows : `MSYS_NO_PATHCONV=1 wsl -d Ubuntu-24.04 -- bash <script>` ; tout se construit sous `~` (ext4). Entrées hors dépôt : le Verilog engendré avec `IADDR=12` (`GEN_OUT=hw/rtl/generated-iaddr12 IADDR=12 scripts/regen-verilog.sh`), une image `program0..3.hex` (`scripts/demo.sh`) et le `system.v` de bedrock2 (`deps/bedrock2/processor/integration/system.v`).

```bash
bash scripts/asic-setup.sh                                   # outils et PDK dans ~/asic-tools (une fois)
GEN=<Verilog> IMG=<image> SYSV=<system.v> bash scripts/asic-sim.sh        # partition : bus identique
GEN=<Verilog> CFG=core12 TAG=j9 bash scripts/asic-flow.sh                 # flux jusqu'au XOR ; écrit hw/asic/core12/resultats.txt
RUN=~/j9-work/asic/core12/runs/j9 bash scripts/asic-drc.sh                # DRC KLayout du GDS
NL=<netlist routée> GEN=<Verilog> IMG=<image> SYSV=<system.v> bash scripts/asic-gatesim.sh   # simulation aux portes
```

Étapes de LibreLane sautées par `asic-flow.sh` : `KLayout.Render` (vignette PNG ; échoue sur un GDS à plusieurs cellules de tête), `Magic.WriteLEF` et `Odb.CheckDesignAntennaProperties` (vue abstraite du cœur, inutile ici, plus de 7,5 Go) ; le flux s'arrête après `Checker.XOR`. Durées sur cette machine (6 fils, 13 Go partagés, 3 fils pour LibreLane) : synthèse environ 15 min, placement et arbre d'horloge environ 35 min, routage global et détaillé environ 1 h, fin du flux 15 min, DRC KLayout 19 min, simulation aux portes 10 min. Le résumé `hw/asic/core12/resultats.txt` ne contient ni date ni chemin : deux exécutions identiques donnent le même texte.

**LVS avec KLayout (2026-11-05).** `RUN=<exécution LibreLane> NOFILL=1 bash scripts/asic-lvs.sh` (1 h 25 environ avec `ASIC_JOBS=2`, 9 Go). Le dessin est le GDS élagué de `Magic.StreamOut` ; le schéma est la netlist routée `final/pnl/mkTop.pnl.v`, convertie en SPICE par `hw/asic/lvs/verilog2spice.py` (bus développés, concaténations lues du poids fort au poids faible, broches dans l'ordre des `.subckt` de la bibliothèque). Le jeu de règles `sky130.lvs` du PDK est lu et exécuté tel quel par `hw/asic/lvs/sky130_macro.lvs`, qui n'y ajoute que `blank_circuit` pour les macros SRAM et les limites du comparateur (`max_depth` 64, `max_branch_complexity` 100 000 ; sans effet sur le résultat final, gardées). Réglages : `scale` et `convert_subckts` vrais, `schematic_simplify` vrai, `net_only` faux, `combine`, `purge` et `purge_nets` faux, `verbose` faux (la comparaison reste muette pendant plus d'une heure). Résultat du septième essai : « Congratulations! Netlists match », code de sortie 0. Vérifié depuis un clone neuf (2026-11-05, `git clone` puis commit `b0ed0e2`, 113 min dont 109 de comparaison) : même SPICE (condensé `7397559e…`), mêmes conclusions.

*Variante allégée (`NOFILL=1`, `hw/asic/lvs/drop_fill.py`).* Du dessin et du schéma sont retirées les 747 033 instances de découplage (`decap_*`), de remplissage (`fill_*`), à constante (`conb_*`), les diodes d'antenne (`diode_*`) et les `or4b_2` (64) : sur ces trois derniers types, des composants ne sont pas extraits du dessin par le jeu de règles (résistances de polysilicium, diode, transistors P à seuil haut), et leurs circuits restent `NoMatch`. Pour que le dessin reste le même hors de ces composants, chaque instance retirée est remplacée dans la cellule de tête par son caisson N (sinon le caisson se coupe en 13 568 îlots et `VPB` se détache de `VPWR`) et, pour les diodes, par son métal (`li1`, `mcon`, métal 1) : la forme de leur broche relie deux tronçons de fil d'un même réseau, et sans elle 205 réseaux se coupaient (322 diodes). La variante complète n'a pas été menée à terme. **Ce qui n'est donc pas contrôlé :** les connexions d'alimentation des cellules de découplage et de remplissage ; que les constantes sont bien tirées ; l'existence et le raccordement des diodes d'antenne et des 64 `or4b_2` (leurs réseaux restent comparés, pas leurs composants) ; l'intérieur des macros SRAM (OpenRAM : un LVS de la macro seule, hors de portée ici). Ce qui l'est : toutes les autres cellules, leur câblage entre elles et aux macros (les 93 broches de chaque macro, appariées par nom), les 111 broches de tête, les caissons N.

*Pièges.* Un macro vide est supprimé du schéma par la simplification, avec ses instances : le sous-circuit factice porte un condensateur par broche (la simplification retire aussi les broches dont le réseau n'a aucun composant) que `blank_circuit` vide ensuite, sous les deux graphies du nom (le lecteur SPICE met les noms en majuscules) ; les broches laissées en l'air dans toutes les instances (32 sorties `dout0` de chaque macro, sans connexion) sont retirées du schéma, car le dessin du macro n'en a pas ; un circuit en échec (`NoMatch`) fait sauter la comparaison du circuit appelant (`mkTop` « Skipped ») ; le rapport `mkTop.lvsdb` se relit avec `pya.LayoutVsSchematic.read` et `xref()`, ce qui évite de refaire la comparaison pour diagnostiquer.

**Exécution de référence.** Elle a été faite par morceaux, au fil de la mise au point et des arrêts imposés par la mémoire partagée : synthèse de l'exécution `j9`, placement et routage global de `j9v`, routage détaillé et GDS de `j9w`, XOR de `j9x`, chaque morceau reparti de l'état final du précédent (option `INIT` d'`asic-flow.sh`), avec la configuration finale. La vérification en clone neuf refait tout d'une traite.

**Vérifié depuis un clone neuf** (2026-11-02/03 : `git clone` de `j9-asic` depuis GitHub au commit `4becc71`, dans `~/j9-work/fresh`). `scripts/asic-sim.sh` redonne le même journal du bus (condensé `cbe0105e…`) ; `scripts/asic-flow.sh` d'une traite depuis zéro (synthèse comprise, 3 fils) redonne la même netlist de synthèse (`f7a4d575…`), la même trajectoire du routage détaillé (75 842 → 0 violations), la **même netlist routée et le même DEF, octet pour octet** (`8d2874c2…`, `a14eeb0a…`), un résumé `hw/asic/core12/resultats.txt` **identique** ligne à ligne et le XOR sans différence ; `scripts/asic-drc.sh` : 0 violation. Les deux GDS diffèrent par leurs octets (un GDS porte sa date d'écriture). Durée : environ 3 h de flux (interrompu par une mise en veille du PC), 19 min de DRC.

**DRC de Magic par tuiles (2026-11-05).** `bash hw/asic/drc/run_tiles.sh` (sous WSL) après `hw/asic/drc/tile_gds.py` ; résultats dans `hw/asic/drc/magic-tuiles-resultats.txt`. Sur le dessin complet, Magic dépasse la mémoire (§5) ; sur le GDS allégé du LVS (`~/lvs-work/out9/mkTop.gds`, 99 039 instances, 172 Mo) il le lit en 97 s avec 2,4 Go, mais la vérification (`drc catchup`) d'une fenêtre `box` n'aboutit pas (200 µm : plus de 41 min, 3,2 Go ; 40 µm : plus de 20 min), Magic ayant tout à revérifier après la lecture. Méthode qui aboutit : KLayout découpe le GDS en 589 tuiles de 100 µm avec 4 µm de recouvrement (`tile_gds.py`, 16 s) ; Magic (jeu `drc(full)` du PDK, version 8.3 révision 623) vérifie chaque tuile dans son propre processus (`magic_tile.tcl`, `ulimit -v` 4 Go, 2 processus en parallèle, moins de 3,3 Go de mémoire au total) et on ne garde que les erreurs dont le centre est dans le cœur de la tuile. Les 229 tuiles qui ne touchent aucune macro prennent 2 à 3 s chacune. Les 8 macros SRAM (39 % de la surface) bloquent Magic (une tuile n'a pas fini en 25 min) : pour les 360 tuiles qui en touchent une, les instances de macro sont retirées du dessin avant le découpage (`-rd blank=`), le métal posé au-dessus restant. Durée totale : environ 25 min.

*Résultat :* **360 violations, toutes de la règle `li.6`** (aire minimale du métal local < 0,0561 µm², carrés de 0,17 × 0,17 µm). **Toutes sont dans l'emprise d'une cellule retirée par l'allègement** (319 `or4b_2`, 40 `conb_1`, 1 `fill_2`) ; sur les 45 tuiles hors macros qui en portent (560 lignes brutes, doublons de Magic), le même découpage du GDS **non allégé** donne **0 violation** : ce sont des artefacts de l'allègement, non du dessin. Aucune autre règle n'est violée sur les 589 tuiles. Le contrôle sur le GDS non allégé n'a pas été refait pour les tuiles voisines des macros (même motif, mêmes cellules).

*Ce que cette DRC ne couvre pas :* l'intérieur des 8 macros SRAM et leur jonction avec le reste (macros retirées ; voir le paragraphe suivant) ; les règles entre les cellules de découplage, de remplissage, à constante et diodes retirées et leur voisinage (la DRC KLayout du GDS complet, 0 violation, les couvre) ; les erreurs dont une dimension dépasse le recouvrement de 4 µm (règles de densité ou d'antenne, non vérifiées par ce jeu) ; les erreurs coupées par une arête de tuile sont attribuées à la tuile de leur centre. Un DRC Magic « propre » du dessin à fabriquer reste donc à faire sur une machine plus grande.

*Macro SRAM seule.* La DRC de Magic sur le fichier OpenRAM du PDK (`sky130_sram_2kbyte_1rw1r_32x512_8.gds`, hiérarchie conservée, sans découpage) aboutit en 502 s avec 4,3 Go de mémoire au plus : **2 235 078 violations** de 30 règles, dont 2 181 378 dans la matrice de cellules binaires (règles les plus touchées : `diff/tap.9`, `li.1`, `licon.8`, `poly.8`, `diff/tap.1`, `licon.5a`). Ce sont les règles ordinaires de Magic appliquées à un dessin de mémoire conçu pour les règles propres aux cellules mémoire de la fonderie (`poly.8` nomme explicitement le « SRAM core transistor ») ; ce résultat n'est ni une erreur de notre flux, ni un accord de la fonderie : il dit seulement que la DRC de Magic ne peut pas valider ces macros et qu'elles ne peuvent l'être que par leur fournisseur. Le chiffre n'a pas été rapproché d'une liste de dérogations du PDK.

## 10. core10 : mémoire d'instructions de 2^10 mots

Relevé du 2026-11-28, exécution `j9c`. **Le flux va jusqu'au bout (étape 59, `Checker.XOR`) mais n'est pas propre** : le routeur détaillé laisse 45 erreurs DRC. Le résultat donne un ordre de grandeur de la surface et de la puissance du cœur avec les 4 Kio d'instructions de la synthèse ECP5 ; ce n'est pas un dessin à fabriquer.

**Entrée et configuration.** Mêmes outils (LibreLane 3.0.16, sky130A `8afc834…`), même enveloppe de mémoire (`scripts/asic-bram.py`) et même période d'horloge (120 ns) que pour `core12`. Verilog engendré de la copie figée `verif/formal/gen/` (régénéré le 2026-11-03, postérieur à celui de la §5 ; `mkTop.v` sans commentaires `ad4fe64c…`), mémoire d'instructions de 2^10 mots en 2 macros SRAM de 2 Kio côte à côte en bas du plan de masse. Configuration `hw/asic/core10/config.json` : puce de 1 900 × 1 300 µm, densité de placement de 22 %, congestion tolérée au routage global (`GRT_ALLOW_CONGESTION`), antennes non réparées (`GRT_REPAIR_ANTENNAS` faux, `DRT_ANTENNA_REPAIR_ITERS` 0), routage jusqu'à met5. Commande : `GEN=$PWD/verif/formal/gen CFG=core10 TAG=j9c bash scripts/asic-flow.sh` ; résumé `hw/asic/core10/resultats.txt` (`scripts/asic-report.py`, même format que celui de `core12`).

**Résultats** (`core12` rappelé de la §5) :

| Mesure | core10 (`j9c`) | core12 |
|---|---|---|
| Puce (die) | 1,900 × 1,300 mm = **2,47 mm²** (cœur 2,41 mm²) | 5,83 mm² (cœur 5,73 mm²) |
| Macros SRAM | 2 × 2 Kio : 0,569 mm² (23 % de la puce) | 8 × 2 Kio : 2,28 mm² (39 %) |
| Cellules standard (logique, puits, horloge, diodes) | 76 494, 0,531 mm², soit 28,8 % de la surface hors macros | 100 383, 0,580 mm², 16,8 % |
| dont | 35 963 combinatoires, 2 837 bascules, 1 108 inverseurs, 10 310 tampons de réparation des temps, 601 cellules de l'arbre d'horloge, 25 675 puits, aucune diode | 36 199, 2 841, 1 055, 12 040, 725, 46 275, 1 248 diodes |
| Après synthèse (Yosys) | 0,396 mm² de cellules standard | 0,399 mm² |
| Cellules, remplissage et découplage compris | 432 742 | 846 072 |
| Routage | 5,06 m de fils, 492 958 vias | 5,30 m, 487 516 vias |
| **Erreurs DRC du routeur détaillé** | **45** | 0 |
| Différences XOR Magic/KLayout | 0 | 0 |
| Antennes | 1 353 réseaux en violation (1 874 broches) | 523 réseaux |
| Pente, capacité, sortance maximales | 23 211, 947, 59 violations | 24 510, 877, 61 |
| Puissance estimée (OpenROAD, activité par défaut) | 3,58 mW : 2,59 interne, 0,95 de commutation, 0,037 de fuite | 6,7 mW |

**Temps** (OpenSTA après extraction RC, période demandée 120 ns, coins `nom_*`) :

| Coin | Marge de setup | Fréquence atteinte | Marge de hold |
|---|---|---|---|
| typique (tt, 25 °C, 1,80 V) | −20,1 ns | **7,1 MHz** | +0,282 ns |
| lent (ss, 100 °C, 1,60 V) | −161,2 ns | 3,6 MHz | +0,875 ns |
| rapide (ff, −40 °C, 1,95 V) | +31,7 ns | 11,3 MHz | +0,037 ns |

La fréquence atteinte est l'inverse de (période − marge). Pire coin typique (`max_tt`) : −23,8 ns ; pire coin de tous (`max_ss`) : **−167,2 ns** ; 192 chemins en violation de setup, somme des marges négatives −5 301,6 ns. Hold : −0,087 ns au coin `max_ff`, 2 chemins en violation.

**Erreurs de routage.** Les 45 erreurs du routeur détaillé sont des courts-circuits (`Short`) sur met5, entre un réseau de signal et VPWR ou VGND. Leur nombre passe de 44 335 (itération 0) à 279 (itération 12) puis à 45 (itération 62). Un essai avec `RT_MAX_LAYER` à met4 (`j9d`, met5 réservée à l'alimentation) a donné un routage pire, environ 900 violations : il est abandonné et le réglage ne figure pas dans la configuration.

**Comparaison à `core12`.** La puce fait 42 % de la surface de `core12` (2,47 contre 5,83 mm²) : 2 macros SRAM au lieu de 8, pour une logique du même ordre (2 837 bascules et 35 963 cellules combinatoires contre 2 841 et 36 199). Au coin typique nominal, 7,1 MHz contre 7,3 MHz ; au pire coin typique, −23,8 ns de marge contre −20,2 ns ; au coin lent, 3,6 MHz dans les deux cas. La comparaison ne sépare pas l'effet de la taille de la mémoire de celui du Verilog (régénéré entre-temps) ni de celui du plan de masse.

**Écarts assumés.**

- Antennes non réparées, ni au routage global ni au routage détaillé : 1 353 réseaux en violation, contre 523 pour `core12` (réparation au routage global seulement).
- Densité de placement de 22 % : les cellules standard n'occupent que 28,8 % de la surface hors macros, pour étaler une logique très connectée (même choix que `core12`, §4).
- Congestion tolérée au routage global : le routage détaillé doit la résorber, et laisse ici 45 erreurs.
- Marges de setup négatives aux coins typique et lent (période de 120 ns non tenue) et marge de hold négative au coin `max_ff`, comme pour `core12`.

**Limites.**

- **45 erreurs DRC de routage non résolues** : le dessin n'est pas propre au sens du routeur. La comparaison XOR sans différence dit seulement que Magic et KLayout écrivent le même GDS, pas que ce GDS respecte les règles.
- L'essai `j9d` (plafond met4) n'améliore rien.
- Le relevé ne couvre ni la DRC KLayout du GDS complet, ni le LVS, ni la simulation aux portes de la netlist routée : non faits pour `core10`, contrairement à `core12` (§5, §9).
- Même statut hors preuve que le reste de la section 7 ; aucun écart de `docs/tcb.md` n'est modifié.
