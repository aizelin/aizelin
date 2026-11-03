# J2 : du RTL aux portes (ECP5)

**Français** · [English](j2-synthese-ecp5.en.md)

> **Mise à jour du 2026-10-14.** Les sections 1 à 3 de ce document portaient d'abord sur le processeur **sans** l'extension M. Le matériel régénéré avec M (J3a) a un autre profil : 38 122 LUT (45 %), 5,9 MHz. Voir [j3a-extension-m.md](j3a-extension-m.md). Depuis : contrôles bornés avec M (§2 ter), système complet aux portes avec M (§3 bis, 2026-10-25), programmes du Lab sur le processeur actuel aux portes (§3 quinquies, 2026-10-28) et programmes aléatoires du test différentiel aux portes (§3 sexies, 2026-10-29).

Relevé du 2026-10-12 et 2026-10-13, sur le Verilog régénéré par `scripts/regen-verilog.sh` (voir [j1-demo-ampoule.md](j1-demo-ampoule.md)), Yosys 0.33 (paquet Ubuntu), Verilator 5.020, `iverilog`.

## 1. Synthèse et placement-routage

Deux synthèses coexistent, avec des choix de mémoire différents ; il faut les distinguer.

**Synthèse hiérarchique du processeur seul** (`scripts/synth-ecp5.sh`, `-noflatten`) : sert aux contrôles d'équivalence et à la simulation de `scripts/gate-sim.sh`. La mémoire programme (module `RegFile`, 1024×32, 5 ports de lecture) y est mappée en **RAM répartie** (2 560 `TRELLIS_DPR16X4` + 15 753 LUT4), d'où des totaux gonflés : 41 121 LUT4, 2 493 bascules pour l'ensemble.

**Système complet placé-routé** (`scripts/pnr-ecp5.sh` : banc `system.v` avec RAM, SPI, GPIO + processeur régénéré, synthèse à plat, `nextpnr-ecp5`, dispositif LFE5UM5G-85F boîtier CABGA381 et contraintes de la carte d'évaluation, comme l'intégration de bedrock2) :

| Ressource | Utilisée / disponible |
|---|---|
| `TRELLIS_COMB` (LUT) | 26 802 / 83 640 (**32 %**) |
| `TRELLIS_FF` | 2 502 / 83 640 (2 %) |
| `DP16KD` (blocs RAM) | 18 / 208 (8 %) |
| Fréquence maximale | **35,88 MHz** (objectif 35 MHz : tenu, marge faible) |

Le chemin critique (≈ 27 ns) traverse la logique de lecture des FIFO du pipeline, le calcul d'état du BTB et un signal de validation d'écriture. Ici la mémoire programme est mappée en blocs RAM. **Le design tient donc très largement dans le FPGA** ; ma remarque initiale « de justesse » venait de la synthèse hiérarchique et était fausse.

Chiffres relevés le 2026-10-13 sur le système **avec la RAM corrigée** (écart T13, `scripts/fix-system-ram.py`, appliquée par `pnr-ecp5.sh`) : 5 min 47 s, graine 1. Avant la correction, la même graine donnait 26 812 LUT et 36,58 MHz : le placeur est sensible aux petits changements, la marge de 0,9 MHz ne doit pas être lue comme une garantie.

Aucun flux binaire n'a été généré ni testé : il n'y a pas de carte ECP5 sur cette machine.

## 2. Équivalence RTL ↔ netlist (écart T4 de `tcb.md`)

### Ce qui a été obtenu

**Contrôle borné d'équivalence, réussi à 12 cycles.** Un « miter » relie le RTL et la netlist (réduite à `mkTop` ; les sous-modules `FIFO2`, `SizedFIFO`, `mkBramInst`, `RegFile` sont coupés et leurs sorties deviennent des entrées communes). Yosys vérifie, pour **toutes** les séquences d'entrées sur 12 cycles (reset maintenu aux 2 premiers), que toutes les sorties sont identiques : `SAT proof finished - no model found: SUCCESS` (11,9 M variables, 31,5 M clauses, 18 minutes, 10,3 Go de mémoire au pic, limite de cette machine). À 4 cycles : 61 s.

**Ce que cela prouve, et ne prouve pas.** Aucune différence de comportement entre le RTL et la netlist n'existe dans les 12 premiers cycles après le reset, quelles que soient les entrées. Ce n'est pas une preuve pour toutes les durées : un défaut qui n'apparaîtrait qu'après plus de 12 cycles (état profond du pipeline, remplissage des FIFO, BTB) ne serait pas vu.

### Ce qui n'a pas abouti

L'équivalence **non bornée** par induction (`equiv_make` / `equiv_simple` / `equiv_induct`, flux natif de Yosys, sans `eqy` absent d'Ubuntu) n'a pas été obtenue sur `mkTop` : au mieux 354 points sur 9 820. Elle fonctionne sur de petits modules (FIFO de 32 bits : 172 points sur 172, preuve complète). Causes identifiées au fil des essais :

- les primitives `CCU2C` (additionneurs ECP5) portent l'attribut `lib_whitebox` et ne sont pas dépliées par `flatten` : il faut retirer cet attribut ;
- `expose` sans sélection exporte tous les signaux publics comme ports ;
- la synthèse supprime ou fusionne 268 bits de bascules (2 420 dans le RTL, 2 152 dans la netlist), ce qui laisse des états non appariés et casse l'induction ; je n'ai pas pu établir précisément lesquels.

Piste `eqy` / SymbiYosys : essayée le 2026-10-23, voir §2 ter (non aboutie).

### Périmètre non couvert

La mémoire programme (`RegFile`, 1024×32) et les FIFO (`FIFO2`) sont **hors** du contrôle borné de `mkTop` (boîtes noires identiques). Les FIFO se prouvent séparément (la FIFO de 32 bits est équivalente, preuve non bornée). La mémoire n'est validée que par la simulation au niveau des portes ci-dessous.

### 2 ter. Tentative d'équivalence non bornée avec `eqy` (C3, 2026-10-23) : **non aboutie**

**Outils** (installés hors dépôt dans `~/formal-tools` de WSL, versions épinglées) : `eqy` et `sby` au tag `yosys-0.33` (commits `6f88693` et `85dd50b`, appariés au Yosys 0.33 du paquet Ubuntu), Yices 2.6.5 (`8e6297e`, compilé depuis les sources), et le paquet `yosys-dev` 0.33-5build2 extrait sans installation (en-têtes pour compiler les plugins d'`eqy` ; un `yosys-config` sans `-lreadline` est dans `~/formal-tools/bin`). Environnement : `scripts/eqy-env.sh`. Reproduction : `GEN=<répertoire du Verilog> MODE=fine|mono bash scripts/eqy-rtl-netlist.sh` (`eqy/rtl-netlist.eqy`, `eqy/part-*.inc`) ; sorties dans `docs/c3-eqy/`.

**Entrée.** Verilog régénéré le 2026-10-16 (processeur de J3b ; `mkTop.v` SHA-256 `17fd2795…`), synthèse hiérarchique `synth_ecp5 -noflatten`, puis aplatissement des deux côtés. Périmètre : `mkTop` et ses FIFO ; la mémoire programme `RegFile` est **coupée** (ses sorties deviennent des entrées communes ; ses entrées sont comparées). Les 10 multiplieurs `MULT18X18D` de la netlist sont simulés par `eqy/mult18x18d-model.v`, **un modèle écrit ici** : Yosys 0.33 n'en fournit qu'une boîte noire.

**Résultats (aucun n'est une équivalence).**

| Essai | Résultat |
|---|---|
| Une partition par bit (4 254) | Yosys atteint 9,3 Go et est tué par le noyau (code 137) pendant l'écriture des partitions (36 min, deux fois). |
| `join *` : 261 partitions, induction de profondeur 5 (Yices), points de coupe internes appariés par nom | 31 min. **111 partitions sur 261 démontrées** (induction, `docs/c3-eqy/fine-prouvees.txt`). **150 donnent un contre-exemple dès l'étape 0** du cas de base (`fine-echecs.txt`), aucun délai dépassé. |
| Une seule partition (aucune coupe interne), délai 2 400 s | 11 min : contre-exemple au cas de base, plusieurs points d'appariement internes divergents (`mono-sortie.txt`). |

**Ce qui est établi** : seulement que les 111 partitions ci-dessus sont équivalentes *sous l'hypothèse que les points de coupe appariés par nom sont égaux* (hypothèse de partition d'`eqy`), et que l'état de chaque partition d'entrée est arbitraire. **Rien n'est établi sur `mkTop` entier.** Ne pas lire « 111 / 261 » comme une couverture.

**Diagnostic de ce qui bloque.** Les contre-exemples sont combinatoires : à valeurs égales des registres appariés, le cône du RTL et celui de la netlist donnent des valeurs différentes (exemple : `IF_proc_m13_priv_…_d1393`, RTL 0, netlist 4, registre d'instruction `pff_rv` quasi nul). Comme `eqy` laisse l'état initial arbitraire (`formalff -ff2anyinit`) et que la synthèse a fusionné ou supprimé des bascules (écart de 268 bits déjà noté plus haut, non apparié), deux explications restent possibles et **je n'ai pas pu les départager** : (a) une différence qui n'apparaît que dans des états inatteignables, à écarter par un invariant (par exemple des bits de validité du pipeline) ; (b) une différence réelle atteignable. Le contrôle borné depuis le reset (§2, 12 cycles) n'a pas été refait pour le matériel avec M, ce qui aurait tranché ; il n'a pas été lancé ici (la version sans M demandait 18 min et 10 Go). Piste suivante : imposer l'état de reset des deux côtés (cas de base) et ajouter les invariants du pipeline, ou reprendre le miter borné de `scripts/bmc-equiv.sh` sur le matériel actuel.

**Contrôle borné depuis le reset sur le matériel avec M (2026-10-23, `scripts/bmc-equiv.sh 4`, adapté : `GEN`, `WORK`, modèle `MULT18X18D`).** Même miter qu'en §2 (RAM programme coupée, reset maintenu aux 2 premiers cycles, toutes entrées libres ensuite, états initiaux nuls) : **`SUCCESS`, RTL et netlist indiscernables sur 4 cycles après le reset** (8,9 M variables, 24,0 M clauses, 473 s, **9,1 Go au pic** sur une machine de 11 Go). C'est tout ce qui est établi : à 4 cycles le pipeline n'est pas rempli, donc cela ne départage pas les contre-exemples d'`eqy` (leurs états sont peut-être atteignables plus tard). Profondeur 12 (celle du matériel sans M) non tentée : la mémoire du pic y dépasserait la machine. Pour départager il faudrait une machine avec plus de mémoire, ou des invariants du pipeline.

**Suite (2026-10-23/24) : BMC d'ABC depuis le reset, profondeur 140 avec M.** Le sat de Yosys (9 Go dès 4 cycles) est remplacé par un AIG du même miter (`scripts/abc-bmc-equiv.sh`, `eqy/reset-wrapper.v` : reset bas aux 2 premiers cycles, registres à 0, toutes les entrées libres ensuite ; AIG de 214 059 portes, 4 765 bascules ; même périmètre que ci-dessus, RAM programme coupée, modèle de multiplieur écrit ici). `bmc3` d'ABC : **aucune différence sur 60 cycles** (134 s, 0,5 Go) puis **sur 140 cycles** (28 min, 1,9 Go ; arrêt au délai fixé, pas sur un contre-exemple). Sorties : `docs/c3-eqy/abc-bmc2-sortie.txt`, `abc-bmc3-sortie.txt`. Réserves : `setundef -zero` met à 0 les bits indéfinis restants des deux côtés ; l'AIG est issu du miter, donc la fidélité du flux Yosys → AIG est supposée ; 140 cycles ne couvrent pas les durées plus longues (FIFO, BTB, divisions longues).

**PDR (preuve non bornée depuis le reset) : sans verdict.** `scorr` puis `pdr` d'ABC : arrêt par erreur de segmentation de `yosys-abc` après environ 35 min, sans verdict. `pdr` seul, délai 1 500 s : `UNDECIDED`. `&pdr` n'existe pas dans l'ABC de Yosys 0.33. rIC3 / AVY (moteurs de SBY) non essayés : non installés, téléchargement non demandé. La k-induction avec invariants de pipeline déduits des contre-exemples d'eqy n'a pas été faite.

**Autres moteurs non bornés d'ABC (2026-10-24), tous sans verdict :** `int` (model checking par interpolation, délai 1 500 s) : `UNDECIDED` ; `dprove` (enchaînement `scorr`, interpolation, PDR ; 4 011 s au total) : `UNDECIDED`, avec un miter réduit non résolu laissé par l'outil. Sorties : `docs/c3-eqy/abc-pdr-sortie.txt`. rIC3 a été installé ensuite avec accord (voir ci-dessous) ; AVY n'a pas été essayé.

**rIC3 v1.5.2 (2026-10-24), sans verdict.** Compilé depuis les sources (commit `02c12ff`, Rust `nightly-2025-12-07`, compilation avec `gcc` à la place de `clang`, `cmake`/`meson`/`ninja` de PyPI et en-têtes `mpfr` extraits d'un paquet Ubuntu, le tout dans `~/formal-tools`). Sur l'AIG du miter (4 765 bascules ; prétraitement de rIC3 : 3 bascules éliminées seulement) : IC3 dépasse 7,5 Go de mémoire réelle en 2 minutes (204 trames, aucun verdict ; le garde-fou l'a arrêté) ; k-induction : profondeur 76 atteinte en 84 min, ni contre-exemple ni preuve ; le mode portefeuille ne démarre pas sous une limite de mémoire. Détails : `docs/c3-eqy/ric3-sortie.txt`. Conclusion inchangée : aucune preuve non bornée de l'équivalence de `mkTop`, la profondeur 140 de `bmc3` restant le seul résultat positif.

**RVFI + riscv-formal : évalué, non réalisé** (le matériel n'expose que l'interface mémoire ; port RVFI à écrire, hors de cette session) : [docs/c3-eqy/rvfi-evaluation.md](c3-eqy/rvfi-evaluation.md).

**Abstraction du multiplieur : tentée, non aboutie (2026-10-24).** Idée : remplacer les produits du multiplieur par des entrées communes au RTL et à la netlist (`expose -input` sur le fil du produit), pour alléger IC3. Obstacles constatés : (1) dans le RTL les fils de produit font 256 bits et dans la netlist 64 bits, donc `miter` refuse l'appariement des ports ; (2) la synthèse a fusionné les quatre produits du RTL (`d578`, `d581`, `d572`, `d584`) en un seul dans la netlist (les trois autres noms sont des alias de `d578`), si bien que couper chacun séparément rend le RTL et la netlist incomparables ; il faudrait d'abord démontrer que ces quatre produits sont égaux dans le RTL. Rien n'a été commité pour cette piste ; l'hypothèse « le goulot d'IC3 est le multiplieur » n'est pas vérifiée.

**Sonde du multiplieur avec eqy (2026-10-24, `MODE=mulprobe`), sans verdict utile.** L'abstraction des produits étant impraticable (ci-dessus), j'ai regardé les quatre partitions de produit du premier essai eqy (`d572`, `d578`, `d581`, `d584`), qui avaient toutes échoué, en leur ajoutant les définitions des opérandes (`amend`). Elles échouent encore, dès le cas de base en moins de 2 s : la partition d'un produit n'est pas le multiplieur seul mais **toute la logique de sélection des opérandes** (lectures du banc de registres `proc_m4_rf`, tableau de marquage, registres d'étage `proc_m9_pff_rv`, `proc_m13_priv` : plus de 1 100 bits d'entrées libres), donc le contre-exemple peut venir d'un état incohérent entre ces registres (même ambiguïté que pour les 150 autres), et rien ne dit que le produit lui-même diffère. Le multiplieur n'est donc **ni confirmé ni infirmé** par ces essais ; sa seule couverture reste le BMC d'ABC (140 cycles) et le test `riscv-arch-test` sur le RTL. IC3 de rIC3 avec 10 Go : arrêté à 92 s (277 trames, sans verdict) ; le BMC de Yosys à profondeur 8 ou 12 n'a pas été tenté (déjà 9 Go à la profondeur 4, ABC fait mieux).

**Lecture d'ensemble.** Les 150 contre-exemples d'eqy sont donc, pour l'instant, **compatibles avec des états inatteignables** : depuis le reset, rien ne distingue RTL et netlist sur 140 cycles, ce qui est un fait positif mais **borné**. Aucune équivalence non bornée n'est établie. Références consultées : `docs/c3-eqy/references.md`.

## 3. Simulation au niveau des portes

`bash scripts/gate-sim.sh` (après `scripts/diff-verilog.sh`, qui produit la référence RTL) : la netlist synthétisée, **mémoire programme comprise** (la RAM répartie ECP5 y est simulée avec les modèles de cellules de Yosys), est simulée avec Verilator sur le banc de la démo ampoule, puis comparée à la simulation RTL du même banc, requête par requête.

Résultat : **5 650 requêtes, aucun écart** sur l'instant, l'adresse, le sens d'écriture, le masque d'octets et la donnée. 69 de ces requêtes écrivent une donnée indéfinie dans le RTL (le programme écrit un registre non initialisé) : elles sont comparées sur tout sauf la donnée, car Verilator est à 2 états. Durée : 124 s, dont 109 s de compilation.

Cela couvre ce que le contrôle borné laisse de côté : la mémoire programme et les FIFO, et un scénario bien plus long que 12 cycles. Cela reste une simulation, sur un seul programme.

(Premier essai avec `iverilog`, abandonné : 1 662 requêtes en 50 minutes, identiques aux bits indéfinis près.)

### 3 bis. Système complet : les blocs RAM, une fausse alerte puis un vrai résultat

`bash scripts/system-gate-sim.sh` simule la netlist du **système complet** (`system.v` + processeur, celui qui est placé-routé) et compare ses sorties externes (LED, horloge SPI, chip-select, ampoule, et MOSI aux fronts d'horloge) au RTL du même système, avec le même banc des deux côtés, pour deux mappages de la mémoire par Yosys 0.33 : blocs RAM `DP16KD` (défaut, c'est celui de `pnr-ecp5.sh`) et `-nobram` (RAM répartie).

**Correction du 2026-10-13.** Une version de ce paragraphe, écrite plus tôt le même jour, affirmait que la netlist à blocs RAM « ne démarre pas » et que la cause pouvait être Yosys. **C'était faux.** Cause réelle, vérifiée : dans Yosys 0.33, `module DP16KD` de `techlibs/ecp5/cells_sim.v` ne contient que des paramètres et des ports, **aucun `assign` ni `always`** : ses sorties ne sont jamais pilotées, donc toute lecture de bloc RAM rend `x`. Les deux simulateurs (Verilator, `iverilog`) donnaient le même résultat parce qu'ils lisaient le même fichier vide. Ce n'était pas une anomalie de la synthèse, et le constat « la netlist du placement-routage est suspecte » n'était pas fondé.

**Ce qui a été fait.** `scripts/mk-dp16kd-sim.py` insère dans une copie de `cells_sim.v` un modèle comportemental de `DP16KD` (deux ports, largeurs 1/2/4/9/18, modes d'écriture `NORMAL`/`WRITETHROUGH`/`READBEFOREWRITE`, remise à zéro synchrone ou asynchrone, octets de 9 bits autorisés séparément en largeur 18). Deux contrôles :

1. **Module `ram` seul** (4 mémoires d'octets de 8 192 mots, mappées sur 16 blocs RAM de largeur 2) : banc aléatoire de 20 000 cycles (lectures, écritures partielles, adresses dans et hors de la zone initialisée), RTL contre netlist : 7 606 lectures comparées, **0 écart**. Avec le `cells_sim.v` d'origine : 7 606 écarts sur 7 606.
2. **Système complet**, netlist par défaut (18 `DP16KD`) : **équivalente au RTL** (voir le tableau ci-dessous).

| Netlist | `DP16KD` | RAM répartie | Résultat |
|---|---|---|---|
| **défaut** (celle de `pnr-ecp5.sh`), avec le modèle de `scripts/mk-dp16kd-sim.py` | 18 | 0 | **équivalente au RTL** : 1 725 transitions de sortie identiques (instants compris), 848 échantillons de MOSI identiques |
| `-nobram` | 0 | 4 608 | **équivalente au RTL** : mêmes nombres (ne dépend pas du modèle de `DP16KD`) |

**Relancé le 2026-10-25** sur le matériel actuel (Verilog de C4b : extension M, CSR, traps, PMP ; RAM corrigée à la source, `patches/bedrock2/0008`) : les deux netlists (18 `DP16KD` ; 4 608 `TRELLIS_DPR16X4`) sont **équivalentes au RTL**, 1 709 transitions de sortie et 840 échantillons de MOSI identiques. Le script ne tournait plus depuis l'extension M ; trois corrections : modèle des multiplieurs `MULT18X18D` (`eqy/mult18x18d-model.v`, Yosys 0.33 n'en a pas), `--converge-limit 1000000` pour les netlists (les chaînes de retenue des multiplieurs forment des boucles combinatoires apparentes que Verilator résout par itérations ; avec la limite par défaut de 100, la simulation s'arrêtait au premier front sur « Active region did not converge »), compilation à 2 tâches par défaut (avec 6, g++ épuisait les 13 Go de WSL sur la netlist de 75 Mo).

**Ce que cela ne prouve pas** (à garder en tête, et consigné dans `tcb.md`, T4/T5) : le modèle de `DP16KD` est **le mien**, écrit d'après la description publique des blocs RAM et d'après les paramètres que Yosys produit ; je n'ai pas de modèle fourni par Lattice pour le confronter, ni de carte. Deux hypothèses précises :

- *Disposition de l'initialisation* : en largeur inférieure à 9, Yosys range 8 bits de données par groupe de 9 (les `INITVAL` produits ont le motif `0x1feff` : bits 8 et 17 à zéro), et mon modèle fait de même. Le simulateur et Yosys sont donc d'accord, mais cela ne prouve pas que le silicium lit ces bits ainsi.
- *Comportement lecture/écriture* : modes `NORMAL`, `WRITETHROUGH`, `READBEFOREWRITE` selon ma lecture de la documentation de Lattice.

Ce que le test valide est le **câblage** choisi par Yosys (adresses, autorisations d'écriture, horloges, modes), pas le silicium. Le placement-routage de la section 1 n'est donc plus suspect, mais **aucun bitstream n'a été généré ni testé sur carte**.

Une tentative de synthèse `-nobram -nolutram` (toute la mémoire en bascules, 32 000 bits) a été interrompue après 2 h 17 sans terminer, et abandonnée : elle n'apportait plus rien.

## 3 ter. Test différentiel aléatoire RV32I (RTL contre interpréteur indépendant)

`bash scripts/rv32i-random.sh [graines] [instructions] [première graine]` : pour chaque graine, `verif/rv32i-random/gen.py` produit un programme aléatoire (LUI, AUIPC, OP-IMM, OP, chargements et rangements alignés de 1/2/4 octets, branches, JAL et JALR vers l'avant) et l'exécute avec un interpréteur RV32I écrit pour l'occasion (une centaine de lignes, **indépendant** de Kami, de riscv-coq et de Bluespec). Le même programme tourne sur le système complet RTL (`system.v` + `mkTop` régénéré, Verilator, 2 états). On compare les 30 registres et 1 024 mots de la zone de données.

**Résultat** : 2 000 graines de 800 instructions (≈ 1,6 million d'instructions exécutées), **2 000 / 2 000 concordantes**, en 128 s. Sensibilité vérifiée par mutation de l'interpréteur (`blt` pris pour `bltu`, `sra` pris pour `srl`) : les graines divergent bien (11 / 20 et 14 / 30 concordantes).

**Ce qui a été trouvé en chemin : l'écart T13** (voir `tcb.md`). Avec la RAM d'origine de `system.v`, 0 graine sur 300 concordait. La cause n'est pas le processeur : la RAM applique l'autorisation d'écriture d'octet par voie au lieu de l'appliquer à l'octet de donnée, ce qui contredit la mémoire de Kami pour `sb`/`sh` à un décalage non nul. Les écritures de mot ne sont pas touchées, ce qui explique que la démo ampoule n'ait rien montré. Le test utilise une RAM corrigée (`scripts/fix-system-ram.py`, quatre remplacements) ; `STOCK=1` rétablit la RAM d'origine pour constater l'écart. **Depuis le 2026-10-25**, la RAM est corrigée à la source (`patches/bedrock2/0008`, appliqué par `scripts/j0-build.sh`) ; `STOCK=1` relit la RAM d'origine dans le sous-module (écart T13 fermé, voir `tcb.md`).

**Limites.** Accès alignés seulement (le cœur ne dit rien des accès mal alignés, voir `gap-analysis.md`) ; pas de FENCE/ECALL/CSR (les instructions M ont été ajoutées le 2026-10-14, voir [j3a-extension-m.md](j3a-extension-m.md)) ; sauts en avant seulement (donc pas de boucles, mais les prédictions du BTB sont exercées par les branches) ; simulation du RTL, **pas** de la netlist ; ce n'est pas `riscv-formal` (port RVFI à faire) ; `riscv-arch-test` est traité en §3 quater.

## 3 quater. Tests d'architecture RISC-V (riscv-arch-test 3.9.1), RV32I + RV32M

`scripts/arch-test.sh` exécute les tests officiels (`riscv-test-suite/rv32i_m/I` et `M`, tag 3.9.1) sur le RTL **avec l'extension M** (voir [j3a-extension-m.md](j3a-extension-m.md)), et les compare à **QEMU 8.2.2** (`qemu-system-riscv32`, machine virt) comme modèle de référence indépendant. Cette version du dépôt ne fournit plus les signatures de référence (elles sont générées par un modèle de référence via RISCOF) : chaque test est donc exécuté deux fois, sur le RTL (Verilator, signature lue dans la RAM après un nombre de cycles fixé) et sur QEMU (signature imprimée sur l'UART par la macro de fin de test), et les signatures sont comparées mot à mot.

**Résultat : 45 tests sur 45 identiques à QEMU** (37 de l'extension I, 8 de l'extension M), de 36 à 756 mots de signature.

Ignorés, par choix de périmètre : `fence-01` (la spécification riscv-coq utilisée ne définit pas `fence` : c'est un cas « hors théorème » du processeur) et `misalign1-jalr-01` (saut vers une adresse non alignée : le cœur n'a pas de traps). Mise à jour du 2026-10-28 : les deux sont exécutés depuis, `misalign1-jalr-01` depuis les traps de J3b, `fence-01` depuis `misa-fence` (`fence` est un nop dans riscv-coq, [misa-fence-cadrage.md](misa-fence-cadrage.md) §5).

**Contrainte découverte : la taille de la mémoire programme.** Le cœur copie `2^IADDR` mots dans sa mémoire d'instructions au démarrage (IADDR = 10 dans la démo ampoule, soit 4 Ko). Les tests d'architecture sont bien plus gros : ≈ 13 Ko pour les tests arithmétiques, 225 à 300 Ko pour `beq/bne/blt/bge/bltu/bgeu`, 1,7 Mo pour `jal`. `scripts/regen-verilog.sh` accepte donc `IADDR` et `GEN_OUT` (Verilog régénéré avec une mémoire programme de `2^IADDR` mots, la RAM de `system.v` étant dimensionnée par `LGSZW`) ; les commandes sont dans l'en-tête de `arch-test.sh` : IADDR = 12 (16 Ko) pour les 38 tests courants, 16 pour `beq`, 17 pour les autres branchements, 19 pour `jal`. La preuve de raffinement est paramétrique en cette taille (`3 <= instrMemSizeLg <= width - 2`, hypothèse de `KamiProc.v`), donc ces variantes sont des instances du même processeur vérifié ; elles ne sont **pas** le Verilator de la démo ampoule (IADDR = 10).

**Ce que cela apporte** : une vérification contre un modèle indépendant et des vecteurs de test écrits par l'organisme de normalisation (couvrant les cas limites de chaque instruction), sur le Verilog qui sort de Kami → Bluespec → bsc. C'est un contrôle de T2/T3, pas une preuve. Limites : instructions de base uniquement (pas de CSR, de traps ni de `fence`) ; accès non alignés ignorés ; deux modèles de référence seulement (QEMU et l'interpréteur de `rv32i-random.sh`) ; pas de RVFI/riscv-formal.
**Ajout du 2026-10-28 : la spécification elle-même.** Avec `SPEC_RUN` (pilote `verif/spec/spec_run.ml`, construit par `scripts/spec-check.sh`), `scripts/arch-test.sh` exécute aussi chaque test sur la spécification des théorèmes extraite de Coq (`SpecExec.exec_step`), à partir de la même image que le matériel, et compare sa signature à celle de QEMU : les 38 tests exécutables avec une RAM de 32 Kio (30 de I, 8 de M) sont identiques. C'est un contrôle direct de T2, et non plus seulement à travers le matériel qui raffine la spécification (détails : [spec-executable.md](spec-executable.md) §5).

## 3 quinquies. Les programmes nus d'Aizelin Lab aux portes (2026-10-28)

`scripts/prog-gate-sim.sh` exécute les cinq programmes nus d'Aizelin Lab (`verif/lab/prog/` : `bonjour`, `ampoule`, `calcul`, `tri`, `trap`) sur le **processeur aux portes** et sur le RTL, avec le même banc. Contrairement aux mesures du §3 (faites avant l'extension M), c'est le matériel actuel : M, Zicsr, traps, PMP, `misa` (Verilog de `main` à `551e388`).

- **Montage.** Seul le processeur est synthétisé (`synth_ecp5 -top mkTop -noflatten`, comme `scripts/synth-ecp5.sh`) : 49 371 LUT4, 2 837 bascules, 10 `MULT18X18D`, et la mémoire programme de 2^10 mots en 2 560 `TRELLIS_DPR16X4`. `system.v` reste en RTL (RAM, port de sortie, émetteur série de `scripts/add-uart.py`, `UART=1`) : sa RAM lit alors l'image au démarrage de la simulation, et une seule synthèse sert aux cinq programmes, alors que dans la netlist du système complet (§3 bis) l'image est figée dans les blocs RAM. Modèles de simulation des §3 bis et 2 ter (`DP16KD` refait, `eqy/mult18x18d-model.v`), `--converge-limit 1000000`.
- **Comparaison.** Toutes les transitions des sorties externes (LED, ampoule, SPI, broche série), instants compris, et les octets décodés sur la broche série, qui doivent être la sortie attendue du programme (ligne `#@ attendu` de la source).
- **Résultat : les cinq programmes identiques** : `ampoule` 96 transitions et 20 octets, `bonjour` 141 et 19, `calcul` 573 et 93, `trap` 874 et 130, `tri` 481 et 75 ; chaque fois la sortie attendue. Simulation de la netlist : 76 à 402 s par programme.
- **Vérifié depuis un clone neuf** (2026-10-29) : scripts et programmes d'un clone neuf de `lab-3d` (`~/lab3d/fresh`, commit `4bb9db3`), Verilog régénéré dans le clone neuf `fresh13` (`main` à `551e388`) ; synthèse refaite, mêmes cellules (49 371 LUT4, 2 837 bascules, 10 `MULT18X18D`, 2 560 `TRELLIS_DPR16X4`), les cinq programmes identiques avec les mêmes nombres de transitions et d'octets ; simulation de la netlist : 44 à 192 s par programme.
- **Remesuré sur le Verilog final d'`isa-conf2`** (2026-11-03, clone neuf `~/risc-v-fresh17` à `d138237`, lu seulement ; `scripts/lab-refresh.sh`, étape `portes`) : 49 905 LUT4, 2 835 bascules, 10 `MULT18X18D`, 2 560 `TRELLIS_DPR16X4` ; **les huit programmes identiques**, chaque fois avec la sortie attendue : `ampoule` 96 transitions et 20 octets, `asynchrone` 990 et 140, `bonjour` 141 et 19, `calcul` 573 et 93, `minuteur` 1 499 et 217, `pmp` 739 et 109, `trap` 874 et 130, `tri` 481 et 75 ; simulation de la netlist : 29 à 237 s par programme. `minuteur` et `asynchrone` règlent le comparateur du CLINT par le banc (`#@ banc +mtimecmp`), dont le dépôt est ainsi vérifié aux portes. Pour `asynchrone`, dont l'instant d'interruption est calé sur les traces du Lab (mémoire programme de 4 096 mots, recopiée depuis la RAM au démarrage à un mot par cycle), le banc avance le comparateur de 3 072 cycles, puisque la mémoire de 1 024 mots se remplit plus tôt d'autant : sans ce décalage, l'interruption tombait au tour 31 au lieu du tour 10, la netlist restant identique au RTL.

Ces programmes exercent ce que l'image du système n'exerce pas : `mul`, `divu`, `remu` (donc les multiplieurs `MULT18X18D` et la division combinatoire), les traps du mode M (`ecall`, `ebreak`, instruction illégale, saut mal aligné), la lecture de `misa` et un `lw` mal aligné. C'est une simulation sur un banc, avec des modèles de cellules écrits ici pour deux d'entre elles : **T4 reste ouvert**, un peu plus atténué. Avec la mémoire programme de 2^12 mots (`generated-iaddr12`), la netlist fait 141 Mo de Verilog et g++ ne l'avait pas compilée après 45 min : d'où 2^10 mots par défaut, assez pour ces programmes.

## 3 sexies. Les programmes aléatoires du test différentiel aux portes (2026-10-29)

`scripts/random-gate-sim.sh` reprend le montage du §3 quinquies (processeur seul synthétisé par `synth_ecp5 -top mkTop -noflatten`, `system.v` en RTL, ici avec le CLINT et sans émetteur série) et le banc de `scripts/rv32i-random.sh` (`verif/rv32i-random/tb.v`) : chaque programme de `verif/rv32i-random/gen.py` est exécuté aux portes et en RTL ; la sortie complète du banc (les trois zones de la mémoire finale et le nombre de cycles) doit être la même, puis égale à la référence de `gen.py` (pour `TIMER`, après rejeu des interruptions que le matériel a prises, comme dans `rv32i-random.sh`).

- **Variantes.** `base` (RV32IM), `CSR` (Zicsr sur les CSR du cœur), `TRAP` (`ecall`, `ebreak`, instructions illégales, sauts mal alignés), `IRQ` (interruptions logicielles MSIP, mode U ; depuis `isa-conf`, où `mip.MSIP` est en lecture seule, mode U sans interruption), `TIMER` (interruptions de timer : le fil MTIP vient du CLINT, en RTL), `PMP` (régions TOR aléatoires, fautes de chargement, de rangement et de fetch en mode U).
- **Premier passage** (Verilog de `main` à `551e388`, netlist du §3 quinquies, graines 1 à 10 de chaque variante) : **60 programmes sur 60 identiques** aux portes et en RTL, cycle pour cycle, et égaux à la référence ; 2 730 à 9 809 cycles par programme, 10 à 49 s de simulation de la netlist.
- **Depuis un clone neuf** (`git clone` de `lab-3d` au commit `83ff5e1`, même Verilog, synthèse refaite : mêmes cellules, 49 371 LUT4, 2 837 bascules, 10 `MULT18X18D`, 2 560 `TRELLIS_DPR16X4`) : graines 1 à 30 de chaque variante, **180 programmes sur 180 identiques** aux portes et en RTL et égaux à la référence ; 2 726 à 10 396 cycles, 9 à 86 s de simulation de la netlist par programme, 1 h 51 en tout ; les graines 1 à 10 redonnent exactement les nombres de cycles du premier passage.

Ce que cela ajoute au §3 quinquies : les interruptions, logicielles et de timer, prises au milieu d'un programme, le mode U et la PMP, que les programmes du Lab n'exercent pas. Cela reste une simulation sur un banc, avec des modèles de cellules écrits ici : **T4 reste ouvert**, un peu plus atténué.

## 4. Ce que J2 établit pour `docs/tcb.md`

| Écart | Avant | Après |
|---|---|---|
| T4 (Yosys, RTL → portes) | rien | équivalence **bornée** à 12 cycles pour `mkTop` (toutes entrées) + simulation aux portes identique sur 5 650 requêtes ; pas de preuve non bornée du processeur (avec M : borné à 140 cycles depuis le reset par ABC ; système complet, programmes du Lab et programmes aléatoires de `gen.py` identiques aux portes en simulation) |
| T5 (placement-routage, bitstream) | rien | `nextpnr-ecp5` réussit (35,88 MHz pour 35 visés, 32 % des LUT, 18 blocs RAM) et la netlist à blocs RAM se comporte comme le RTL en simulation **avec un modèle de `DP16KD` écrit ici** (section 3 bis, hypothèses non vérifiées contre le silicium) ; pas de bitstream testé |
