# J2 : du RTL aux portes (ECP5)

Relevé du 2026-10-12 et 2026-10-13, sur le Verilog régénéré par `scripts/regen-verilog.sh` (voir [j1-demo-ampoule.md](j1-demo-ampoule.md)), Yosys 0.33 (paquet Ubuntu), Verilator 5.020, `iverilog`.

## 1. Synthèse et placement-routage

Deux synthèses coexistent, avec des choix de mémoire différents ; il faut les distinguer.

**Synthèse hiérarchique du processeur seul** (`scripts/synth-ecp5.sh`, `-noflatten`) : sert aux contrôles d'équivalence et à la simulation de `scripts/gate-sim.sh`. La mémoire programme (module `RegFile`, 1024×32, 5 ports de lecture) y est mappée en **RAM répartie** (2 560 `TRELLIS_DPR16X4` + 15 753 LUT4), d'où des totaux gonflés : 41 121 LUT4, 2 493 bascules pour l'ensemble.

**Système complet placé-routé** (`scripts/pnr-ecp5.sh` : banc `system.v` avec RAM, SPI, GPIO + processeur régénéré, synthèse à plat, `nextpnr-ecp5`, dispositif LFE5UM5G-85F boîtier CABGA381 et contraintes de la carte d'évaluation, comme l'intégration de bedrock2) :

| Ressource | Utilisée / disponible |
|---|---|
| `TRELLIS_COMB` (LUT) | 26 812 / 83 640 (**32 %**) |
| `TRELLIS_FF` | 2 502 / 83 640 (2 %) |
| `DP16KD` (blocs RAM) | 18 / 208 (8 %) |
| Fréquence maximale | **36,58 MHz** (objectif 35 MHz : tenu) |

Le chemin critique (≈ 27 ns) traverse la logique de lecture des FIFO du pipeline, le calcul d'état du BTB et un signal de validation d'écriture. Ici la mémoire programme est mappée en blocs RAM. **Le design tient donc très largement dans le FPGA** ; ma remarque initiale « de justesse » venait de la synthèse hiérarchique et était fausse.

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

Piste non explorée : `eqy` / SymbiYosys (absents d'Ubuntu ; à installer depuis les sources, révisions à épingler), qui automatisent l'appariement des registres. À reprendre si T4 doit être fermé complètement.

### Périmètre non couvert

La mémoire programme (`RegFile`, 1024×32) et les FIFO (`FIFO2`) sont **hors** du contrôle borné de `mkTop` (boîtes noires identiques). Les FIFO se prouvent séparément (la FIFO de 32 bits est équivalente, preuve non bornée). La mémoire n'est validée que par la simulation au niveau des portes ci-dessous.

## 3. Simulation au niveau des portes

`bash scripts/gate-sim.sh` (après `scripts/diff-verilog.sh`, qui produit la référence RTL) : la netlist synthétisée, **mémoire programme comprise** (la RAM répartie ECP5 y est simulée avec les modèles de cellules de Yosys), est simulée avec Verilator sur le banc de la démo ampoule, puis comparée à la simulation RTL du même banc, requête par requête.

Résultat : **5 650 requêtes, aucun écart** sur l'instant, l'adresse, le sens d'écriture, le masque d'octets et la donnée. 69 de ces requêtes écrivent une donnée indéfinie dans le RTL (le programme écrit un registre non initialisé) : elles sont comparées sur tout sauf la donnée, car Verilator est à 2 états. Durée : 124 s, dont 109 s de compilation.

Cela couvre ce que le contrôle borné laisse de côté : la mémoire programme et les FIFO, et un scénario bien plus long que 12 cycles. Cela reste une simulation, sur un seul programme.

(Premier essai avec `iverilog`, abandonné : 1 662 requêtes en 50 minutes, identiques aux bits indéfinis près.)

### 3 bis. Système complet : le mappage de la mémoire change le comportement

`bash scripts/system-gate-sim.sh` simule la netlist du **système complet** (`system.v` + processeur, celui qui est placé-routé) et compare ses sorties externes (LED, horloge SPI, chip-select, ampoule, et MOSI aux fronts d'horloge) au RTL du même système, avec le même banc des deux côtés. Deux mappages de la mémoire par Yosys 0.33 :

| Netlist | Blocs RAM `DP16KD` | RAM répartie | Résultat |
|---|---|---|---|
| **défaut** (celle de `pnr-ecp5.sh`) | 18 | 0 | **ne démarre pas** : 2 transitions de sortie, contre 1 725 en RTL |
| `-nobram` | 0 | 4 608 | **équivalente au RTL** : 1 725 transitions identiques (instants compris), 848 échantillons de MOSI identiques |

Le défaut est reproduit par deux simulateurs indépendants (Verilator et `iverilog`, 4 états), sur les mêmes modèles de cellules de Yosys (`cells_sim.v`). Ce n'est donc pas un artefact de simulateur ; en revanche je n'ai pas établi s'il vient de la synthèse (Yosys 0.33, de 2023) ou du modèle de simulation de `DP16KD`. La variante `-nolutram` (blocs RAM conservés) échoue de la même façon : la cause est bien le mappage en blocs RAM, pas la RAM répartie.

**Conséquence.** Le placement-routage de la section 1 (36,58 MHz, 32 % des LUT) a été fait avec ce mappage à blocs RAM. Tant que le défaut n'est pas élucidé, **rien ne garantit que le bitstream correspondant fonctionnerait comme le RTL**. Les résultats de la section 3 (`gate-sim.sh`, mémoire en RAM répartie) restent valables pour la synthèse hiérarchique.

Une tentative de synthèse `-nobram -nolutram` (toute la mémoire en bascules) a été interrompue après 2 h 17 sans terminer.

Pistes : compiler une version récente de Yosys depuis les sources (révision à épingler) et refaire la comparaison ; isoler laquelle des RAM pose problème (mémoire programme du processeur ou RAM du banc) ; relire le modèle `DP16KD` de `cells_sim.v` (latence de lecture, comportement lecture/écriture simultanées).

## 4. Ce que J2 établit pour `docs/tcb.md`

| Écart | Avant | Après |
|---|---|---|
| T4 (Yosys, RTL → portes) | rien | équivalence **bornée** à 12 cycles pour `mkTop` (toutes entrées) + simulation aux portes identique sur 5 650 requêtes ; pas de preuve non bornée du processeur |
| T5 (placement-routage, bitstream) | rien | `nextpnr-ecp5` réussit (36,58 MHz pour 35 visés, 32 % des LUT, 18 blocs RAM) **mais** la netlist à blocs RAM ne se comporte pas comme le RTL en simulation (section 3 bis) : écart ouvert, pas de bitstream testé |
