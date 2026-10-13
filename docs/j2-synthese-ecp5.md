# J2 : du RTL aux portes (ECP5)

Relevé du 2026-10-12 et 2026-10-13, sur le Verilog régénéré par `scripts/regen-verilog.sh` (voir [j1-demo-ampoule.md](j1-demo-ampoule.md)), Yosys 0.33 (paquet Ubuntu), Verilator 5.020, `iverilog`.

## 1. Synthèse

`scripts/synth-ecp5.sh` : `synth_ecp5 -top mkTop -noflatten` sur `mkTop.v` + `mkBramInst.v` + les modules `FIFO2`, `SizedFIFO`, `RegFile` de la bibliothèque Verilog de `bsc`.

| Ressource | Quantité |
|---|---|
| Cellules au total | 75 007 |
| LUT4 | 41 121 |
| Bascules (`TRELLIS_FF`) | 2 493 |
| Additionneurs (`CCU2C`) | 384 |
| Multiplexeurs (`L6MUX21` + `PFUMX`) | 28 449 |
| RAM répartie (`TRELLIS_DPR16X4`) | 2 560 |

`mkTop` (processeur sans mémoire programme) : 24 550 LUT4 et 2 255 bascules, dont 1 024 pour le banc de registres. La mémoire programme de 1024×32 octets (module `RegFile`, 5 ports de lecture répliqués) occupe 15 753 LUT4 et 2 560 `TRELLIS_DPR16X4` : Yosys la place en RAM répartie, pas en blocs RAM. Le tout tient dans un ECP5 85k (≈ 83 000 LUT4), de justesse.

Cette synthèse n'a pas encore été placée-routée : fréquence atteignable et occupation réelle restent à mesurer avec `nextpnr-ecp5`.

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

## 4. Ce que J2 établit pour `docs/tcb.md`

| Écart | Avant | Après |
|---|---|---|
| T4 (Yosys, RTL → portes) | rien | équivalence **bornée** à 12 cycles pour `mkTop` (toutes entrées) + simulation aux portes identique sur 5 650 requêtes ; pas de preuve non bornée du processeur |
| T5 (placement-routage, bitstream) | rien | non traité : `nextpnr-ecp5` pas encore lancé |
