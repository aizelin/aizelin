# T14 — borne en cycles sur la sortie

**Français** · [English](t14-borne-cycles.en.md)

## 1. Énoncé

Depuis un état du processeur relié à la phase `k` du programme (`GoodO k`), le processeur atteint au plus `9 · B` cycles d'horloge plus tard un état relié à la phase `k + 1`, où `B = 37 440` est une borne explicite en pas de la spécification. Ce chiffre vaut pour l'image à trois processus **sans interruptions** (commit `d131d5b3`) ; `KSafeN` et `KHwCycles` ne compilent pas sur l'image actuelle, pour laquelle cette borne n'est pas démontrée. Le théorème ne dit pas qu'un caractère est émis sur le port 0x1001200c dans ce délai (§3). Deux moitiés, qui ne vivent pas dans le même outil :

- **(L) logiciel**, théorème Rocq sur la machine de spécification : depuis un état `GoodO k`, toute exécution atteint `GoodO (k+1)` en au plus `B` pas.
- **(M) matériel**, propriété SymbiYosys sur le Verilog engendré : au moins un retrait tous les 9 cycles après le chargement.

La composition (cycle d'horloge → règle de Kami → pas de la spécification) est un théorème Rocq **conditionnel** : `KHwCycles.hw_char_cycles`. T14 reste ouvert (§4).

## 2. Résultats

| Résultat | Fichier | Énoncé |
|---|---|---|
| `output_char_steps_img` | `KSafeN` | (L) : `B = 12 · (17 + Bk_img) = 37 440` pas, `Bk_img = 3 103`. Douze phases au plus par caractère (trois processus ; mesure `KOut.mu`, de 1 à 12) ; chacune : phase utilisateur ≤ 17 instructions, puis cycle du noyau ≤ 3 103 (entrée 42, tremplin 9, noyau compilé `2 466 + 133 · capn`, sortie 54). Sans hypothèse matérielle |
| `kernel_trap_compiled_N` | `KKernelCost`, `KKernelCostLog` | le noyau compilé s'exécute en `KERNEL_COST_B capn = 2 466 + 133 · capn` pas de la plateforme de base (borne du modèle de coût de bedrock2, large : mesure 331 au plus) |
| `p4mm_hwsimR`, `p4mm_cycles_bound` | `KamiHwSim`, `KernelHwSim` | une trace de `p4mm` est une simulation de la spécification (`HwSimR`) ; avec un cycle `cyc` par pas et `Hgap_K`, un état de la spécification qui atteint `P` en `n` pas est atteint en `9 n` cycles |
| `loaded_stable` | `KamiHwLoaded` | « chargé reste chargé » : `pgmInit`/`pgmInitEnd` exigent `pinit` faux, les sept règles d'exécution et `irqSample` ne le changent pas |
| `reset_boot_steps` | `KResetN` | de tout état de reset, `boot.s` atteint `GoodO 0` en 26 pas de spécification |
| `hw_served` | `KServed` | toute trace de `p4mm` depuis la mise sous tension est reliée à une machine dont la mémoire n'a que des adresses < 32 768 (fenêtre RAM de `system.v`) et dont le journal est un `outlog j` (écritures au port seulement) ; `KernelDom.sat_dom` en est le cœur |
| `hw_char_cycles` | `KHwCycles` | voir §3 |
| `full_gap_prove` | `verif/formal/top_gap_props.v` | (M), induction sur `mkTop.v` avec le vrai `system.v` : `f_gap ≤ 8` après le chargement, tant qu'aucune requête ne vise une adresse non servie par `system.v` (`f_lost`) |
| `full_load_prove`, `full_load_mut` | idem | pendant le chargement, une règle de chargement tire au moins tous les 4 cycles (`LOAD_N = 3`) ; la contre-épreuve (moniteur aveugle, `LOAD_MUT_NOEV` : aucune règle de chargement vue) échoue comme attendu ; le mutant `LOAD_N = 0` n'est pas réfutable dans l'image à `IADDR = 14` (une règle de chargement tire à chaque cycle) |

Axiomes des théorèmes Rocq : `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq` (`KResetN.reset_boot_steps` : les deux premiers seulement ; relevé complet dans les `Print Assumptions` de `kernel-build.sh` au commit `d131d5b3`).

## 3. Énoncé de `hw_char_cycles`

Pour une exécution `os`, `us`, `ls` du processeur `p4mm` (un indice par pas de Kami) et un cycle d'horloge `cyc` par pas, depuis un indice `i` où `os i` est relié à une machine `s` au-dessus d'une machine ombre `s0` avec `GoodO k s0`, `Unch`, `IrqOff` : il existe `d ≥ i` avec `time d ≤ time i + 9 · 37 440` (336 960) tel que `os d` est relié à une machine au-dessus d'une ombre `GoodO (k + 1)`. `time i` est le cycle où l'état avant le pas `i` est disponible. **Portée.** `RR` relie le compteur de programme, les registres et la mémoire du processeur à ceux de la machine, mais il ne relie pas le journal de la machine aux étiquettes `ls` : la trace qui porte ce journal est quantifiée existentiellement. Le théorème borne donc le passage d'une phase du programme à la suivante, pas l'émission d'un caractère. Sur la machine de spécification, `output_char_steps_img` porte bien sur le journal. `KHwOut.hw_output` relie les étiquettes au journal, sans borne de temps ; les deux ne sont pas composés.

Hypothèses nommées :

- `Hgap_K` : pour tout cycle `c ≥ c0`, un pas retirant de Kami (`retb`) a son cycle dans `[c, c + 8]`. `c0` est le cycle où le chargement est terminé et le théorème demande `c0 ≤ time i` : la propriété matérielle remet son compteur à zéro tant que `pinit` est faux, elle ne vaut pas avant.
- `Hstep`, `Hnext` : la trace est une exécution de `p4mm`, et `cyc` associe à chaque pas le cycle du Verilog qui le réalise (T3, T6, hors Rocq).
- `Hre0` : `os 0` est atteignable. `Hcyc_mono` : `cyc` est croissante.

Le timer est un oracle : la machine ombre a les interruptions désactivées, la borne vaut pour toute valeur du fil de timer ; un programme qui réactiverait les interruptions sortirait du périmètre.

## 4. Ce qui reste ouvert

**Du reset au premier caractère.** Aucun théorème unique ne compose démarrage, chargement et `hw_char_cycles`. Les morceaux : `boot.s` compté en 26 pas (Rocq) ; le chargement, borné par `full_load_prove` (intervalle entre deux événements de chargement, pas le chargement comme théorème Rocq) composé à la main avec la mesure `MuIs` de `KamiHwProg` (au plus `2 · 4096 + 2` règles), soit au plus `4 · (2 · 4096 + 2)` cycles (mesuré : ≈ 4 105) ; puis `hw_char_cycles`. Le lien de ces propriétés Verilog avec les mesures Rocq est de même nature que `Hgap_K` (T3).

**`Hgap_K`.** L'écart avec la propriété SymbiYosys n'est pas un renommage : `f_retire` de `top_gap_props.v` compte `repLd`, `repLdZ`, `repSt`, `reqLdF`, `reqStF`, `wbNm`, `wbNmZ` (règles de `mkTop.v`), alors que le `retiring` de Kami (`KamiPipeProg`) compte `wbNm`, `wbNmZ`, `reqLdF`, `reqStF`, `processLd`, `processSt` ; les deux dernières sont des règles de la mémoire, que `system.v` réalise et que `mkTop.v` n'a pas. `Hgap_K` se réduit à un énoncé unique `HgapHw`, conjonction de :

- **(a)** une propriété SymbiYosys : dans toute fenêtre de 9 cycles après le chargement, le Verilog engendré tire une règle de l'ensemble de Kami (un des quatre retraits `wbNm`/`wbNmZ`/`reqLdF`/`reqStF`, ou la réponse mémoire `repLd`/`repLdZ`/`repSt` à une requête prise en compte par `system.v` dans un délai borné) ; refaire l'induction de `top_gap_props.v` avec l'état de `system.v` : 1 à 2 semaines ;
- **(b)** le lien T3/T6 : le cycle où `WILL_FIRE_RL_*` est vrai est le cycle `cyc` de l'étiquette de Kami correspondante (fidélité des 24 règles `FidSVFinal.rule_fidelity_text`, ordonnanceur de `bsc` vérifié par SymbiYosys, `t3-ordonnanceur.md`) et `system.v` réalise `sysMem` (`KSysMem`, non mécanisé). Hors Rocq ; sa fermeture dépend de T3 et T6, ouverts.

Estimation : 3 à 5 semaines pour (a) et la rédaction de la réduction ; (b) n'est pas chiffrable ici. Non lancé.

## 5. Reproduction

`scripts/kernel-build.sh` compile `proofs/kernel` et relève les `Print Assumptions` (dont `KHwCycles.hw_char_cycles`, `KResetN.reset_boot_steps`, `KServed.hw_served`, `KamiHwLoaded.loaded_stable`). Les fichiers de comptage `KernelUTN`, `KernelUProdN`, `KernelUConsN`, `KernelUSysN`, `KernelMTN`, `KernelSnipN`, `KernelMT2N`, `KernelBootN`, `KCycleN`, `KSafeN`, `KResetN` sont engendrés par `scripts/mk-utn.py`, `mk-mtn.py`, `mk-bootn.py`, `mk-cyclen.py`, `mk-leafn.py`, `mk-resetn.py` ; `KHwCycles.v` est tenu à la main. `KHwCycles`, `KResetN`, `KServed` et `KSafeN` sont exclus du build par défaut (`DEFAULT_EXCLUDE`) et ne compilent pas sur l'image actuelle ; les rejouer au commit `d131d5b3`. `KSafeN` a depuis été modifié à la main ; `mk-leafn.py` produit encore la version à 6 phases. Propriétés SymbiYosys : `scripts/formal-system.sh` (`top_gap_prove`, `full_gap_prove`) ; `full_load_prove` et `full_load_mut` (`verif/formal/top.sby`) se lancent à la main. Les 4 255 cycles par caractère mesurés sont dans `t14-progres-pipeline.md`.

## 6. Rejeu de la fusion avec `main`

Le commit 8eb6264 (fusion de `main` 54426a0, contrat `UCon`) a été rejoué sur le second PC (`~/cc-mine`, base bedrock2 de `~/iso-clone-9f63f08`) : `make processor` sans erreur (tous les fichiers de comptage, `KamiHwLoaded` compris), puis `kernel-build.sh` complet sans erreur (`kernel-build rc=0`, 2026-11-14). Les `Print Assumptions` de ce rejeu (`~/cc-mine-kb.log`) ne sont pas relevés ici ; ils le sont par la vérification en clone neuf avant fusion dans `main`.
