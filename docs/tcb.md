# Base de confiance (TCB) et écarts connus

**Français** · [English](tcb.en.md)

Ce document liste tout ce que le théorème final **suppose sans le démontrer**. Un écart y figure tant qu'il n'est pas fermé par une preuve ou une vérification indépendante ; un commit qui ouvre ou ferme un écart modifie ce fichier et [tcb-journal.md](tcb-journal.md) dans la même révision. On n'écrit jamais « vérifié de bout en bout » sans citer la liste d'axiomes ci-dessous.

## En bref

État au 2026-11-10. Une ligne par écart ; le détail daté, avec commandes et mesures, est dans [tcb-journal.md](tcb-journal.md).

| # | Écart | État | En une phrase |
|---|---|---|---|
| T1 | Noyau de Rocq, extraction | admis | `rocqchk` accepte tout le contexte du théorème ; pas de second noyau indépendant |
| T2 | La spécification de l'ISA est-elle l'ISA officielle ? | ouvert, atténué | recoupée avec QEMU et Sail (55 tests, 1 000 programmes) ; `mcycle`/`minstret` lus 0 |
| T3 | Kami → Bluespec → `bsc` → Verilog | ouvert, atténué | 24 règles sur 24 égales à celles de Kami, texte relu par une sémantique SystemVerilog en Rocq ; restent cette sémantique, le branchement des comparaisons, `bsc`, Yosys, le code OCaml extrait |
| T4 | Yosys, RTL → portes | ouvert, atténué | synthèse démontrée étape par étape, du circuit lu par Yosys à la netlist finale ; découpage du multiplieur compris ; lecture du Verilog du processeur, de `system.v`, `ecp5_top.v` et des mémoires (`system.v`, `RegFile.v`) recoupée par Icarus Verilog, sens des opérateurs `* / %` recoupé par simulation ; modèles des blocs RAM et multiplieurs comparés, sur les modes de la netlist, à une référence écrite ici ; restent admis la documentation du fabricant dont ces modèles dérivent, les bouchons des corps de mémoire (recoupés par simulation seulement) et les passes `techmap`/`autoname` |
| T5 | nextpnr, flux binaire, FPGA | ouvert, point d'attention | netlist placée-routée équivalente à celle de Yosys (bascule par bascule, sous une sémantique des cellules écrite ici) et simulée sur 12 000 000 cycles, flux binaire relu et réencodé à l'identique ; aucun essai sur carte |
| T6 | Périphériques | ouvert, atténué | `system.v` vérifié par SymbiYosys et composé avec `mkTop.v` ; en Rocq, un modèle Kami du système mémoire (files de deux places, RAM, dix registres) raffine `iom ++ mm` et `hw_system_sys` transporte le théorème ; le lien entre ce modèle et `system.v` n'est pas mécanisé |
| T7 | CompCert hors de sa preuve, assembleur, éditeur de liens | partiel | validateur sur les deux binaires |
| T8 | Sémantique `Asm` de CompCert non reliée à riscv-coq | ouvert | contourné : la preuve porte sur le code machine ; l'Asm émis par CompCert pour `main` des deux programmes est contrôlé égal aux octets décodés par riscv-coq ([t8-compcert-riscv-coq-cadrage.md](t8-compcert-riscv-coq-cadrage.md)) ; la sémantique de l'Asm n'est toujours pas reliée |
| T9 | Convention d'appel CompCert ↔ noyau | partiel | empreinte en registres prouvée et comparée à CompCert ; le reste est T8 |
| T10 | Horloge, alimentation, aléas physiques | admis | hors modèle |
| T11 | Preuves du pipeline Kami désactivées en amont | fermé (2026-10-10) | réactivées et réparées |
| T12 | Quatre lemmes admis en amont | fermé (2026-10-10) | démontrés |
| T13 | RAM de `system.v` ≠ mémoire de Kami | fermé (2026-10-25) | corrigée à la source |
| T14 | Progression du processeur | fermé au niveau de Kami (2026-10-27) | prouvée en pas de Kami ; sur le Verilog engendré, un retrait au moins tous les 9 cycles (induction) ; aucune borne en cycles sur la sortie du système |

## Axiomes Rocq

| Théorème | Axiomes |
|---|---|
| `end2end_lightbulb` (démo ampoule de bedrock2, après T11 et T12) | `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq` ; aucun axiome non standard, aucun lemme admis (l'arbre publié avait `cheat` et 4 `Admitted`) |
| `KamiPrivEnd.p4mm_priv_sound`, `kamiStep_priv_sound` (T-priv : un pas du matériel est un pas de la spécification privilégiée) | `functional_extensionality_dep`, `eq_rect_eq` |
| `KHw.hw_system`, `KHwL.hw_system_abs`, `KHwIso.hw_system_iso`, `KHwOut.hw_output`, `KHwLive.hw_output_live`, `KHwProg.p4mm_output_progress`, `KHwProg.hw_output_progress` | `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq` |
| `KFinalC.system_from_reset_C` (partie logicielle, depuis l'état de reset), `KLive.system_output_live` | `propositional_extensionality`, `functional_extensionality_dep` (ils viennent du compilateur de bedrock2) |

Ce sont les trois axiomes standard de la logique classique et de l'extensionnalité, acceptés. `scripts/kernel-build.sh` imprime le `Print Assumptions` de chaque énoncé ; ils sont à relire à chaque changement de version de bedrock2, de Kami ou de Rocq. Relevés bruts : [tcb-journal.md](tcb-journal.md), `docs/axioms/`.

## Autres hypothèses, hors des écarts

- La mémoire initialisée avec l'image : `img_mem` est la transcription de `program0..3.hex` en Rocq par `scripts/hex-to-coq.py`, contrôlée (`--check`, rejoué par `scripts/demo.sh`), pas prouvée.
- Le fil de timer est un **oracle** : les théorèmes valent quoi que fasse le timer ; `mip.MTIP` se lit 0.
- Isolation entre processus : aucune exécution n'écrit dans la RAM de l'autre (`KHwIso.hw_system_iso`) ; le confinement des lectures et du fetch est un lemme local sur la PMP (`user_load_confined`, `user_fetch_confined`), pas un énoncé sur l'exécution ; le consommateur peut écrire toute la plage `[0x6000, 0x10013000)` (sa pile et le port, rien d'autre n'y est câblé).
- Le modèle abstrait `KIso` suppose qu'un pas utilisateur abstrait ne change que le contexte du processus courant (`CUser`).
- Ce que T4 admet encore (détail daté dans [tcb-journal.md](tcb-journal.md)) : (1) la documentation publique du fabricant dont dérivent les modèles de `DP16KD` et de `MULT18X18D` (organisation physique, ordre d'`INITVAL`, 9ᵉ bit, comportement d'écriture, produit signé), jamais confrontée au silicium ni à un modèle de Lattice : le modèle du dépôt et la référence écrite ici s'accordent sur les modes de la netlist (`scripts/t4-blocs.sh`) et, pour `MULT18X18D`, pour toutes les entrées (`scripts/t4-mul-preuve.sh`, Rocq ; la traduction des deux modules Verilog en équations entières est faite à la main), pas sur ce que fait la puce ; le modèle de `DP16KD` est de plus prouvé égal à la référence, pour toute suite d'entrées et tout contenu de départ, dans les deux modes de la netlist (A en largeur 2 ; largeurs 4/4 avec lecture avant écriture ; `scripts/t4-dp-formal.sh`, SymbiYosys, induction ; copies instrumentées des deux modèles recoupées aux originaux par simulation ; un tirage fixe d'`INITVAL`, collision de deux ports sur un même mot exclue, `RST` à 0 ; quatre fautes introduites dans le modèle, toutes réfutées) et `RegFile.v` est prouvé lire ce qu'il a écrit pour ses cinq ports (`scripts/t4-regfile-formal.sh`, z3) ; (2) les modèles des cellules `TRELLIS_*` et ceux de la netlist routée ([fpga-postpnr-sim.md](fpga-postpnr-sim.md)) ; (3) les corps de `ram` (`system.v`) et de `RegFile.v`, les valeurs initiales de registres et le sens des opérateurs `* / %`, recoupés par simulation aléatoire (`t4-lecteur-sim.sh`, `t4-ops.sh`) et non par équivalence formelle ; (4) les passes `techmap`/`simplemap`/`dffunmap`/`memory_collect`, `autoname`, le lemme de distributivité du découpage du multiplieur ; (5) Icarus Verilog, Verilator, ABC et Yosys eux-mêmes, outils non vérifiés ; (6) le cas du diviseur nul, non comparé ; (7) hors portée de T4 : `bsc` (T3), `nextpnr` et le flux binaire (T5).
- Écarts volontaires à l'ISA : `wfi` est un nop (illégale seulement en mode S avec TW = 1, mode que le cœur n'a pas), `mtvec` direct seulement, pas de mode S, pas de modes PMP NA4/NAPOT ni de bit de verrou, `mcycle`/`minstret` lus 0 ; `sfence.vma` est illégale.
