# Base de confiance (TCB) et écarts connus

**Français** · [English](tcb.en.md)

Ce document liste tout ce que le théorème final **suppose sans le démontrer**. Un écart y figure tant qu'il n'est pas fermé par une preuve ou une vérification indépendante ; un commit qui ouvre ou ferme un écart modifie ce fichier et [tcb-journal.md](tcb-journal.md) dans la même révision. On n'écrit jamais « vérifié de bout en bout » sans citer la liste d'axiomes ci-dessous.

## En bref

État au 2026-11-10. Une ligne par écart ; le détail daté, avec commandes et mesures, est dans [tcb-journal.md](tcb-journal.md).

| # | Écart | État | En une phrase |
|---|---|---|---|
| T1 | Noyau de Rocq, extraction | admis | `rocqchk` accepte tout le contexte du théorème ; pas de second noyau indépendant |
| T2 | La spécification de l'ISA est-elle l'ISA officielle ? | ouvert, atténué | recoupée avec QEMU et Sail (55 tests, 1 000 programmes) ; équivalence démontrée avec le modèle Sail en Rocq, décodage compris, pour 37 instructions RV32IM sur 57 (29 de calcul, les six branchements conditionnels, JAL et JALR, ces huit dernières avec une cible alignée), plus 8 accès mémoire (`LW`, `LB`, `LBU`, `LH`, `LHU`, `SW`, `SB`, `SH`) avec le décodage chaîné (`full_*`), mode M sans PMP (`rel` ne relie pas les CSR : [cadrage](spec-sail-preuve-cadrage.md)) : 45 sur 57, 12 restantes (6 privilégiées, 6 Zicsr) ; `mcycle`/`minstret` lus 0 |
| T3 | Kami → Bluespec → `bsc` → Verilog | ouvert, atténué | 24 règles sur 24 égales à celles de Kami, texte relu par une sémantique SystemVerilog en Rocq ; restent cette sémantique, le branchement des comparaisons, `bsc`, Yosys, le code OCaml extrait |
| T4 | Yosys, RTL → portes | ouvert, atténué | synthèse démontrée étape par étape, du circuit lu par Yosys à la netlist finale ; découpage du multiplieur compris ; lecture du Verilog du processeur recoupée par Icarus Verilog ; restent admis la lecture de `system.v` et `RegFile.v` et les modèles des blocs RAM et multiplieurs |
| T5 | nextpnr, flux binaire, FPGA | ouvert, point d'attention | netlist placée-routée équivalente à celle de Yosys (bascule par bascule, sous une sémantique des cellules écrite ici) et simulée sur 12 000 000 cycles, flux binaire relu et réencodé à l'identique ; aucun essai sur carte |
| T6 | Périphériques | ouvert, atténué | `system.v` vérifié par SymbiYosys et composé avec `mkTop.v` ; les modules `iom`/`mm` du théorème ne sont pas extraits |
| T7 | CompCert hors de sa preuve, assembleur, éditeur de liens | partiel | validateur sur les deux binaires |
| T8 | Sémantique `Asm` de CompCert non reliée à riscv-coq | ouvert | contourné : la preuve porte sur le code machine |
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
| `SailEquivJump.equiv_BTYPE`, `SailEquivJump2.equiv_JAL`, `equiv_JALR` (T2 : branchements et sauts, cible alignée, [cadrage](spec-sail-preuve-cadrage.md)) | `functional_extensionality_dep` seul |
| `SailEquiv.equiv_RTYPE`, `equiv_ITYPE`, `equiv_SHIFTIOP`, `equiv_UTYPE`, `equiv_MUL`, `equiv_DIV`, `equiv_REM` (T2 : modèle Sail en Rocq = `exec_free`, [cadrage](spec-sail-preuve-cadrage.md)) | `functional_extensionality_dep` ; aucun axiome du modèle Sail (les `full_*` du décodage mentionnent en plus les 68 fonctions non interprétées de `rv32d`, sans s’en servir) |
| `KFinalC.system_from_reset_C` (partie logicielle, depuis l'état de reset), `KLive.system_output_live` | `propositional_extensionality`, `functional_extensionality_dep` (ils viennent du compilateur de bedrock2) |

Ce sont les trois axiomes standard de la logique classique et de l'extensionnalité, acceptés. `scripts/kernel-build.sh` imprime le `Print Assumptions` de chaque énoncé ; ils sont à relire à chaque changement de version de bedrock2, de Kami ou de Rocq. Relevés bruts : [tcb-journal.md](tcb-journal.md), `docs/axioms/`.

## Autres hypothèses, hors des écarts

- La mémoire initialisée avec l'image : `img_mem` est la transcription de `program0..3.hex` en Rocq par `scripts/hex-to-coq.py`, contrôlée (`--check`, rejoué par `scripts/demo.sh`), pas prouvée.
- Le fil de timer est un **oracle** : les théorèmes valent quoi que fasse le timer ; `mip.MTIP` se lit 0.
- Isolation entre processus : aucune exécution n'écrit dans la RAM de l'autre (`KHwIso.hw_system_iso`) ; le confinement des lectures et du fetch est un lemme local sur la PMP (`user_load_confined`, `user_fetch_confined`), pas un énoncé sur l'exécution ; le consommateur peut écrire toute la plage `[0x6000, 0x10013000)` (sa pile et le port, rien d'autre n'y est câblé).
- Le modèle abstrait `KIso` suppose qu'un pas utilisateur abstrait ne change que le contexte du processus courant (`CUser`).
- Équivalence avec le modèle Sail (T2, [cadrage](spec-sail-preuve-cadrage.md)) : elle suppose le compilateur Sail 0.20.3 (sortie Rocq), les fonctions écrites à la main `riscv_extras.v` (lues par la preuve), le patch `patches/sail-riscv/0001` (deux registres de comptabilité, `tdiv_int`/`tmod_int`) et la troncature de la sortie avant `run_hart_active` ; les théorèmes de sauts (`equiv_BTYPE`, `equiv_JAL`, `equiv_JALR`) portent sur les états où la cible d'un saut pris est alignée sur 4 octets (condition exacte de non-trap des deux côtés : trap d'adresse mal alignée non comparé) et, pour `JAL`/`JALR`, où le pc suivant vaut le pc plus 4 (invariant posé par le fetch, non démontré faute de pas complet) ; les CSR et le pas complet ne sont pas couverts. Chargements : seul LW est démontré dans l'interprète avec lectures `runm` (`SailMemAccess.runm_execute_LW`), **sous les restrictions exactes** : privilège courant Machine, `mstatus.MPRV` = 0, `satp` Bare, aucune PMP active (seize `pmpcfg` à A = OFF), région PMA lisible, adresse alignée sur 4 octets, `htif_tohost_base = None`, modèle sans CLINT ; ni mode U, ni PMP active, ni chargement mal aligné : ce n'est **pas** le cas réel du système. `runm` est un choix d'interprétation de l'effet `MemRead` (mémoire d'octets plate, little-endian, lecture toujours réussie), pas une propriété du modèle ; le lien avec la mémoire de la spécification n'est pas encore énoncé.
- Écarts volontaires à l'ISA : `wfi` est un nop (illégale seulement en mode S avec TW = 1, mode que le cœur n'a pas), `mtvec` direct seulement, pas de mode S, pas de modes PMP NA4/NAPOT ni de bit de verrou, `mcycle`/`minstret` lus 0 ; `sfence.vma` est illégale.
