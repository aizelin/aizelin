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
| T4 | Yosys, RTL → portes | ouvert, atténué | synthèse démontrée étape par étape, du circuit lu par Yosys à la netlist finale ; découpage du multiplieur compris ; lecture du Verilog du processeur recoupée par Icarus Verilog ; restent admis la lecture de `system.v` et `RegFile.v` et les modèles des blocs RAM et multiplieurs |
| T5 | nextpnr, flux binaire, FPGA | ouvert, point d'attention | netlist placée-routée équivalente à celle de Yosys (bascule par bascule, sous une sémantique des cellules écrite ici) et simulée sur 12 000 000 cycles, flux binaire relu et réencodé à l'identique ; aucun essai sur carte |
| T6 | Périphériques | ouvert, atténué | `system.v` vérifié par SymbiYosys et composé avec `mkTop.v` ; en Rocq, un modèle Kami du système mémoire (files de deux places, RAM, dix registres) raffine `iom ++ mm` et `hw_system_sys` transporte le théorème ; le lien avec `system.v` est prouvé à 256, 512 et 1 024 octets ; 32 Kio par argument d'uniformité non mécanisé ([t6-lien-systemv.md](t6-lien-systemv.md)) : le modèle, imprimé en Bluespec par Kami et compilé par `bsc`, est comparé cycle par cycle au `system.v` réel et aux `FIFO2` par un miter SymbiYosys (induction), sous des hypothèses sur le cœur prouvées du vrai `mkTop.v` à 32 Kio seulement (à ces petites tailles elles ne se prouvent pas : le chargement initial du cœur lit l'image en rafale au-delà de la fenêtre), si bien que les trois tailles contrôlent le lien mémoire d'un cœur idéalisé, non le système complet. Restent admis : l'étape de présentation `t6-bsv-glue.py` et la forme « décalage » du modèle (utilisée à toutes les tailles, comparée à la forme d'origine par ABC à 256 octets seulement) ; les données des réponses aux rangements, exclues du miter (que le cœur les ignore est contrôlé par `formal-ni.sh`, sauf que l'élément unique de `rss` soit la réponse du rangement attendu : non mécanisé) ; la correspondance entre l'image initiale de la RAM et `memInit` du théorème ; les valeurs des registres de périphériques ; la vivacité. Les dix-sept contre-épreuves et l'équivalence ABC ne portent que sur 256 octets (preuve et couverture : toutes les tailles) ; en clone neuf, rejeu à 256 et 512 octets ; la preuve à 1 Kio n'a pas été rejouée |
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
| `KHw.hw_system`, `KHwL.hw_system_abs`, `KHwIso.hw_system_iso`, `KHwNI.hw_system_ni`, `KHwOut.hw_output`, `KHwLive.hw_output_live`, `KHwProg.p4mm_output_progress`, `KHwProg.hw_output_progress` | `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq` |
| `KFinalC.system_from_reset_C` (partie logicielle, depuis l'état de reset), `KLive.system_output_live` | `propositional_extensionality`, `functional_extensionality_dep` (ils viennent du compilateur de bedrock2) |

Ce sont les trois axiomes standard de la logique classique et de l'extensionnalité, acceptés. `scripts/kernel-build.sh` imprime le `Print Assumptions` de chaque énoncé ; ils sont à relire à chaque changement de version de bedrock2, de Kami ou de Rocq. Relevés bruts : [tcb-journal.md](tcb-journal.md), `docs/axioms/`.

## Autres hypothèses, hors des écarts

- La mémoire initialisée avec l'image : `img_mem` est la transcription de `program0..3.hex` en Rocq par `scripts/hex-to-coq.py`, contrôlée (`--check`, rejoué par `scripts/demo.sh`), pas prouvée.
- Le fil de timer est un **oracle** : les théorèmes valent quoi que fasse le timer ; `mip.MTIP` se lit 0.
- Isolation entre processus : aucune exécution n'écrit dans la RAM de l'autre (`KHwIso.hw_system_iso`) et, dans chaque phase utilisateur de l'exécution, rien de ce que le processus lit ou exécute ne dépend de la mémoire hors de sa région (`KernelUserNI.user_phase_ni`, `KHwNI.hw_system_ni` : non-interférence ; preuve générique sur `run1` en mode U, valable pour tout code utilisateur que la PMP confine ; rejoué en arbre neuf le 2026-11-12). Restent hors énoncé : l'enchaînement de deux exécutions complètes du système qui ne diffèrent que par l'autre processus (c'est ce que demande `Related` dans `KIso.isolation_concrete`), et la non-interférence du cycle du noyau (il n'accède qu'à son empreinte `Fk`, sous `pr_lo`, par la règle du cadre de `compiler_correct_wp`, mais cela n'est pas écrit comme une non-interférence).
- Le consommateur peut écrire toute la plage `[0x6000, 0x10013000)` (268 488 704 octets) ; seuls 8 204 y sont câblés : sa pile (8 192) et trois registres GPIO (12), dont le port `0x1001200c` seul est écrit par les binaires. La resserrer demande un matériel à six entrées TOR ou à NA4/NAPOT ([c4-isolation-memoire.md](c4-isolation-memoire.md) §15) ; rien n'est changé.
- `CUser`, dans `KIso`, n'est plus une hypothèse : chaque phase de l'exécution construit le pas `CUser` avec ses prémisses démontrées (`KChain8`, `entry_outside`), de sorte que `KHwL.hw_system_abs` et `KHwNI.hw_system_ni` ne la supposent pas. Ce qui reste de modèle : l'action abstraite d'une phase est `Compute` (état local = mot a1 sauvegardé) ; `user_phase_obs_ni` établit que les registres, le pc et le journal à la trap ne dépendent que de la région du processus, mais le report à l'égalité des actions `Related` de deux exécutions complètes n'est pas écrit. Pour les deux binaires du dépôt, `KTwoRun.phase_acts_canon` et `good2_stepC` (2026-11-13) montrent que les actions abstraites d'une phase sont fixées par le point de reprise, s0 et a1 au départ (a1 aux `ecall` de `yield` : `ValsAt`) ; `KSafeGWA`, `Good2` et `good2_stepW` sont écrits pour tout programme qui fournit le contrat `UCon` (`KUCon` : invariant de reprise, sites d'arrêt, théorème `user_ut` de phase ; `KUConImg.UC_img` le démontre pour les deux binaires) ; la preuve de `user_ut` d'un autre programme, `KOut` et `KTwoRun` restent à écrire pour lui. Détail : [c4-isolation-memoire.md](c4-isolation-memoire.md) §16.
- Écarts volontaires à l'ISA : `wfi` est un nop (illégale seulement en mode S avec TW = 1, mode que le cœur n'a pas), `mtvec` direct seulement, pas de mode S, pas de modes PMP NA4/NAPOT ni de bit de verrou, `mcycle`/`minstret` lus 0 ; `sfence.vma` est illégale.
