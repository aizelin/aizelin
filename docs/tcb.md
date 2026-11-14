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
| T6 | Périphériques | ouvert, atténué | `system.v` vérifié par SymbiYosys et composé avec `mkTop.v` ; en Rocq, un modèle Kami du système mémoire (files de deux places, RAM, dix registres) raffine `iom ++ mm` et `hw_system_sys` transporte le théorème ; le lien entre ce modèle et `system.v` n'est pas mécanisé |
| T7 | CompCert hors de sa preuve, assembleur, éditeur de liens | partiel | validateur sur les deux binaires |
| T8 | Sémantique `Asm` de CompCert non reliée à riscv-coq | ouvert | contourné : la preuve porte sur le code machine ; l'Asm émis par CompCert pour `main` des deux programmes est contrôlé égal aux octets décodés par riscv-coq ([t8-compcert-riscv-coq-cadrage.md](t8-compcert-riscv-coq-cadrage.md)) ; la sémantique de l'Asm n'est toujours pas reliée |
| T9 | Convention d'appel CompCert ↔ noyau | partiel | empreinte en registres prouvée et comparée à CompCert ; le reste est T8 |
| T10 | Horloge, alimentation, aléas physiques | admis | hors modèle |
| T11 | Preuves du pipeline Kami désactivées en amont | fermé (2026-10-10) | réactivées et réparées |
| T12 | Quatre lemmes admis en amont | fermé (2026-10-10) | démontrés |
| T13 | RAM de `system.v` ≠ mémoire de Kami | fermé (2026-10-25) | corrigée à la source |
| T14 | Progression du processeur | fermé au niveau de Kami (2026-10-27) ; borne en cycles : conditionnelle (2026-11-13) | prouvée en pas de Kami ; sur le Verilog engendré, un retrait au moins tous les 9 cycles (induction SymbiYosys, **pas un théorème Rocq**). **Borne obtenue** : `KSafeN.output_char_steps_img` (théorème sur la spécification, sans hypothèse matérielle : un caractère de plus en au plus 12 480 pas) et `KHwCycles.hw_char_cycles` : pour une exécution du processeur `p4mm` (`cyc` : une affectation monotone quelconque d'un cycle d'horloge à chaque pas de Kami, plusieurs pas pouvant partager un cycle ; le théorème vaut pour toute affectation qui satisfait `Hgap_K`), depuis un état relié à une machine au-dessus d'une ombre `GoodO k`, un caractère de plus est écrit (au sens : machine ombre `GoodO (k + 1)` reliée par `RR` ; le lien avec l'écriture sur le port passe par `traces_related` et le journal, `KHwOut`) au plus `9 · 12 480 = 112 320` cycles plus tard (mesure : 4 255 cycles par caractère). **Hypothèses restantes, nommées** : `LoadedStable` : démontrée (`KamiHwLoaded.loaded_stable`, 2026-11-14, deux axiomes standard) ; `Hgap_K` (une règle retirante tire dans toute fenêtre de 9 cycles : la propriété SymbiYosys, dont l'alignement `f_retire`/`processLd` reste à écrire, valable tant qu'aucune requête ne vise une adresse non servie par `system.v`, lot 5.4) ; la trace est une exécution de `p4mm` avec ses cycles (T3, T6, hors Rocq) ; départ d'un bon état : `boot.s` est compté en pas (23, lot 5.5 a) ; le chargement (≈ 4 105 cycles) est borné par une propriété SymbiYosys sur le Verilog (au plus 4 · (2 · 4096 + 2) cycles, `full_load_prove`, lot 5.5 b), non reliée en Rocq ; le timer est un oracle (borne valable pour toute valeur, interruptions désactivées dans la machine ombre). Pour décharger chaque hypothèse (table avec estimations) et plan des lots (6 à 10 semaines au total, 5.1 à 5.5 faits ; `Hgap_K` réduite à un énoncé unique `HgapHw` (propriété SymbiYosys sur l’ensemble de règles de Kami + lien T3/T6), 3 à 5 semaines, non lancée) : [t14-borne-cycles.md](t14-borne-cycles.md) |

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
- Écarts volontaires à l'ISA : `wfi` est un nop (illégale seulement en mode S avec TW = 1, mode que le cœur n'a pas), `mtvec` direct seulement, pas de mode S, pas de modes PMP NA4/NAPOT ni de bit de verrou, `mcycle`/`minstret` lus 0 ; `sfence.vma` est illégale.
