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
| T6 | Périphériques | ouvert, atténué | `system.v` vérifié par SymbiYosys et composé avec `mkTop.v` ; les modules `iom`/`mm` du théorème ne sont pas extraits |
| T7 | CompCert hors de sa preuve, assembleur, éditeur de liens | partiel | validateur sur les deux binaires |
| T8 | Sémantique `Asm` de CompCert non reliée à riscv-coq | ouvert, atténué | contourné : la preuve porte sur le code machine ; l'Asm interne de CompCert pour `main` des deux programmes (AST dumpé par `ccomp -sdump`, patch Aizelin ; le texte de l'imprimeur est recoupé : identique) est contrôlé égal aux octets décodés par riscv-coq ([t8-compcert-riscv-coq-cadrage.md](t8-compcert-riscv-coq-cadrage.md)) ; chaque forme d'instruction des deux programmes est simulée contre riscv-coq (registres, `pc`, mémoire, cadre de pile, appels externes relativement à un contrat confiné du noyau, démontré sous des hypothèses encore à relier aux binaires de CompCert : voir « Reste avant la relecture » de [t8-plan.md](t8-plan.md)) et les pas se composent ; exécutions concrètes de `main` simulées sur 12 pas (producteur), 11 pas (consommateur, chemin sans message) et, par récurrence, sur les tours de boucle du producteur et du consommateur (l'état d'arrivée `S'` des boucles est celui d'une exécution de CompCert, `runx_ok` figure dans la conclusion ; la boucle du consommateur suit le chemin « aucun message » : elle suppose une file vide à chaque réception, ce que la composition n'établit pas) ; formes entières RV32IM de l'expansion simulées sauf `mul*`/`div*`/`rem*`, `lb`/`lh`/`lhu`/`lw`, `sb`/`sh` et `Ploadsymbol_high` ; composition L1 ∘ L2 ∘ L3 non énoncée ; les théorèmes de L1 (`stepsE`, `sim_runx`, boucles) portent sur le contrat `ecall_contract`, que le noyau ne garantit pas pour une mémoire dont un bloc recouvre la mémoire du noyau : le contrat par mémoire déduit du contrat confiné du noyau (`ecall_contract_at`, `stepsEc`, `sim_runx_c` dans `T8ExtConf.v`) existe, et `Confined` est établi pour les mémoires de toute exécution qui vérifie `Vinv` (`confined_prod`, `confined_cons`) ; les boucles de L1 (`T8Prod`, `T8Cons`) ne sont pas encore reprouvées sur `sim_runx_c`, et la conservation de `Vinv` le long de `runx_ok` n'est pas établie ; l'écriture vers le port de sortie n'a pas de sens dans CompCert : elle est hors du périmètre de T8, décision du 2026-11-12 (option A ; analyse : [t8-l5-port-de-sortie.md](t8-l5-port-de-sortie.md)) |
| T9 | Convention d'appel CompCert ↔ noyau | partiel | empreinte en registres prouvée et comparée à CompCert ; conservation de `sp`, `ra`, `s0`–`s11` à travers un `ecall` complet démontrée (noyau, deux processus), relativement à l'instance de `external_functions_sem` (non fournie), à `Dyn`, `Hdiff` et `Rz` (les deux premières seulement au premier état utilisateur de l'image), `Hread` étant remplacée par le confinement des mémoires de CompCert (`ecall_contract_conf_img`, démontré pour le producteur et le consommateur) ; ABI générale et `Asmexpand` non couvertes ([t9-abi.md](t9-abi.md)) |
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
- Écarts volontaires à l'ISA : `wfi` est un nop (illégale seulement en mode S avec TW = 1, mode que le cœur n'a pas), `mtvec` direct seulement, pas de mode S, pas de modes PMP NA4/NAPOT ni de bit de verrou, `mcycle`/`minstret` lus 0 ; `sfence.vma` est illégale.
