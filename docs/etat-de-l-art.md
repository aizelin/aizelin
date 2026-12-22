# État de l'art : où se situe Aizelin (recherche du 2026-10-25, état au 2026-11-10)

**Français** · [English](etat-de-l-art.en.md)

Recherche bibliographique faite le 2026-10-25 par recherche web, à partir des pages de projet, des résumés et de quelques textes complets. **Plusieurs articles n'ont pas pu être lus en entier** (PDF illisibles par l'outil) : ce qui est dit de leur contenu au-delà du résumé est signalé comme à confirmer. Ce document situe Aizelin ; il ne remplace pas une lecture attentive des articles avant toute publication.

## En une phrase

Aizelin n'est pas la première pile vérifiée « du processeur au logiciel » ; Verisoft l'a fait il y a vingt ans, plus complètement vers le bas. Mais aucun travail trouvé ne réunit, sur la pile ouverte Kami / bedrock2 / riscv-coq, un processeur pipeliné prouvé **avec** traps, interruptions et PMP, un micronoyau à plusieurs processus avec isolation, des programmes CompCert prouvés sur leur binaire, et des théorèmes sur la sortie du système (sûreté, et vivacité sur la spécification), composés depuis la mise sous tension.

## Les travaux les plus proches

| Travail | Ce qu'il fait | Ce qu'il ne fait pas, par rapport à Aizelin |
|---|---|---|
| **Verisoft** (Allemagne, années 2000 ; Sarrebruck et partenaires) | Pile complète : processeur VAMP (variante DLX, pipeline, interruptions précises et imbriquées) vérifié au niveau des portes en PVS puis Isabelle/HOL, compilateur C0, micronoyau VAMOS avec processus utilisateur, application de messagerie. Méthode par couches : propriétés prouvées au niveau C0 et transportées jusqu'au matériel. | Plus ancien, processeur DLX et non RISC-V, consortium de dizaines de personnes. **Plus complet qu'Aizelin vers le bas** (portes logiques) ; c'est le précédent le plus proche de « du silicium au logiciel ». |
| **Lightbulb du MIT** (Erbsen, Gruetter, Choi, Wood, Chlipala, PLDI 2021) | Le socle d'Aizelin : processeur Kami pipeliné à 4 étages relié à riscv-coq, compilateur bedrock2 vérifié, théorème de bout en bout sur l'ampoule connectée, Kami extrait en Bluespec puis Verilog sur FPGA. | Un seul programme, pas de mode privilégié (ni trap, ni interruption, ni PMP), pas de noyau. |
| **Suites du MIT sur la même pile** : serveur cryptographique (Erbsen et coll., PLDI 2024), émulation d'une instruction par un gestionnaire de trap (Gruetter, Bourgeat, Chlipala, ITP 2024), thèse de Gruetter (*Techniques for Foundational End-to-End Verification of Systems Stacks*, MIT, 2024), bornes de temps d'exécution (CPP 2026) | Serveur réseau dont la preuve ne dépend que de la sémantique du langage machine ; premier gestionnaire de trap prouvé (C et assembleur, `mepc`). | D'après les résumés : pas de micronoyau multiprocessus, pas de PMP, pas d'interruptions asynchrones ; le lien du gestionnaire de trap avec le pipeline Kami n'est pas confirmé (texte non lu en entier). |
| **CakeML sur Silver** (Lööw et coll., PLDI 2019) | Compilateur ML vérifié qui tourne sur un processeur vérifié (Silver), synthétisé sur FPGA, en HOL4 ; le résumé note que les efforts de vérification existants ne se composaient pas en un seul théorème de bout en bout. | Processeur simple, sans mode privilégié ni noyau. |
| **xv6 vérifié avec des agents IA** (Kaashoek, Zeldovich et coll., MIT, arXiv 2609.04043, 2026) | Le noyau xv6 pour RISC-V (6 657 lignes de C et d'assembleur), prouvé sur le binaire produit par `make`, en Rocq avec une logique de séparation concurrente (Iris) ; théorème sur la console (`echo hello world` ne peut afficher que `hello world`) ; preuves écrites par Claude Code en 102 jours, ≈ 1,6 million de lignes ; 11 bogues trouvés dans xv6. | Vérifié contre le modèle ISA officiel (Sail) et un modèle maison des périphériques, **pas contre un processeur prouvé** ; sûreté seulement (les auteurs écrivent que la vivacité n'est pas couverte). Logiciel bien plus gros qu'Aizelin. |
| **seL4** (Trustworthy Systems ; RISC-V au binaire en 2021) | Le micronoyau de référence : correction fonctionnelle, isolation, prouvé jusqu'au binaire RISC-V (compilateur non fiable). | Suppose le matériel correct. |
| **CHERIoT-Ibex** (Ploix et coll., arXiv 2502.04738, 2025) | Processeur réel (Ibex étendu par CHERI) prouvé observationnellement correct contre une variante du modèle Sail, vivacité comprise. | Processeur seul, pas de pile logicielle. |
| **Parfait** (Athalye et coll., SOSP 2024) et **Knox** | Modules de sécurité matériels vérifiés du Verilog (Ibex, PicoRV32) à l'application, y compris la non-fuite. | Systèmes à un seul usage, pas de noyau multiprocessus. |
| **TickTock** (SOSP 2025) | Isolation des processus vérifiée dans Tock (OS embarqué en Rust), dont trois plateformes RISC-V 32 bits. | Pas de matériel vérifié. |
| **Serval** (SOSP 2019), CertiKOS, Komodo | Noyaux vérifiés, portés sur une plateforme RISC-V commune. | Pas de matériel vérifié. |
| Sémantique RISC-V en *interaction trees* (Kan, Ertel, arXiv 2605.04933, 2026) | Pont entre vérification de compilateur et de matériel en Rocq. | Texte non lu en entier : contenu à confirmer. |

## Comparaison par axe

| Axe | Qui le fait | Aizelin |
|---|---|---|
| Processeur pipeliné prouvé contre l'ISA | Verisoft (portes), lightbulb (Kami), Silver, CHERIoT-Ibex | Oui, pipeline Kami (`p4mm`) |
| Mode privilégié dans ce processeur (traps, interruptions, protection mémoire) | Verisoft (interruptions) ; CHERIoT (capacités) | Oui : traps précis, interruption du timer (MTIP ; MSIP en lecture seule depuis le 2026-10-29), PMP sur données et fetch, prouvés sur le pipeline (`kamiStep_priv_sound`) |
| Noyau à plusieurs processus | Verisoft, seL4, CertiKOS, xv6 (IA) | Oui, micronoyau bedrock2 (messages, tourniquet) |
| Isolation entre processus | seL4, TickTock, Verisoft | Sur la machine de spécification, pas sur le processeur (`hw_system_iso`) |
| Programmes compilés prouvés au binaire | seL4 (binaire), xv6 (binaire) | Oui, deux binaires CompCert (`UT` sur le code machine) |
| Théorème sur la sortie | lightbulb (E/S), serveur crypto (réseau), xv6 (console) | Oui : préfixe du message (`hw_output`) |
| Vivacité de la sortie | — (xv6 : non couverte) | Oui sur la spécification (`system_output_live`) ; depuis tout point d'une trace du processeur, la suite de la sortie est inévitable au niveau de la spécification (`hw_output_live`) ; et le processeur pipeliné la produit : toute trace se prolonge en une trace qui écrit au moins `n` caractères (`p4mm_output_progress`, T14, en pas de Kami, sans borne de temps) |
| Tout composé en un théorème depuis la mise sous tension | Verisoft, lightbulb | Oui (`hw_system`, `hw_output`) |
| Spécification confrontée au matériel réel et à un modèle indépendant | xv6 et CHERIoT-Ibex (modèle Sail officiel) | En partie : la spécification privilégiée, extraite de Coq en programme, rejoue les exécutions du Verilog simulé (1 100 programmes aléatoires et deux traces du système, aucun écart) et produit les mêmes signatures que QEMU sur 54 des 55 tests riscv-arch-test exécutés, le dernier ne différant que par une adresse absolue (`docs/spec-executable.md`) ; **confrontée à Sail le 2026-10-28** (sail-riscv 0.16 configuré comme le cœur) : mêmes signatures sur les 55 tests (Sail = matériel = spécification), même mémoire finale sur 1 000 programmes aléatoires du domaine commun, et les écarts de la spécification à l'ISA en dehors de ce domaine listés (`docs/spec-sail.md`), puis corrigés le 2026-10-29 dans le matériel et la spécification, preuves reprises (`isa-conf`) ; confrontée, pas rattachée par une preuve |
| Preuves écrites avec un assistant IA | xv6 (Claude Code), outils AutoRocq, Leanstral | Oui |

## Ce qui semble propre à Aizelin

1. Le mode privilégié (traps, interruptions du timer, PMP sur données et fetch) ajouté au processeur pipeliné Kami et prouvé contre une spécification privilégiée.
2. Sur cette base : un micronoyau à plusieurs processus avec isolation mémoire, des programmes CompCert prouvés sur leur binaire, et la composition de l'ensemble avec le processeur depuis la mise sous tension.
3. Des théorèmes sur ce que le système écrit : la sortie est un préfixe du message répété (sûreté, sur toute trace du processeur) et elle avance (vivacité, sur la spécification ; depuis tout point d'une trace du processeur, sa suite est inévitable au niveau de la spécification ; et le processeur pipeliné la produit, en pas de Kami).

Ces points sont nouveaux **à notre connaissance** : la recherche est limitée aux sources trouvées le 2026-10-25.

## Points faibles face à ces travaux

- **Logiciel minuscule** : deux programmes et un message de 20 caractères, face à xv6 ou seL4.
- **Spécification privilégiée écrite ici** ([tcb.md](tcb.md), T2) : xv6 et CHERIoT-Ibex s'appuient sur le modèle Sail officiel. C'est le premier point qu'un relecteur attaquerait. Atténué le 2026-10-28 : exécutée, elle concorde avec QEMU sur 54 tests d'architecture sur 55 (le dernier ne diffère que par une adresse absolue) et avec le matériel sur 1 100 programmes aléatoires ; `fence` et la lecture de `misa`, d'abord hors de son domaine, y sont entrés le même jour ([misa-fence-cadrage.md](misa-fence-cadrage.md) §5). Confrontée à Sail le même jour ([spec-sail.md](spec-sail.md)) : concordance sur les 55 tests d'architecture et sur 1 000 programmes aléatoires du domaine commun ; hors de ce domaine, sept écarts à l'ISA jusque-là non listés, dans la spécification et donc dans le matériel, le sont désormais (CSR inexistantes sans trap, `mip.MSIP` écrivable, `fence` à champs réservés refusé par le décodeur de riscv-coq…), aucun n'étant exercé par le système. Ils sont corrigés le 2026-10-29 dans le matériel et la spécification, preuves reprises (`isa-conf`), sauf `mcycle`/`minstret`, lus 0 (pas de compteurs). La confrontation reste un test : rien ne relie la spécification à Sail par une preuve.
- **Le bas de la pile n'est pas prouvé** : Verisoft descendait aux portes ; Aizelin s'arrête au modèle Kami (extraction, synthèse, FPGA : T3, T4, T5, détail dans [tcb.md](tcb.md) ; T3 atténué : les 24 règles du Verilog engendré sont démontrées égales à celles de Kami, `bsc` et Yosys restant hors preuve ; T4 : pas d'équivalence non bornée, huit programmes nus et 180 programmes aléatoires identiques aux portes ; T5 : aucun essai sur carte). La progression du pipeline est démontrée en pas de Kami (T14), sans borne de temps réel.
- **Ni relu par des pairs, ni public.**

## Ce qui renforcerait le plus sa valeur

1. Rattacher la spécification privilégiée au modèle Sail officiel par une preuve (réduirait T2). La confrontation systématique est faite depuis le 2026-10-28 (`docs/spec-sail.md`, `scripts/arch-test.sh` avec `SAIL`, `scripts/sail-random.sh`), et les écarts à l'ISA qu'elle a trouvés sont corrigés depuis le 2026-10-29 (`isa-conf`), sauf les compteurs `mcycle`/`minstret`.
2. Écrire un article court (CPP, ITP, CoqPL), en séparant clairement ce qui vient du MIT de ce qui est ajouté ; le rapport technique existe ([rapport-aizelin.md](rapport-aizelin.md)).
3. Présenter le travail à l'équipe MIT PLV (Adam Chlipala), puisqu'il est construit sur sa pile.

## Sources

- Lightbulb, PLDI 2021 : [programme PLDI 2021](https://pldi21.sigplan.org/track/pldi-2021-papers), [page du projet](https://adam.chlipala.net/papers/LightbulbPLDI21/), [dépôt bedrock2](https://github.com/mit-plv/bedrock2), [cours de S. Gruetter (Harvard CS152, 2022)](https://groups.seas.harvard.edu/courses/cs152/2022sp/lectures/sld25-verified-stacks.pdf)
- Suites du MIT : [page de Samuel Gruetter](https://samuelgruetter.net/), [gestionnaire de trap, ITP 2024](https://samuelgruetter.net/assets/softmul-camera-ready-june-2024.pdf), [serveur cryptographique, PLDI 2024](https://adam.chlipala.net/papers/GarageDoorPLDI24/), [DSpace MIT](https://dspace.mit.edu/handle/1721.1/155516)
- Kami : [ICFP 2017](https://adam.chlipala.net/papers/KamiICFP17/)
- Verisoft : [thèse de S. Bogan (Sarrebruck)](https://scidok.sulb.uni-saarland.de/handle/20.500.11880/25983?locale=en), [projets de l'institut d'architecture](https://www-wjp.cs.uni-saarland.de/forschung/abgeschlossen.php?lang=en)
- CakeML / Silver : [PLDI 2019](https://trustworthy.systems/publications/abstracts/Loow_KTMNAF_19.abstract)
- xv6 avec agents IA : [arXiv 2609.04043](https://arxiv.org/html/2609.04043v3)
- Sémantique RISC-V en interaction trees : [arXiv 2605.04933](https://arxiv.org/pdf/2605.04933)
- seL4 : [RISC-V vérifié au binaire](https://microkerneldude.org/2021/05/05/sel4-on-risc-v-verified-to-binary-code/)
- CHERIoT-Ibex : [arXiv 2502.04738](https://arxiv.org/abs/2502.04738)
- Parfait : [SOSP 2024](https://people.csail.mit.edu/henrycg/pubs/sosp24parfait)
- TickTock : [SOSP 2025](https://dl.acm.org/doi/10.1145/3731569.3764856)
- Serval, CertiKOS, Komodo : [SOSP 2019](https://www.cs.columbia.edu/~rgu/publications/sosp19-nelson.pdf)
- Vérification agentique : [Agentic Verification of Software Systems (FSE 2026)](https://alphaxiv.org/abs/2511.17330)
