# Aizelin : une pile RISC-V vérifiée, du processeur au programme — rapport technique

**Français** · [English](rapport-aizelin.en.md)

Rapport de synthèse destiné à un lecteur extérieur au projet. État au 2026-11-10. Ce document ne démontre rien : il résume, avec renvois, ce que les documents du dépôt établissent. En cas de divergence, les documents sources font référence ([tcb.md](tcb.md), [j8-theoreme-final.md](j8-theoreme-final.md), [j9-asic.md](j9-asic.md)) ; aucun chiffre ci-dessous n'est mesuré à nouveau pour ce rapport. À cette date l'image comptait deux processus ; elle en compte trois aujourd'hui (producteur, consommateur, relais : [architecture.md](architecture.md)).

> **Avertissement sur les mots.** « Vérifié » désigne ici des théorèmes de Rocq dont la liste d'axiomes est donnée au § 4.1 (`propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq` selon l'énoncé), et seulement eux. Plusieurs maillons de la chaîne ne sont pas prouvés (§ 5). Le projet n'est pas relu par des pairs ([etat-de-l-art.md](etat-de-l-art.md)).

## Table des matières

1. [Problème et objectif](#1-problème-et-objectif)
2. [Architecture de la pile](#2-architecture-de-la-pile)
3. [Aizelin Lab : voir le système travailler](#3-aizelin-lab--voir-le-système-travailler)
4. [Ce qui est prouvé](#4-ce-qui-est-prouvé)
5. [Ce qui ne l'est pas](#5-ce-qui-ne-lest-pas)
6. [Vérifications formelles et croisées complémentaires](#6-vérifications-formelles-et-croisées-complémentaires)
7. [Étude ASIC (J9)](#7-étude-asic-j9)
8. [Limites et menaces à la validité](#8-limites-et-menaces-à-la-validité)
9. [Travaux voisins et part d'originalité](#9-travaux-voisins-et-part-doriginalité)
10. [Reproduction](#10-reproduction)

## 1. Problème et objectif

Un logiciel prouvé correct l'est presque toujours *par rapport à un modèle* du matériel et du compilateur. Si le modèle du processeur est faux, ou si le compilateur ne préserve pas la propriété prouvée, la garantie ne dit rien du système réel. Les piles « vérifiées de bout en bout » cherchent à fermer ces écarts en prouvant dans un même assistant de preuve le logiciel, le compilateur et le processeur.

Aizelin prolonge une telle pile existante, celle du MIT autour de Kami, bedrock2 et riscv-coq (démonstration dite « de l'ampoule », dont le théorème `end2end_lightbulb` ne couvre qu'un programme, sans mode privilégié ni noyau). L'objectif d'Aizelin est de l'étendre jusqu'à un système qui ressemble à un petit système d'exploitation :

- un processeur RISC-V pipeliné avec extension M, traps précis, interruption du timer et protection mémoire PMP ;
- un micronoyau à plusieurs processus, avec isolation ;
- des programmes utilisateur compilés par CompCert, prouvés sur leur code machine ;
- un théorème unique qui part de la mise sous tension du processeur et dit ce que le système peut écrire sur sa sortie.

Une partie des preuves est écrite avec un assistant d'IA ([etat-de-l-art.md](etat-de-l-art.md)) ; c'est un travail de recherche, sans visée commerciale.

## 2. Architecture de la pile

Vue d'ensemble : [architecture.md](architecture.md) ; description complète des couches du côté logiciel : [j8-theoreme-final.md](j8-theoreme-final.md) § 2.

| Couche | Réalisation | Statut |
|---|---|---|
| Programmes utilisateur (C) | deux programmes compilés par CompCert (un producteur et un consommateur ; message « Hello from CompCert ») | `UT` prouvé sur le **code machine** des deux binaires ; la sémantique `Asm` de CompCert n'est reliée à riscv-coq qu'en partie (T8) |
| Micronoyau | bedrock2 (envois et réceptions entre deux processus, tourniquet) et stubs d'assembleur `trap_entry` / `trap_exit` / tremplin / `boot.s` | prouvé contre une spécification abstraite `AbsKernel.step` ; compilé avec `compiler_correct_wp` ; stubs prouvés au niveau ISA |
| Spécification privilégiée | `proofs/priv/` : traps, CSR, PMP, écrite dans ce projet | **écrite à la main** (T2), recoupée par tests (§ 6) |
| Processeur | Kami `p4mm` (pipeline à 4 étages), avec M, Zicsr, traps, interruption MTIP, PMP à quatre entrées TOR sur les données et le fetch | raffinement prouvé : pipeline `p4mm` vers `proc` (`p4mm_behavior_rel`), puis `proc` vers la spécification privilégiée (`kamiStep_priv_sound`) |
| RTL | extraction Kami → Bluespec → Verilog `mkTop.v` (par `bsc`), `system.v` (RAM, CLINT, UART, décodage) | **vérifié formellement** règle par règle, pas prouvé de bout en bout (T3, T6) |
| Portes, FPGA, ASIC | Yosys, nextpnr (ECP5), LibreLane (sky130) | **non prouvé** (T4, T5) |

Choix de conception ([architecture.md](architecture.md)) : noyau non préemptible (les interruptions sont désactivées pendant le noyau, donc une entrée dans le noyau est atomique du point de vue d'un processus utilisateur), noyau statique à deux processus, partitions mémoire fixes par PMP, ordonnanceur en tourniquet, stubs de trap en assembleur prouvés sur riscv-coq. Kami n'est utilisé que via la copie vendorée de bedrock2, au commit que bedrock2 épingle ; le socle a demandé des correctifs (`patches/`), dont la réparation de preuves désactivées ou admises dans l'arbre publié (T11, T12, § 5).

Chiffres de la réalisation matérielle sur FPGA : environ 50 000 LUT4 et 5,8 MHz après placement-routage sur ECP5 ([tcb.md](tcb.md), [j2-synthese-ecp5.md](j2-synthese-ecp5.md)). La fréquence est limitée par la division combinatoire en un cycle.

## 3. Aizelin Lab : voir le système travailler

`lab/` est une page web qui rejoue une trace de simulation Verilator du processeur synthétisable (traces produites par `scripts/lab-trace.sh`, contrôlées par `scripts/lab-trace.py`). Elle montre pipeline, registres, mémoire, noyau et sortie, avec une vue 3D, une visite guidée, des programmes nus de `verif/lab/prog/`, un mode anglais, et la possibilité d'écrire un programme dans la page, simulé par un service local (`scripts/lab-serve.py`). Chaque passage dans le noyau y est confronté à la spécification (`Kernel.kernel_trap_ok` / `AbsKernel.step`, `lab/lab.js`). Le Lab sert aussi de banc : ses traces alimentent la co-simulation contre la spécification exécutable (§ 6). Ce n'est pas une preuve ; c'est un outil d'inspection et de test. Détails : [lab/README.fr.md](../lab/README.fr.md).

## 4. Ce qui est prouvé

### 4.1 Le théorème matériel et ses compléments

Énoncé central (`proofs/kernel/KOutQD12.v`, `hw_system_Q_out_D`) :

```
forall (t : list LabelT) (mFinal : KamiImplMachine),
  Behavior (p4mm 14 16 _ _ img_vec) mFinal t ->
  exists t' s j, KamiLabelSeqR t t' /\ HInvQOD s /\ traces_related t' (getLog s) /\ getLog s = outlog j
```

Lecture : pour toute exécution finie du processeur pipeliné `p4mm` (2^14 mots d'instructions, 2^16 octets de RAM, image du système) depuis la mise sous tension, ses accès d'entrées-sorties sont les `j` premiers caractères de « Hello from CompCert » répété, écrits en 0x1001200c, et rien d'autre, quoi que fasse le minuteur. C'est une sûreté seule : un processeur muet satisfait l'énoncé. La machine `s` et son invariant ne disent rien de l'état du processeur.

Compléments (le processeur n'y intervient que par son journal d'entrées-sorties) :

| Énoncé | Ce qu'il ajoute |
|---|---|
| `KHwLQ.hw_system_abs_Q` | le journal du processeur est celui d'une machine de spécification vérifiant l'invariant abstrait ; l'invariant ne contraint pas le journal : rien n'en découle sur l'état du processeur |
| `KIsoMem.good2L_iso_step` | **sur la machine de spécification**, sans interruption : une phase ne modifie, au-dessus de 0x4000, que la pile du processus courant et la RAM haute [0x8000, 0x10000) |
| `KOutQD12.hw_system_Q_out_D` (C6) | **sûreté de la sortie**, sur le processeur : l'énoncé central ci-dessus |

La vivacité (`KHwLive`, `KHwProg`, `KLive`) n'est pas portée sur l'image à interruptions : ces modules ne sont plus construits (elle vaut au tag `v0.5-t9-abi`).

Du côté logiciel pur, `KFinalC.system_from_reset_C` : depuis tout état de reset de la machine privilégiée (registres définis quelconques, CSR valides quelconques, RAM égale aux octets réels de l'image), toute exécution sans prise d'interruption du minuteur traverse `boot.s`, atteint un bon état, puis enchaîne autant de phases complètes (exécution utilisateur en mode U jusqu'à un `ecall`, puis cycle du noyau compilé) qu'on veut, chaque phase étant reliée à l'exécution. Ce lien a été corrigé le 2026-10-24 : un énoncé antérieur (`system_from_reset` avec `Live`) ne reliait à l'exécution que la première phase, ce que [j8-theoreme-final.md](j8-theoreme-final.md) § 1 documente.

**Axiomes** ([tcb.md](tcb.md), « Axiomes Rocq » ; [tcb.en.md](tcb.en.md) pour le résumé) :

| Énoncés | Axiomes |
|---|---|
| `end2end_lightbulb` (socle, après réparation de T11 et T12) | `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq` ; aucun axiome non standard ni lemme admis |
| `KamiPrivEnd.p4mm_priv_sound`, `kamiStep_priv_sound` | `functional_extensionality_dep`, `eq_rect_eq` |
| `KHwLQ.hw_system_abs_Q`, `KHwLQ.hw_system_ni_Q`, `KHwSysQ.hw_system_Q_sys`, `KStepIG.hw_system_Q_iso`, `KOutQD12.hw_system_Q_out_D` | `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq` |
| `KFinalC.system_from_reset_C` (partie logicielle) | `propositional_extensionality`, `functional_extensionality_dep` |

Ce sont les trois axiomes usuels de la logique classique et de l'extensionnalité. `PA=1 scripts/kernel-build.sh` imprime les `Print Assumptions` des modules construits (la famille `KHw*` sans interruptions et `KLive` ne le sont plus par défaut) ; ils sont à relire à chaque changement de version de bedrock2, Kami ou Rocq.

### 4.2 Hypothèses du théorème logiciel

Les hypothèses `hw_ok h` et `regs_initialized regs` (état de reset) sont démontrées à partir de l'état initial de Kami ; `Stat2 imgP`, `KSafe imgP`, `DynBoot`, `UHi` sont démontrées pour l'image ([j8-theoreme-final.md](j8-theoreme-final.md) § 4). Restent, au niveau des hypothèses : la mémoire initialisée avec l'image (`img_mem` est la transcription en Coq des fichiers `program0..3.hex`, **contrôlée** par `hex-to-coq.py --check`, non prouvée) et l'hypothèse de modèle selon laquelle les adresses de code sont exécutables.

## 5. Ce qui ne l'est pas

La liste de référence est [tcb.md](tcb.md) (détail daté : [tcb-journal.md](tcb-journal.md)). Un écart ne disparaît de cette liste que lorsqu'il est fermé par une preuve ou un contrôle indépendant, avec référence.

| # | Écart | État (selon `tcb.md`) |
|---|---|---|
| T1 | Noyau de Rocq et extraction | accepté ; `rocqchk` a accepté tout le contexte de `KHw` sur un arbre antérieur (module qui n'est plus construit par défaut) ; second noyau indépendant (MetaRocq) non faisable en l'état ([reduire-la-confiance.md](reduire-la-confiance.md)) |
| T2 | Fidélité de riscv-coq et de la spécification privilégiée écrite ici à la spécification RISC-V officielle | ouvert, atténué (§ 6) |
| T3 | Extraction Kami → Bluespec puis `bsc` → Verilog ; deux modifications non prouvées de l'imprimeur et de la bibliothèque Bluespec pour l'extension M ; imprimeur `PP.ml` porté | ouvert, atténué : 24 règles sur 24 de `mkTop.v` comparées en Rocq à celles de Kami (égales, sauf deux à une garde près et une raffinée), texte SystemVerilog validé en Rocq ; restent hors preuve `bsc`, Yosys et la sémantique SystemVerilog écrite ici (§ 6) |
| T4 | Synthèse Yosys RTL → portes | ouvert, atténué : synthèse démontrée étape par étape ; restent la lecture par Yosys, les modèles des blocs et quelques passes ; aux portes, 8 programmes nus et 180 programmes aléatoires sur 180 identiques au RTL ; 154 bits de registre du RTL absents de la netlist, dans 3 registres |
| T5 | nextpnr, bitstream, FPGA | **ouvert, point d'attention** : aucun essai sur carte ; la netlist placée-routée est identique au RTL en simulation sur 12 000 000 cycles, avec des modèles de cellules écrits ou corrigés dans le dépôt ([fpga-postpnr-sim.md](fpga-postpnr-sim.md)) |
| T6 | Modèles des périphériques (UART, timer) et de la mémoire : les modules Kami `iom` et `mm` du théorème ne sont pas extraits, leurs homologues matériels sont écrits à la main | ouvert, atténué par vérification formelle (§ 6) |
| T7 | CompCert : parseur C, impression de l'assembleur, assembleur et éditeur de liens | partiel ; validateur de traduction par programme : les binaires contiennent exactement les instructions des `.s` ; les théorèmes portent sur les octets de l'image, non sur le code C |
| T8 | Sémantique `Asm` de CompCert et riscv-coq : pas de lien général | ouvert, atténué : reliées pour les formes d'instructions et les boucles des programmes ([tcb.md](tcb.md) T8) ; la preuve porte sur le code machine |
| T9 | Convention d'appel (ILP32D de CompCert contre ce que suppose le noyau) | partiel : empreinte en registres des appels système vérifiée en Rocq et comparée à CompCert, conservation de `sp`, `ra`, `s0`–`s11` à travers un `ecall` démontrée sous hypothèses ([tcb.md](tcb.md) T9) ; ABI générale non couverte ; la moitié CompCert est T8 ; programmes entiers seulement |
| T10 | Horloge, alimentation, aléas physiques | accepté, hors modèle |
| T11, T12, T13, T14 | Preuves de Kami désactivées dans l'arbre publié ; quatre lemmes admis ; RAM de `system.v` différente de la mémoire de Kami pour certaines écritures partielles ; progression du processeur | **fermés** ; T14 seulement au niveau de la sémantique de Kami |
| T15 | Temps constant du pipeline | ouvert, atténué ([tcb.md](tcb.md)) |
| T16 | Interruptions du timer dans le noyau prouvé | ouvert, partiel ([tcb.md](tcb.md)) |

Hors de cette table, d'autres hypothèses sont notées dans `tcb.md` : le fil de timer est un oracle ; l'isolation des lectures et du fetch est démontrée sur la phase utilisateur de la machine de spécification (`KernelUserNI.user_phase_ni`, sans interruption), pas sur le processeur ni entre deux exécutions complètes ; dans `KIso`, le pas utilisateur abstrait (`CUser`) est construit à chaque phase avec ses prémisses démontrées (`KChain8`) ; l'implémentation s'écarte volontairement de l'ISA (pas de mode S, pas de modes PMP NA4/NAPOT ni de bit de verrouillage, `mcycle` et `minstret` lus 0).

Point d'honnêteté sur l'historique, tel que le consigne `tcb.md` : dans l'arbre publié de bedrock2, `end2end_lightbulb` dépendait d'un axiome `cheat` de Kami (19 preuves désactivées) et de quatre lemmes `Admitted`. Le dépôt les a réactivés et prouvés (`patches/kami/0001`, `patches/bedrock2/0001`) ; le théorème de départ n'a plus alors que les trois axiomes standard.

## 6. Vérifications formelles et croisées complémentaires

Ces travaux **atténuent** des écarts ; ils ne les ferment pas, sauf mention contraire.

**`system.v` (T6).** Avec SymbiYosys (`scripts/formal-system.sh`, [t6-system-formel.md](t6-system-formel.md)) : la RAM est équivalente à la mémoire d'octets de Kami pour toute requête (par induction, à la taille déployée) ; le CLINT, le décodage d'adresses (fenêtre RAM et dix registres MMIO connus, aucune réponse ailleurs) et la trame série 8N1 suivent leurs spécifications explicites ; la RAM d'avant la correction T13 est réfutée en 6 cycles (contrôle du contrôle).

**`mkTop.v` (T3, T6).** Les files `FIFO2` de `Top.bsv` sont prouvées files en ordre ; `mkTop.v` respecte le protocole que suppose `system.v` ; la composition du vrai `system.v` et du vrai `mkTop.v` est prouvée d'un bloc, avec pour seule hypothèse des files vides à la mise sous tension. Étage par étage, la branche M (multiplication et division), l'exécution, le décodage, l'étage mémoire, le fetch, le contrôle du pipeline, le retrait sans trap, l'entrée en trap, les instructions CSR (mode U compris), la PMP des données et l'ordonnanceur de `bsc` (un cycle égal aux règles tirées une à une, 91 assertions) sont vérifiés contre l'ISA ou la spécification privilégiée en Coq ([t3-m-formel.md](t3-m-formel.md), [t3-ordonnanceur.md](t3-ordonnanceur.md), [tcb.md](tcb.md)). La fidélité des 24 règles de `mkTop.v` à celles de `p4mm` est vérifiée règle par règle ([t3-fidelite-cadrage.md](t3-fidelite-cadrage.md) § 5 : 24 sur 24, deux égales à une garde supplémentaire près, une raffinée), et le texte SystemVerilog entier est validé par une sémantique écrite en Rocq (`FidSVCheck.validate_sound`, sans axiome, recoupé sur Yosys). **Restent hors preuve** : cette sémantique, le branchement des miters (contrôlé), `bsc`, Yosys, l'exécution du code OCaml extrait ([tcb.md](tcb.md), T3).

**Spécification exécutable (T2, T3).** La spécification privilégiée est extraite de Coq en un programme OCaml (`SpecExec.exec_step`, prouvé conforme à `sat_step_irq`) et rejouée contre les traces du Verilog simulé ([spec-executable.md](spec-executable.md)) : démonstration et image de sécurité concordantes, 1 100 programmes aléatoires en cinq variantes (rangements comparés au bus, interruptions et fautes comprises), sans écart. Elle exécute 55 tests de riscv-arch-test, dont 54 avec les mêmes signatures que QEMU (le 55e ne diffère que par une adresse absolue).

**Modèle officiel Sail (T2).** Confrontation à sail-riscv 0.16 configuré comme le cœur ([spec-sail.md](spec-sail.md)) : mêmes signatures sur les 55 tests, mêmes résultats sur 1 000 programmes aléatoires du domaine commun. Elle a fait apparaître des écarts de la spécification à l'ISA (CSR inexistantes lues sans trap, `mip.MSIP` écrivable, `fence` à champs réservés, `mtval` sur 16 bits…) qu'aucun programme du système n'exerçait ; ils ont été corrigés dans le matériel et la spécification, preuves reprises (`isa-conf`, 2026-10-29), sauf `mcycle` / `minstret`. Cette confrontation est un test. Une partie est depuis démontrée en Rocq contre le modèle Sail (`proofs/sail/` : équivalence d'exécution pour 51 instructions sur 57, sous hypothèses ; liste et limites : [sail-theoremes-tete.md](sail-theoremes-tete.md), [tcb.md](tcb.md) T2).

**Portes (T4).** Les programmes nus du Lab, l'image du système et les programmes aléatoires de `gen.py` sont simulés sur la netlist de `synth_ecp5` avec des sorties identiques au RTL ; ce sont des simulations.

**Moniteur RVFI.** Le port RVFI est lu par le banc du Lab et contrôlé en simulation (307 exécutions sans écart) ; riscv-formal n'est pas fait.

## 7. Étude ASIC (J9)

Étude seulement ([j9-asic.md](j9-asic.md)) : aucune fabrication. Le cœur `mkTop` (mémoire d'instructions de 2^12 mots, les théorèmes actuels portent sur 2^14 mots, en 8 macros SRAM OpenRAM de sky130) passe dans le flux libre LibreLane 3.0.16 (PDK sky130A).

| Mesure (relevé du 2026-10-30, `core12`) | Valeur |
|---|---|
| Puce | 3,075 × 1,895 mm = 5,83 mm², dont 2,28 mm² de macros SRAM |
| Fréquence atteinte | 7,3 MHz au coin typique ; 3,6 MHz au coin lent ; 11,6 MHz au coin rapide (marge de setup négative aux coins typique et lent pour la période demandée de 120 ns) |
| Puissance estimée (coin typique, activité par défaut) | 6,7 mW |
| Routage détaillé | 0 violation |
| DRC KLayout (GDS complet) | 0 violation ; XOR Magic/KLayout : 0 différence |
| Simulation aux portes de la netlist routée | identique au RTL sur 3 000 000 de cycles (509 274 requêtes de bus, 703 caractères) |

Reproductibilité : refaite d'une traite depuis un clone neuf (2026-11-02/03), même netlist routée et même résumé octet pour octet. PDK ([reduire-la-confiance.md](reduire-la-confiance.md), [pdk-temps.md](pdk-temps.md)) : la fonction logique du Liberty égale celle du SPICE pour les 123 cellules combinatoires du cœur aux 3 coins (0 écart), et les temps du `.lib` concordent avec ngspice sur 10 cellules au coin typique (624 points, écart maximal 24,0 %, médian 2,2 %).

Ce qui n'est **pas** établi : la DRC de Magic n'a pu être faite que par tuiles, sur un GDS allégé et hors de l'intérieur des macros SRAM (360 violations `li.6`, toutes dues à l'allègement ; le dessin complet dépasse la mémoire de la machine), et le LVS n'a été fait qu'avec KLayout, en variante allégée (les netlists concordent, mais les macros SRAM sont des boîtes noires et les cellules de découplage, de remplissage, à constante et les diodes ne sont pas comparées) ; 523 réseaux restent en violation d'antenne ; l'équivalence entre netlist routée et RTL n'est établie qu'en simulation. Le système autour du cœur (RAM de 32 Kio, périphériques, plots) n'est pas dessiné. Le document n'a pas de mesure de fabrication : tout est tiré des outils de conception. La surface (5,83 mm² pour le seul cœur, environ 11 mm² avec la RAM de la démonstration, d'après le document) dépasse l'esprit des offres de navettes à petites tuiles relevées dans le document. **Aucun écart de `tcb.md` n'est fermé ou ouvert par J9** : c'est une seconde instance, technologique, des écarts T4 et T5.

## 8. Limites et menaces à la validité

- **Logiciel minuscule** : deux programmes et un message de 20 caractères, face à des systèmes réels ([etat-de-l-art.md](etat-de-l-art.md)).
- **Spécification privilégiée écrite dans ce projet** : si elle s'écartait de l'ISA, le théorème serait vrai d'une autre machine. La confrontation à QEMU et au matériel est de l'ordre du test, celle à Sail aussi hors de la partie démontrée (`proofs/sail/`), et elle a effectivement trouvé des écarts, corrigés ensuite ; il pourrait en rester hors du domaine exercé.
- **Le bas de la pile n'est pas prouvé** (T3 à T5, T10) : le théorème s'arrête au modèle Kami. Un défaut de `bsc`, de Yosys, de nextpnr ou du silicium n'est pas exclu. Aucun essai sur carte n'a eu lieu.
- **Vivacité non établie sur l'image actuelle** : `KHwProg`, `KHwLive` et `KHwCycles` ne sont plus construits ; seule reste la sûreté de la sortie (`hw_system_Q_out_D`). La simulation relève au plus 8 cycles sans retrait ([tcb.md](tcb.md) T14).
- **Sûreté de la sortie, pas sémantique complète des programmes** : le théorème dit que seul le préfixe du message sort, pas que les programmes calculent autre chose que cela.
- **Isolation** : rien n'est établi sur l'état du processeur (`hw_system_iso` / `hw_system_Q_iso` ne contraignent que le journal d'entrées-sorties) ; sur la machine de spécification, les écritures d'une phase (`good2L_iso_step`) et ses lectures et fetch (`user_phase_ni`), sans interruption.
- **Interface CompCert** : T7 à T9 (validateur de traduction, sémantique `Asm` non reliée, convention d'appel).
- **Fidélité de l'image** : la transcription des octets en Coq est contrôlée, non prouvée.
- **Preuves écrites avec un assistant d'IA** : c'est Rocq qui vérifie, mais l'*énoncé* des théorèmes reste ce qu'un lecteur doit relire en priorité.
- **Pas de relecture par des pairs** ; recherche bibliographique limitée aux sources trouvées le 2026-10-25, dont plusieurs n'ont pas été lues en entier ([etat-de-l-art.md](etat-de-l-art.md)).

## 9. Travaux voisins et part d'originalité

Les comparaisons ci-dessous sont celles de [etat-de-l-art.md](etat-de-l-art.md) (recherche du 2026-10-25), limitées ici aux travaux dont la nature a été revérifiée sur leurs pages de référence pour ce rapport. Elles ne sont pas exhaustives.

- **Verisoft** (Sarrebruck et partenaires) : pile vérifiée comprenant le processeur VAMP (pipeliné, variante de DLX), le micronoyau VAMOS, un compilateur du langage C0 vers l'assembleur de VAMP prouvé en Isabelle/HOL ([projets de l'institut d'architecture de Sarrebruck](https://www-wjp.cs.uni-saarland.de/forschung/abgeschlossen.php?lang=en), [compilateur](https://www-wjp.cs.uni-saarland.de/forschung/projekte/Compiler/index.php?lang=en)). C'est le précédent le plus proche de « du matériel au logiciel » ; il descend plus bas qu'Aizelin (jusqu'aux portes d'après `etat-de-l-art.md`, point non revérifié ici).
- **Lightbulb du MIT** (Erbsen, Gruetter, Choi, Wood, Chlipala, PLDI 2021, [page de l'article](https://adam.chlipala.net/papers/LightbulbPLDI21/)) : un système complet minuscule (logiciel d'application, pilotes, compilateur, processeur RISC-V) représenté dans Coq comme un seul objet mathématique, avec preuve de correction fonctionnelle. **Aizelin en est la base** : processeur Kami, compilateur bedrock2, riscv-coq. Ce qu'Aizelin ajoute sont le mode privilégié, un noyau, des programmes CompCert et les théorèmes de composition de § 4.
- **seL4** : micronoyau de référence, correction fonctionnelle sur RV64 annoncée en 2020, prouvé jusqu'au code exécutable en 2021 ([annonce du 2021-05-05](https://microkerneldude.org/2021/05/05/sel4-on-risc-v-verified-to-binary-code/)). Il suppose le matériel correct, contrairement à la chaîne d'Aizelin qui inclut un modèle du processeur ; son logiciel est sans commune mesure avec celui d'Aizelin.
- Les autres travaux listés dans [etat-de-l-art.md](etat-de-l-art.md) (suites du MIT sur la même pile, CakeML sur Silver, CHERIoT-Ibex, Parfait, TickTock, Serval/CertiKOS/Komodo, vérification de xv6) ne sont pas repris ici : leur description dans ce document repose en partie sur des résumés, certains textes n'ayant pas été lus en entier.

**Ce qui semble propre à Aizelin, à la connaissance de l'auteur et d'après cette recherche limitée** ([etat-de-l-art.md](etat-de-l-art.md), « Ce qui semble propre à Aizelin ») : (1) le mode privilégié (traps, interruption du timer, PMP sur données et fetch) prouvé sur le pipeline Kami contre une spécification privilégiée ; (2) sur cette base, un micronoyau à plusieurs processus avec une isolation mémoire prouvée sur la machine de spécification, et des programmes CompCert prouvés sur leur binaire ; (3) un théorème de sûreté de la sortie sur toute trace du processeur depuis la mise sous tension. La spécification privilégiée a l'inconvénient d'être écrite ici, là où d'autres projets s'appuient sur le modèle Sail officiel (point faible déjà consigné dans `etat-de-l-art.md`).

## 10. Reproduction

Tout se construit sous WSL2 / Ubuntu 24.04 (ou Linux), dans un clone sous l'ext4, pas sous `/mnt/c` ; les versions des outils sont dans `env/versions.env`. Mise en route : [setup-wsl.md](setup-wsl.md). Les commandes ci-dessous sont celles de la documentation du dépôt ; la reconstruction complète des preuves Rocq depuis un clone neuf prend 2 h 53 sur 6 cœurs ([tcb.md](tcb.md)).

```bash
bash scripts/j0-build.sh           # construit le socle (Kami, bedrock2) et applique patches/
PA=1 scripts/kernel-build.sh ~/risc-v   # compile proofs/kernel (hors DEFAULT_EXCLUDE) puis imprime Print Assumptions
bash scripts/demo.sh               # image, contrôles et simulation Verilator
python3 scripts/check-docs.py      # contrôle de la documentation bilingue
```

La vérification formelle de `system.v` et de `mkTop.v` : `scripts/formal-system.sh` (et `scripts/formal-m.sh`, `scripts/formal-sched-parts.sh`, [t6-system-formel.md](t6-system-formel.md)). La spécification exécutable : `scripts/spec-check.sh`, `scripts/spec-random.sh` ([spec-executable.md](spec-executable.md)). Sail : [spec-sail.md](spec-sail.md). L'étude ASIC : § 9 de [j9-asic.md](j9-asic.md). Le dépôt est `github.com/aizelin/aizelin`.
