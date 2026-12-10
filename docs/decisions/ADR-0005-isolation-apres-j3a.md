# ADR-0005 — Comment obtenir l'isolation des processus après J3a

**Français** · [English](ADR-0005-isolation-apres-j3a.en.md)

- Statut : **A retenue le 2026-10-14** par le propriétaire du projet (« full focus sur A, on changera le plan si ça ne fonctionne vraiment pas »). B et C restent les replis documentés ; voir la section « Décision » en fin de document
- Date : 2026-10-14

## Contexte
J3a est fait : le processeur raffine `run1 RV32IM`, le théorème de bout en bout tient toujours avec 3 axiomes standard (voir [j3a-extension-m.md](../j3a-extension-m.md)). Le plan continue par « Zicsr + traps précis, timer, mode U + PMP » pour un micronoyau avec processus isolés et préemption.

La lecture du code (`gap-analysis.md`, mise à jour du 2026-10-13, et ce qui suit) montre que ce chemin se heurte à trois obstacles de nature différente :

1. **Le pipeline est favorable, la preuve ne l'est pas.** Un trap précis a la forme d'une mauvaise prédiction (point de validation unique à l'étage `wb`), donc la microarchitecture suit. Mais il faut une quatrième classe d'instruction (« système ») énumérée par chacun des quatre niveaux de raffinement (`pinst`, `pdec`, `p3st`, `p4st`), donc reprendre `ProcThreeStInv.v` (897 lignes) et les preuves de chaque marche.
2. **La spécification riscv-coq est fausse sur les traps** (cinq écarts, `gap-analysis.md`) et la plateforme du théorème (`MinimalMMIO`) ne modélise ni CSR ni modes. La corriger touche un fichier dont dépend toute la preuve du compilateur bedrock2. Le raffinement du processeur serait contre une *autre* plateforme que celle du théorème du compilateur : il faut un pont, ou rejouer des preuves du compilateur.
3. **La mémoire programme est une copie figée au démarrage** (`pgm`) : pas de chargement dynamique de code. Le noyau et ses processus doivent être dans l'image (compatible avec le principe « noyau statique »).

Fait nouveau de J3a : la méthode « étendre le cœur, recompiler la preuve, régénérer le Verilog, tester contre un interpréteur indépendant et contre les tests officiels » est maintenant rodée et prend de l'ordre de la journée pour une extension qui reste dans les trois classes d'instructions existantes. Les traps sortent de ce cas.

## Options

**A. Traps matériels dans le cœur** (plan initial : Zicsr, `ecall`/`mret`, timer, mode U, PMP).
Fidèle au plan et à ce que fait un noyau réel. Coût : plusieurs mois, risque élevé (obstacles 1 et 2). Résultat : isolation par matériel vérifié, préemption.

**B. Isolation dans la colle mémoire, sans traps** : une unité de protection (base/borne par processus) dans la glue entre le cœur et la RAM (le module `ram`/`system.v`, déjà hors preuve, écart T6/T13), configurée par MMIO par le noyau. Une violation arrête le système (échec franc). Pas de préemption : ordonnancement coopératif (`yield` = appel de fonction + écriture MMIO).
Coût : quelques semaines. Ne touche ni à la spécification riscv-coq ni aux preuves du pipeline. Résultat : isolation par un petit bloc de Verilog **non vérifié** (à tester et à spécifier précisément), noyau coopératif. Compatible avec le théorème de bout en bout actuel pour le code du noyau (bedrock2 prouvé).

**C. Noyau coopératif sans isolation matérielle** : tout dans un espace d'adressage, processus compilés par CompCert, isolation par la correction des programmes (un programme sans comportement indéfini ne sort pas de sa mémoire). Coût : le plus faible. Résultat : un « exécutif » vérifié (ordonnanceur + IPC), pas un système avec isolation.

**D. Étape intermédiaire utile quelle que soit l'option** : diviseur multi-cycle (la fréquence tombe à 5,9 MHz avec la division combinatoire) ; port RVFI + riscv-formal (probablement hors de portée de cette machine : le contrôle borné de `mkTop` à 12 cycles consomme déjà 10 Go ; non essayé) ; pont CompCert ↔ riscv-coq (J7), nécessaire dans les trois options pour des processus compilés par CompCert.

## Recommandation
**B, précédée de D (diviseur multi-cycle) si la fréquence compte, puis C comme première livraison.** Raison : c'est le chemin qui donne le plus vite un système exécutable de bout en bout (noyau prouvé en bedrock2, processus CompCert, isolation par une unité simple et testable) en gardant intacts les 3 axiomes du théorème. Les traps (A) restent le but à long terme, mais ils exigent de refaire la spécification des traps avant d'écrire une ligne de matériel ; ce travail peut commencer par corriger riscv-coq (écarts 1 à 5) et un modèle de plateforme `MinimalCSRs`, sans toucher au cœur.

## Ce qu'il faut du propriétaire du projet
Choisir A, B ou C (ou autre). Le choix change J3 à J8 : A = plan actuel ; B/C = réécriture des jalons J3-J5 (les jalons J6-J8 : programmes CompCert, pont, théorème, restent).

## Décision (2026-10-14)
Option **A**, avec abandon vers B ou C seulement si un obstacle se révèle bloquant. Critères d'abandon fixés d'avance, pour ne pas s'obstiner : (1) la spécification des traps ne peut pas être raccordée à la plateforme du théorème du compilateur sans reprendre les preuves du compilateur bedrock2 ; (2) l'extension du pipeline à une classe d'instruction « système » exige de reprendre plus de la moitié de `ProcThreeStInv.v` sans schéma réutilisable ; (3) plus de quatre semaines sans premier raffinement prouvé de Zicsr.
Découpage en étapes, chacune livrant matériel + preuve + tests : **A1** instructions Zicsr sur un petit jeu de CSR, mode M ; **A2** `ecall`/`ebreak`/instruction illégale, `mepc`/`mcause`/`mtvec`, `mret` ; **A3** timer MMIO et interruptions ; **A4** mode U et PMP. Voir `docs/j3b-zicsr-traps.md`.
