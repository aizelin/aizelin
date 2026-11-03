# T3 : fidélité du Verilog engendré au module Kami — cadrage

**Français** · [English](t3-fidelite-cadrage.en.md)

Cadrage du 2026-11-03, avant tout travail : ce que « fidélité à `p4mm` » veut dire, ce qui manque, une méthode, son
coût et ses limites. Il complète le chantier de l'ordonnanceur de `bsc`, mené en parallèle sur la branche `t3-sched`.

## 1. La chaîne et ses maillons non prouvés

Le Verilog du processeur (`mkTop.v`) est produit ainsi (`scripts/regen-verilog.sh`) :

1. `p4st`, le processeur à quatre étages de Kami instancié pour RV32 dans `Kami/Ext/Extraction.v`, est un terme Coq
   de type `Modules`, de sémantique celle de Kami (`Semantics.v`) ; les théorèmes portent sur une instanciation
   voisine, `KamiProc.p4mm` de bedrock2 (`p4st` composé avec la mémoire, §3), reliée à la spécification par
   `KamiProc.proc_correct`, T-priv et T14.
2. `getModuleS` (`Synthesize.v`, 116 lignes) le met sous une forme à variables numérotées : **aucun théorème**.
3. `ModulesSToBModules` (`Ext/BSyntax.v`) le traduit en un sous-ensemble de Bluespec : **aucun théorème**.
4. Extraction vers OCaml (`Target.ml`, 62 817 lignes), puis l'imprimeur `PP.ml` (1 073 lignes, patché par
   `patches/kami/0002` et `0004`) écrit `Proc.bsv` : **non prouvé**.
5. `bsc` compile `Proc.bsv` avec `Top.bsv`, `FRAM.bsv`, `MulDiv.bsv` (patché), `RegFileZero.bsv`, `SimpleBRAM.bsv` :
   il aplatit les sous-modules, ordonnance les règles (plusieurs par cycle) et écrit `mkTop.v` : **non prouvé**.

Les propriétés de `verif/formal/` (T3 atténué étage par étage, [t3-m-formel.md](t3-m-formel.md)) confrontent
`mkTop.v` à l'ISA, à la spécification privilégiée en Coq et, pour quelques étages, à des règles de Kami recopiées à
la main dans les propriétés : elles ne disent pas que `mkTop.v` fait ce que fait le processeur de `p4mm`. Le chantier `t3-sched`
prouve qu'un cycle de `mkTop.v` équivaut à l'exécution une à une des règles qu'il fait tirer, dans l'ordre de
`bsc`, chacune sous sa garde. Il reste donc à prouver que **chaque règle de `mkTop.v` est la règle de même nom du
processeur de `p4mm`** : même garde, même mise à jour des registres, mêmes appels de méthodes externes avec les mêmes arguments.
Les deux résultats ensemble font de `mkTop.v` un raffinement de ce processeur au niveau des règles, cycle par cycle.

## 2. Méthode proposée : une référence par règle, calculée depuis le terme Kami lui-même

L'idée est de ne passer par aucun des maillons 2 à 5 pour fabriquer la référence.

- **Aplatir avec l'outil prouvé de Kami** : `inlineF` (`Inline.v`) rend un module plat dont les règles n'appellent
  plus que des méthodes externes ; `InlineFacts.inlineF_refines` prouve qu'il raffine l'original. On part donc de
  la partie processeur de `KamiProc.p4mm` aplatie par `inlineF` (les preuves de T14 calculent déjà ce terme), sans
  `getModuleS` ni `BSyntax` (§3 pour l'écart avec le terme d'`Extraction.v`).
- **Évaluateur symbolique en Coq** : une fonction qui, pour une règle plate, calcule des expressions symboliques
  (arbres de bits sur les registres d'entrée et les réponses des méthodes externes) pour la garde, chaque registre
  écrit et chaque argument d'appel externe. Kami étant en PHOAS, on instancie le type des variables par ces arbres.
  Un théorème Coq dit que l'évaluation concrète de ces arbres donne exactement ce que `SemAction` permet pour cette
  règle (mêmes écritures, mêmes appels). C'est la seule pièce nouvelle à prouver.
- **Impression en SystemVerilog** : les arbres deviennent des expressions SystemVerilog combinatoires. Ce traducteur
  est minuscule (opérateurs de bits de Kami vers ceux de Verilog), relu, et contrôlé par des mutants. Il reste dans
  la base de confiance, avec SymbiYosys.
- **Comparaison** : pour chaque règle, un circuit de comparaison (miter) combinatoire, de profondeur 1, entre la
  référence et `mkTop.v` forcé à ne tirer que cette règle (le montage de `t3-sched` : registres en ports, décisions
  `WILL_FIRE` coupées). La correspondance des noms de registres (Kami `pc` ↔ Verilog `proc_m…_pc`) est une table
  écrite à la main, vérifiée syntaxiquement (chaque registre de l'un a son image unique dans l'autre).

Ce qui en sort : chaque règle de `mkTop.v` égale la règle de même nom du processeur de `p4mm` aplati, donc de
`p4mm`, pour tout état. Les maillons 2 à 5 (`getModuleS`, `BSyntax`, extraction, `PP.ml`, `bsc` hors ordonnancement) n'ont plus à être crus
pour ce que fait chaque règle.

## 3. Limites

- Restent dans la base de confiance : le traducteur des arbres en SystemVerilog, la table des noms, SymbiYosys et
  Yosys (lecture de `mkTop.v`).
- Le terme extrait (`Extraction.v`) et le terme prouvé (`KamiProc.p4mm` de bedrock2) ne sont pas écrits pareil :
  `p4mm` compose `p4st` avec le module mémoire `mm` (`memInit`) et l'interface MMIO, initialise `pc` et le banc de
  registres à 0 explicitement (`procInit`) là où `Extraction.v` écrit `Default`, et justifie la largeur des adresses
  d'instruction par `width_inst_valid` au lieu d'une hypothèse de section. La référence se calcule donc depuis la
  partie processeur de `KamiProc.p4mm`, le terme que les théorèmes nomment, et non depuis `Extraction.v` : l'écart
  entre les deux termes est alors couvert par la comparaison elle-même. Le module `mm` correspond au côté mémoire de
  `system.v`, déjà vérifié à part (T6).
- Les modules de bibliothèque écrits directement en Bluespec (`FRAM.bsv`, `RegFileZero.bsv`, `SimpleBRAM.bsv`,
  `MulDiv.bsv`, `Top.bsv`) ne viennent pas de Kami : leur conformité aux modules Kami correspondants (banc de
  registres, mémoire) se prouve à part, comme `MulDiv.bsv` l'a déjà été (`formal-m.sh`).
- Le temps réel et l'horloge restent hors de portée ; la fidélité est au niveau des règles et des cycles.
- Les registres et les appels qui n'existent que côté Verilog (fils `WILL_FIRE`, registres de réinitialisation de
  `bsc`) doivent être neutres ; c'est à vérifier.

## 4. Coût et risques

| Étape | Contenu | Estimation |
|---|---|---|
| 1 | Évaluateur symbolique et traducteur, sans preuve ; référence de deux règles simples (`modifyPc`, `wrongEpoch`) comparée à `mkTop.v` | 1 jour |
| 2 | Les 24 règles, découpées par registre si le solveur ne conclut pas (`execNm`, `wbNm` sont les plus grosses) | 1 à 2 jours |
| 3 | Preuve Coq de l'évaluateur contre `SemAction` (expressions, structures, vecteurs, `IfElse`, appels) | 2 à 3 jours |
| 4 | Docs bilingues, `docs/tcb.md`, vérification depuis un clone neuf, fusion | une demi-journée |

Total : **4 à 6 jours**. Risques : le calcul du module aplati dans Coq peut être lourd (les preuves de T14 le font
déjà, par `kinline_compute`) ; les grosses règles (division, traps) peuvent demander le découpage par registre ou
`abc` ; une différence de forme entre les bits de Kami (`ConstExtract`, `Trunc`) et ceux de Verilog peut demander
des lemmes de normalisation dans la preuve de l'étape 3. L'étape 1 suffit à mesurer ces risques : elle sera faite
avant tout engagement sur la suite.
