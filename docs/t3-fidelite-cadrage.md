# T3 : fidélité du Verilog engendré au module Kami — cadrage

**Français** · [English](t3-fidelite-cadrage.en.md)

Cadrage du 2026-11-03, avant tout travail : ce que « fidélité à `p4mm` » veut dire, ce qui manque, une méthode, son
coût et ses limites. Il complète le chantier de l'ordonnanceur de `bsc`, mené en parallèle sur la branche `t3-sched`.

**État (2026-11-04)** : les étapes 1 et 2 sont faites (les 24 règles comparées, §5), l'étape 3 (preuve Coq de l'évaluateur) n'est pas faite et son obstacle est décrit au §5.6.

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

## 5. Résultats (2026-11-03 / 2026-11-04)

**Les 24 règles du processeur de `p4mm` ont chacune leur règle de `mkTop.v` comparée à la référence calculée depuis
Kami : 24 sur 24 acceptées par SymbiYosys, avec une contre-épreuve réfutée pour chaque famille de règles. La preuve
Coq de l'évaluateur contre `SemAction` (étape 3) n'est pas faite (§5.6).**

### 5.1 Mise en œuvre

| Pièce | Rôle |
|---|---|
| `proofs/fid/FidSym.v` | termes symboliques `SExp`, plongement `joinE` des expressions de Kami, évaluateur `symA` d'une règle (garde, écritures et appels conditionnels, registres natifs) |
| `proofs/fid/FidPrint.v` | impression en SystemVerilog (un fil par nœud, écritures fusionnées par registre, `Mul`/`Div`/`Rem` coupés) |
| `proofs/fid/FidRun.v`, `FidExtract.v`, `fid_main.ml` | terme de Kami, aplatissement par `inlineF`, extraction OCaml du calcul (les 24 références en 85 s, 89 224 lignes) |
| `proofs/fid/FidOps.v`, `FidOpsRun.v`, `scripts/fid-ops.sh` | contrôle de l'impression de chaque opérateur contre `evalExpr` (§5.5) |
| `scripts/formal-fid.py` | miter d'une règle : table registre de Kami ↔ registre de `mkTop`, assertions |
| `scripts/fid-gen.sh`, `fid-ns.sh`, `fid-miter.sh`, `fid-all.sh`, `fid-mut.sh` | génération des références, `mkTop_ns.v`, un miter, les 24 miters (≈ 25 min), les contre-épreuves |

`mkTop_ns.v` (fonction d'état suivant de `mkTop.v`, registres en entrées, une seule règle autorisée à tirer) vient de
`scripts/formal-sched.py` du chantier de l'ordonnanceur (`t3-sched`), qui prouve qu'un cycle de `mkTop.v` équivaut à
l'exécution une à une des règles dans l'ordre de `bsc`. Les deux résultats ensemble : `mkTop.v` raffine, cycle par
cycle, le processeur de `p4mm` au niveau des règles.

### 5.2 Le terme de référence est la partie processeur de `KamiProc.p4mm`

`ProcMemCorrect.p4st` appliqué aux arguments exacts de `KamiProc.p4mm` (`rv32Fetch` avec `width_inst_valid`,
`getBTBIndex`, `getBTBTag`, `procInit`, mémoire d'instructions de 2^10 mots) : 24 règles, `inlineF` accepte
(`snd = true`). Les références qu'il donne sont **identiques fichier par fichier** à celles du terme d'`Extraction.v`
que l'imprimeur Bluespec reçoit (`diff -r`, 89 224 lignes) : l'écart entre le terme extrait et le terme prouvé (§3)
est nul pour les règles. Les règles `processLd`/`processSt` de `mm` (côté mémoire de `system.v`, T6) ne sont pas
comparées ici.

### 5.3 Ce que « égale » veut dire, règle par règle

Pour chaque règle, état quelconque (`anyconst`), profondeur 1 : (G) la garde de Kami vaut la décision de `bsc` quand
cette seule règle est candidate ; (W) sous la garde, chaque registre de Kami a, après la règle, la valeur de sa
tranche dans `mkTop` ; les appels externes (`enq_rqFromProc`, `deq_rsToProc`) enfilent ou défilent la même donnée
dans les files `rqs`/`rss` de `Top.bsv`. Vingt et une règles sont égales sans réserve (`modifyPc`, `wrongEpoch`,
`decodeLd`, `decodeSt`, `decodeNm`, `execBypass`, `execNm`, `reqLd`, `reqSt`, `reqLdF`, `reqStF`, `repLd`, `repLdZ`,
`repSt`, `wbNm`, `wbNmZ`, `pgmInitRq`, `pgmInitRqEnd`, `instFetchRq`, `instFetchRs`, `instFetchRsIgnore`) ; les deux
autres, `pgmInitRs` et `pgmInitRsEnd`, le sont à une garde supplémentaire près (§5.4), et `irqSample` est un
raffinement (§5.4). Conventions du miter :

- les files à un élément de Kami (`full.X`/`elt.X`) correspondent aux registres `pff_rv` de `bsc` : l'élément n'est
  comparé que si la file est pleine après la règle ; l'environnement n'appelle une méthode des files `rqs`/`rss` que
  si elle est prête ;
- `mtip` n'est comparé que pour `irqSample` (il est écrit à chaque cycle par `setMtip`) ;
- les opérateurs `Mul`/`Div`/`Rem` sont coupés dans les deux modèles (mêmes opérandes comparés ; leur valeur est
  celle de `formal-m.sh`) ;
- **mémoire programme** (`pgmInitRs`, `pgmInitRsEnd`, `instFetch*`) : le registre natif `readVal.pgm`
  (`option (Bit 32)`) se lit en deux cas, `Some` sous la variable de validité (`proc_m1_readRq`, charge = registre de
  données de `mkBramInst`) et `None` sous sa négation ; le tableau `bram.pgm` de Kami (1 024 mots) est le banc
  `RegFile` de `mkTop`, extérieur à `mkTop_ns` : lecture combinatoire à l'adresse demandée (hypothèse), écriture
  comparée mot par mot par un indice quelconque (jamais par copie du tableau). `RegFile.v` est prouvé à part : mémoire de mots (`scripts/formal-regfile.sh`, §5.7).

### 5.4 Deux écarts du Verilog à Kami, constatés et bornés

1. **`pgmInitRs`, `pgmInitRsEnd` : le Verilog est plus restrictif que Kami.** L'imprimeur Bluespec de Kami (`PP.ml`,
   `ppBram`) garde la méthode `putRq` de la BRAM par `when (!readRq, noAction)` pour une écriture comme pour une
   lecture, alors que `PrimBram.v` n'exige `readVal = None` que pour une lecture. La garde de `mkTop` est donc celle de
   Kami **et** `!proc_m1_readRq` (c'est ce que le miter affirme pour ces deux règles ; sans cela il trouve le
   contre-exemple `readRq = 1`, `pinit = 0`). Raffinement, pas égalité : toute exécution de `mkTop` est une exécution
   de Kami. La différence ne s'exerce dans aucun état atteignable : `readRq` ne se pose que dans `instFetchRq`, qui
   exige `pinit`, alors que ces deux règles exigent `!pinit`.
2. **`irqSample`** n'a pas de signal `WILL_FIRE` (absente de `mkTop.order`) : `bsc` l'a réduite à l'écriture
   inconditionnelle `mtip <= EN_setMtip && setMtip_v`. Kami lit une valeur non déterministe et l'écrit dans `mtip` ;
   `mkTop` écrit celle que l'environnement présente à `setMtip` (le CLINT de `system.v`, oracle de `docs/tcb.md`). Le
   miter laisse `EN_setMtip` et `setMtip_v` libres, relie la lecture de Kami à `EN_setMtip && setMtip_v`, et affirme
   que `mtip` reçoit cette valeur sans autre registre modifié : raffinement de la règle de Kami.

### 5.5 Contre-épreuves et contrôle de l'impression

`scripts/fid-mut.sh` fausse la référence d'une règle de chaque famille (mise à jour de `sbFlags`, valeur de `mtip`,
mot lu de la mémoire programme dans `f2d`, validité de `readVal`, pas de `pinitRsOfs`, mot écrit dans la mémoire
programme, pas de `pinitRqOfs`) : les sept mutants sont réfutés, chacun sur l'assertion attendue (`a_sbFlags`, `a_mtip`, `a_elt_f2d`, `a_readVal_v`, `a_pinitRsOfs`, `a_bram_wv`, `a_pinitRqOfs`).

Le risque que le miter ne voit pas est une erreur d'impression commune à `PP.ml` et à `pw`. `scripts/fid-ops.sh` la
couvre : pour chaque opérateur de Kami (booléens, `Inv`, `Neg`, extractions, extensions, `Add`, `Sub`, bit à bit,
décalages dont l'amplitude dépasse la largeur, `Sra`, `Concat`, `Lt`, `Slt`, `ITE`, `Eq`, lecture et mise à jour de
vecteurs, de structures et de tableaux), des termes à feuilles constantes sont imprimés par `pw` et comparés par
Yosys à la valeur de `evalExpr` de Kami (54 assertions, toutes prouvées). Les cinq extensions, dont les définitions
de Kami reposent sur des preuves opaques que `vm_compute` ne traverse pas, et l'égalité de vecteurs sont comparées à
une valeur lue dans leur définition. Une contre-épreuve (`Sra` imprimé comme décalage logique) est réfutée. Non
couverts : `Mul`/`Div`/`Rem` (coupés) et l'indice de tableau hors bornes.

### 5.6 Ce qui n'est pas fait : la preuve de l'évaluateur (étape 3)

L'évaluateur symbolique `symA` et le plongement `joinE` ne sont **pas** démontrés conformes à `SemAction`. Le cadrage
(§2) comptait une induction sur la règle ; elle bute sur la **paramétricité** du PHOAS de Kami : une règle est un
terme `forall ty, ActionT ty Void`, `symA` l'évalue à `ty := SExp` et `SemAction` à `ty := type`, et rien ne relie ces
deux instanciations dans Coq (`ActionEquiv` de `Wf.v` ne relie que les formes des actions, jamais les valeurs de leurs
expressions). Les voies sont : (a) une relation logique `ActionRel R` démontrée terme à terme par une tactique, comme
`kequiv` le fait pour `ModPhoasWf`, sur les formes normales des 24 règles, puis un théorème général par cas (garde,
écritures, appels, `IfElse` par union de tables) ; (b) un axiome de paramétricité, refusé ici. Aucune n'est faite. Les
registres natifs (`readVal.pgm`), dont le type n'est pas inspectable, demandent en plus un traitement à part : le choix
`Some`/`None` de `symA` passe par trois accès `Obj.magic` à l'extraction (`FidSym.v`).

Ce qui reste donc dans la base de confiance pour T3, outre ce qui était déjà listé (SymbiYosys, Yosys, la table des
noms) : l'évaluateur `symA`/`joinE` et l'imprimeur `pw`, contrôlés ensemble par l'accord avec le Verilog de `bsc` (un
défaut d'interprétation de Kami commun à `PP.ml` et à `FidSym.v` passerait) et, pour l'impression, par `fid-ops.sh` ;
`formal-sched.py` ; le modèle de la BRAM (`RegFile`, prouvé mémoire de mots à un bit de donnée près, §5.7) et des files (`FIFO2`, prouvée en ordre, T6).

### 5.7 Le banc `RegFile` est une mémoire de mots (2026-11-04)

`scripts/formal-regfile.sh` (propriétés `verif/formal/regfile_props.v`, insérées dans le module de la bibliothèque de
`bsc`, copie figée `verif/formal/gen/RegFile.v`) : pour une adresse quelconque J, une lecture en J rend le dernier mot
écrit en J sur les cinq ports, quelles que soient les écritures ailleurs ; induction temporelle du SAT de Yosys. Prouvé
pour l'adresse déployée (10 bits, 1 024 mots) avec des mots d'un bit, et pour 16 mots de 8 bits ; l'écriture qui ignore
le bit 0 de l'adresse est réfutée dans les deux. **Réserve** : les mots de 32 bits ne concluent pas (SAT au-delà de
100 s, sans cause claire — 24 bits concluent, 16 non ; `yices` et `abc pdr` n'ont pas conclu non plus). Le passage à 32
bits repose sur la lecture du source : `arr[ADDR_IN] <= D_IN` et `D_OUT = arr[ADDR]` copient des mots entiers, les bits
de donnée sont indépendants. Hors CI.

### 5.8 Preuve de l'évaluateur : ce qui est démontré (2026-11-04)

`proofs/fid/FidSound.v` (compilé par `scripts/fid-gen.sh`, sans `Admitted`, seul axiome `functional_extensionality_dep`,
déjà dans la liste du projet) pose la voie (a) du §5.6 : `den` donne la valeur d'un terme symbolique ; `ER` relie une
expression de Kami instanciée à `SE` et la même instanciée à `type` ; **`joinE_sound`** démontre que le plongement
`joinE` d'expressions reliées a pour valeur leur évaluation par `evalExpr` (opérateurs booléens et binaires, `ITE`, `Eq`,
lectures d'indices, de champs et de tableaux, constructeurs de vecteur, de structure et de tableau, mises à jour, variables
syntaxiques et natives ; les constructeurs passent par des relations mutuelles `VR`, `AVR`, `SR` et un schéma d'induction
combiné, la structure par `functional_extensionality_dep`) ;
`AR` relie deux actions de même forme (appel, `Let_`, lecture non déterministe, lecture et écriture de registre, `IfElse`,
`Assert_`, `Return`) ; `Shift` et ses lemmes décrivent l'accumulation des effets. **Non démontré** : le théorème d'existence d'un `SemAction` avec ses cartes d'écritures et d'appels
(disjonction des écritures par `IfElse`), le cas des registres natifs, et la preuve de `AR` pour chacune des 24 règles. Le décalage de l'accumulateur par `symA` est démontré (`symA_shift` : `ShiftFn`, `ShiftFn_pre`, `ShiftFn_bind`, tous les
constructeurs d'action, registres natifs compris ; il s'appuie en plus sur les trois paramètres `natSome`, `natIsSome`,
`natPayload` de `FidSym.v`, réalisés à l'extraction). Les effets «activés» sous une valuation (`enW`, `enC`, `enN`) et le lemme `symA_off` (un chemin dont la condition est fausse n'ajoute aucun effet activé ni ne change la garde) sont démontrés, ainsi que **`ar_exists`**, le théorème d'existence : pour deux actions reliées par `AR` (sans registre natif), sous une valuation `rho` qui donne aux registres leurs valeurs d'avant, si le chemin est actif, la garde vraie et les écritures et appels activés sans doublon de registre ni de méthode, il existe un `SemAction` de l'action concrète dont la valeur de retour est celle du terme symbolique, dont les écritures sont exactement les écritures activées et dont les appels portent exactement les méthodes activées (cartes `M.add`, `M.union`, disjonction par `combine`). `proofs/fid/FidAR.v` démontre `AR` (pour toute valuation) pour 17 des 24 règles du processeur aplati (19 avec `proofs/fid/FidARwb.v`), par calcul de la forme de chaque règle (`vm_compute`) et une tactique qui parcourt ses constructeurs (325 s, 2,4 Go) : `irqSample`, `execBypass`, `pgmInitRq`, `pgmInitRqEnd`, `wrongEpoch`, `decodeLd`, `decodeSt`, `decodeNm`, `modifyPc`, `execNm`, `reqLd`, `reqSt`, `repSt`, `repLdZ`, `repLd`, `reqStF`, `reqLdF`. Les deux gros retraits `wbNmZ` et `wbNm` sont démontrés à part dans `proofs/fid/FidARwb.v`, hors de `scripts/fid-gen.sh` car très lourds (4 787 s, 8 Go au total). Restent : les arguments et valeurs de retour des appels dans l'énoncé d'existence, le sens réciproque (`ar_conv` de `proofs/fid/FidConv.v`, démontré le 2026-11-05 sans `Admitted`, couvre les actions sans `ReadNondet` — parmi les 17 règles dont `AR` est démontré sans retrait, seule `irqSample` (l'échantillon de l'oracle du timer) en emploie : pour tout `SemAction` d'une action reliée par `AR` et toute valuation `rho` accordée avec les valeurs de retour des appels de la trace (`Hc`), la garde est vraie, les écritures et appels activés sont sans doublon et égaux à ceux de la trace, et la valeur de retour est celle du terme symbolique ; axiomes en plus de ceux d'`ar_exists` : `eq_rect_eq`) ; une telle `rho` existe : `proofs/fid/FidKind.v` démontre l'égalité décidable des `Kind` de Kami (`kdec`, écrite ici ; correction du 2026-11-05 : Kami fournit déjà `decKind` dans `Syntax.v`, que l'on aurait pu utiliser, et la mention précédente « absente de la bibliothèque » était fausse) et `proofs/fid/FidRho.v` construit la valuation d'une trace (`rho_of`, qui lit les noms `r_<registre>` dans l'ancien état et `c<n>_<méthode>` dans les appels) et démontre `rho_exists` puis le raccord `ar_conv_run` : pour toute trace d'une action reliée par `AR` (pour toute valuation) et sans `ReadNondet`, la valuation de la trace donne les effets de l'évaluateur symbolique ; sans axiome classique (`eq_rect_eq` seulement en plus de ceux d'`ar_exists`) [Plan du sens réciproque (2026-11-05) : `AR rho` ne donne la relation des suites d'un appel ou d'une lecture non déterministe que pour `v2 = den rho v1`, donc pour une valuation fixée ; le théorème se énonce avec `forall rho, P rho -> AR rho a1 a2` où `P` accumule les affectations faites jusqu'ici (`rho (c<n>_<méthode>) = valeur rendue`, `rho (nd<n>) = valeur lue`), et conclut `exists rho, P rho /\ ...` ; `rho` se construit par une liste de substitutions (valeur par défaut ailleurs), les noms étant deux à deux distincts grâce au compteur `cnt`. Seule la règle `irqSample` (l'échantillon de l'oracle du timer) emploie `ReadNondet` parmi les règles testées : le théorème se limite aux actions sans lecture non déterministe, dont la valeur n'est pas enregistrée dans la trace d'un `SemAction`. `proofs/fid/FidGlue.v` en tire le raccord `rule_conv` pour une règle donnée (`AR` et `NoND` donnent les effets symboliques de toute trace), avec `NoND` démontré pour toutes les règles dont `AR` l'est sauf `irqSample` (16 règles par `FidGlue.v`, plus `wbNm` et `wbNmZ` par `FidGlueWb.v`, calcul léger : la forme des règles est déjà calculée dans `FidAR.v` ; `rule_conv` s'applique donc aussi à ces deux retraits avec `ar_wbNm`/`ar_wbNmZ` de `FidARwb.v`) ; `irqSample` fait l'objet de `proofs/fid/FidIrq.v` (`conv_irq`, théorème direct : la valeur lue est celle que la trace écrit dans `mtip`, la valuation fixe `nd0` à cette valeur ; mêmes axiomes) .], les constructeurs natifs de `AR` (cinq règles lisent ou écrivent un registre natif `readVal.*` : `instFetchRsIgnore`, `instFetchRq`, `instFetchRs`, `pgmInitRs`, `pgmInitRsEnd`) ; essai du 2026-11-05 : une extension de `AR` à une relation de valeurs natives `Rn` abstraite ne suffit pas, car ces règles font un `match x with Some _ | None` sur la valeur native dans le terme même (constante `Const (match x …)`) : il faut figer la structure de la valeur native (option) dans la relation et dans `symA`, non faire une relation abstraite, le raccord de ces trois théorèmes pour une règle donnée. Même achevé, ce théorème ne ferme pas T3 : l'imprimeur de `SExp` vers SystemVerilog (`FidPrint.v`) reste non prouvé, contrôlé opérateur par opérateur et règle par règle par Yosys. L'écart T3 reste atténué.

### 5.9 Registres natifs : décision (2026-11-05)

Les cinq règles à registre natif (`instFetchRsIgnore`, `instFetchRq`, `instFetchRs`, `pgmInitRs`, `pgmInitRsEnd`) manipulent une valeur de type `option (SExp (Bit 32))` d'un côté et `option (word 32)` de l'autre (le genre natif dépend de l'instanciation), et la règle fait un `match` sur cette valeur. Trois voies : (A) des axiomes sur `natSome`, `natIsSome`, `natPayload` ; (B) une refonte de `symA` (et de l'extraction OCaml) pour figer la structure `option` ; (C) une couche additive.

**Choix : (C), sans axiome ni modification de `symA`, de `AR` ni des preuves existantes.** On ajoute une relation `ARN` à deux genres natifs distincts (`option (SExp (Bit 32))` contre `option (word 32)`, `Some e` relié à `Some w` quand `den rho e = w`, `None` à `None`) avec ses constructeurs de lecture et d'écriture natives, et les théorèmes d'existence et de réciproque pour ces cinq règles, **conditionnels** à trois hypothèses de section qui décrivent le comportement des paramètres `natSome`, `natIsSome`, `natPayload` sur ce seul genre (`natSome (option (SExp (Bit 32))) None e = Some e`, etc.), vraies par réalisation OCaml (`fid_native.ml`). Raisons : (A) élargit la base de confiance par des axiomes que l'on s'interdit ; (B) modifie `symA` et invalide `symA_shift`, `symA_off`, `ar_exists`, `ar_conv` et les 19 preuves de `AR` (plus de 80 minutes de recompilation du seul `FidARwb.v`) ; (C) ne touche à rien de ce qui est démontré et rend explicite ce qui reste hypothèse. Ce que (C) ne ferme pas : les trois hypothèses de section restent un contrat avec l'extraction ; elles figureront dans `docs/tcb.md` si la couche est menée à terme. Travail estimé : plusieurs heures (cas de lecture à deux branches `rvv`/`rvd` dans l'existence et la réciproque) ; rien de plus de 3 Go de mémoire (la forme des règles est déjà calculée). L'imprimeur `FidPrint.v` vient ensuite.

**Étape 1 faite (2026-11-05)** : `proofs/fid/FidARN.v` définit `ARN` (relation `AR` plus lecture native, écriture de `None` et de `Some x`, valeurs natives reliées par `RnO`) et démontre `ARN` pour les cinq règles natives (`instFetchRsIgnore`, `instFetchRq`, `instFetchRs`, `pgmInitRs`, `pgmInitRsEnd`), pour toute valuation, avec pour seul axiome `functional_extensionality_dep` et sans hypothèse de section sur `natSome`/`natIsSome`/`natPayload` (elles ne servent qu'aux théorèmes d'existence et de réciproque, étape 2). Les conversions de largeur (`width_inst_valid`) se règlent par l'unicité des preuves d'égalité sur `nat` (`Peano_dec.UIP_nat`). La relation est donc établie pour les 24 règles du processeur aplati : `AR` pour 19, `ARN` pour 5. Reste l'étape 2 : existence et réciproque pour les natives, conditionnelles aux trois hypothèses de section.

**Étape 2, sens réciproque fait (2026-11-05)** : `proofs/fid/FidConvN.v` démontre `ar_convN`, le sens réciproque pour `ARN` (registres natifs compris, sans `ReadNondet`) : pour toute trace d'une action reliée par `ARN`, la valuation accordée donne la garde, la valeur de retour, les appels et les écritures (syntaxiques ou natives, décrites par appartenance : la trace contient exactement les entrées activées). `proofs/fid/FidGlueN.v` construit la valuation (`rho_ofN`, qui lit `rvv_<r>` et `rvd_<r>` dans une fonction `xs` des valeurs natives) et en tire `rule_convN` pour les cinq règles natives (avec `NoND` démontré pour chacune). Hypothèses, **contrat avec l'extraction** (`fid_native.ml`), non axiomes : `natSome (option (SExp (Bit 32))) None e = Some e`, `natIsSome … (Some e) = true`, `natIsSome … None = false`, `natPayload … (Some e) d = e` ; plus `WFN` (les registres natifs de l'état d'avant ont la valeur `xs r`). Elles figurent dans `docs/tcb.md`. **L'existence est faite aussi** : `proofs/fid/FidExN.v` démontre `ar_existsN` (extension d'`ar_exists` aux registres natifs : si le chemin est actif, la garde vraie et les clés d'écriture et d'appel sans doublon, il existe une trace dont les écritures, syntaxiques ou natives, et les appels sont exactement les effets activés), et `rule_existsN` (`FidGlueN.v`) l'instancie pour les règles natives, sous les mêmes quatre équations (contrat avec l'extraction) et une hypothèse `HoldN` sur l'état d'avant des registres natifs (déclarés dans `ndecl`, ajoutée à `ARN`). Mêmes axiomes que `ar_exists`. Les deux sens de la conformité sont donc démontrés pour les 24 règles du processeur aplati (sans `ReadNondet`, sauf `irqSample` par `conv_irq`) ; reste l'imprimeur `FidPrint.v`.

### 5.10 Imprimeur `FidPrint.v` : ce qui est prouvable (2026-11-05)

L'imprimeur traduit un terme symbolique `SExp` en texte SystemVerilog (un fil `tN` par nœud). Le prouver contre la sémantique de SystemVerilog est impossible dans ce projet : il n'existe pas de modèle de SystemVerilog en Rocq, et en écrire un fidèle (largeurs, extensions, priorités, signes) reviendrait à le supposer. Ce qui est prouvable est une étape intermédiaire, qui réduit la base de confiance sans la fermer : (1) passer par un **arbre syntaxique SV** intermédiaire (fils, concaténations, sélections de bits, opérateurs, ternaire, comparaisons) muni d'une **sémantique à vecteurs de bits** écrite ici ; (2) démontrer que la traduction `SExp` vers cet arbre préserve `den` (même valeur sous toute valuation), règle par règle comme l'imprimeur actuel (un fil par nœud) ; (3) laisser dans la base de confiance le seul **afficheur** de l'arbre en texte (parenthésage, noms) et la sémantique de SystemVerilog elle-même, que Yosys exerce déjà sur chaque règle. Coût : réécriture de `FidPrint.v` (242 lignes) pour passer par l'arbre, preuve de préservation de `den` par opérateur (une soixantaine de cas), recontrôle par Yosys que le texte imprimé est inchangé ; plusieurs heures, moins de 3 Go. Cela ne ferme pas T3 : l'afficheur, la sémantique de SystemVerilog, `bsc` et Yosys restent dans la base de confiance (voir `docs/tcb.md`).

**Palier 1a fait (2026-11-05)** : `proofs/fid/FidSV.v` définit une sémantique de vecteurs de bits sur `Z` (valeur de largeur `w` dans `[0, 2^w[`, opérateurs par arithmétique modulaire : `sv_add`, `sv_sub`, `sv_neg`, `sv_inv`, `sv_and`, `sv_or`, `sv_xor`, `sv_sll`, `sv_srl`, `sv_sra`, `sv_lt`, `sv_slt`, `sv_concat`, `sv_slice`, `sv_zext`, `sv_sext`) écrite ici, indépendamment de `Zmod` de Kami, et démontre que les opérateurs de Kami (`evalUniBit`, `evalBinBit`, `evalBinBitBool`) s'y conforment pour `Add`, `Sub`, `Neg`, `Inv`, `Band`, `Bor`, `Bxor`, `Sll`, `Srl`, `Sra`, `Lt`, `Slt`, `Concat`, `ConstExtract`, `Trunc`, `TruncLsb` (sans axiome autre que ceux de la bibliothèque). Restent : extensions `ZeroExtendTrunc`/`SignExtendTrunc` (transtypages), opérateurs booléens, constantes, égalité, `Mul`/`Div`/`Rem` (coupés par l'imprimeur : entrées libres), puis l'arbre SV, la traduction depuis `SExp` et la préservation de `den`, puis structures, vecteurs, tableaux, fusion des écritures et noms.

**Palier 1b fait (2026-11-05)** : `FidSV.v` couvre aussi `ZeroExtendTrunc` et `SignExtendTrunc` (transtypages réglés par un lemme `unsigned_eq_rec'`), les opérateurs booléens (`sv_notb`, `sv_andb`, `sv_orb`) et l'égalité sur `Bit n` et `Bool` : tous les opérateurs scalaires de Kami sont conformes à la sémantique de vecteurs de bits, sauf `Mul`/`Div`/`Rem` que l'imprimeur coupe en entrées libres. Reste : l'arbre SV, la traduction depuis `SExp` et la préservation de `den` (palier 2), puis structures, vecteurs, tableaux, fusion des écritures et noms.

**Palier 2 fait (2026-11-05)** : `proofs/fid/FidSVTree.v` définit l'arbre SV du fragment scalaire (`sv` : variables, littéraux, opérateurs booléens et de vecteurs de bits, concaténation, sélection, extensions, multiplexeur, égalité, comparaisons), sa sémantique `evs` (par les opérateurs de `FidSV.v`), la traduction `tosv` depuis `SExp` (qui ne traduit pas `Mul`/`Div`/`Rem`, coupés par l'imprimeur, ni les structures, vecteurs et tableaux) et démontre **`tosv_sound`** : pour tout terme scalaire traduit, la valeur de l'arbre sous l'environnement qui donne à chaque variable son encodage est l'encodage de `den`. Seul axiome : `functional_extensionality_dep`. Reste : l'extension aux genres structurés (structures, vecteurs, tableaux : décalages de champ, concaténations, `upd` à masques), puis l'imprimeur lui-même passant par l'arbre (fils, fusion des écritures, noms).

**Palier 3a fait (2026-11-05)** : `proofs/fid/FidSVK.v` définit l'encodage à plat `encK` des valeurs de tous les genres de Kami tel que l'imprimeur les place dans un fil (premier champ de structure à poids fort, éléments de vecteur et de tableau d'indice croissant à poids croissant), démontre sa borne (`encK_range`), le placement des champs (`field_bound`) et **`field_ok`** : l'encodage du champ `i` d'une structure est la sélection de largeur `kw` à `field_off` de l'encodage de la structure (aucun axiome). `FidSVTree.v` utilise désormais `encK` : `tosv` traduit aussi les variables de tout genre et `SReadField`, et `tosv_sound` couvre ce cas (seul axiome : `functional_extensionality_dep`). Reste : `SReadIndex` et `SReadArrayIndex`, `SBuildVector`, `SBuildStruct`, `SBuildArray`, `SUpdateVector`, `SUpdateArray` (concaténations dans l'ordre de `interleave`, masques de `upd`), les constantes de genre structuré, puis l'imprimeur lui-même passant par l'arbre (fils, fusion des écritures, noms).

**Palier 3b fait (2026-11-05)** : `FidSVK.v` démontre `packN_slice` (l'élément `j` d'une somme empaquetée est la sélection de son rang) et **`vec_index_ok`** (l'encodage de l'élément d'un vecteur est la sélection `y[x*w +: w]` de l'encodage du vecteur, pour tout indice du domaine), sans axiome ; l'arbre SV reçoit le nœud `VIndex` (décalage dynamique, `sv_index`) et `tosv_sound` couvre `SReadIndex`. Restent : `SReadArrayIndex` (l'indice hors bornes se lit `x` en SystemVerilog et est ramené par `natToFin` dans Kami : hypothèse de borne à ajouter), `SBuildStruct`, `SBuildVector`, `SBuildArray` (concaténations dans l'ordre de `interleave` : la preuve de `tosv_sound` doit passer d'une induction simple à une récurrence imbriquée sur les listes d'éléments), `SUpdateVector`/`SUpdateArray` (masques de `upd`), les constantes de genre structuré, puis l'imprimeur lui-même passant par l'arbre (fils, fusion des écritures, noms).

**Palier 3c fait (2026-11-05)** : `tosv_sound` est devenu un `Fixpoint` (récurrence sur le terme, avec une récurrence imbriquée sur la liste d'éléments typés, énoncée sur `tosv (SBuildStruct il)` lui-même) et couvre `SBuildStruct` : la traduction concatène les champs (premier champ à poids fort) et la valeur de l'arbre est l'encodage à plat de la structure construite. Seul axiome : `functional_extensionality_dep`. Restent : `SBuildVector` et `SBuildArray` (ordre de `interleave`, lien avec `evalVec`), `SUpdateVector`/`SUpdateArray` (masques de `upd`), `SReadArrayIndex` (hypothèse de borne), les constantes de genre structuré, puis l'imprimeur lui-même passant par l'arbre.

**Palier 3d fait (2026-11-05)** : `proofs/fid/FidSVV.v` démontre que le `j`-ième élément de l'entrelacement des moitiés d'un `Vec` (`interleave`, `vec_elems`) est `evalVec` à l'indice `natToWord m j` (`interleave_nth`, `natToWord_odd`, `natToWord_tl`, `vec_elems_nth`, et la version générique `interleave_word`), sans axiome ; `FidSVTree.v` traduit `SBuildVector` (`sv_pack` : les éléments en concaténation, indice 0 à poids faible) et `tosv_sound` le couvre par une récurrence imbriquée sur le `Vec`. Seul axiome : `functional_extensionality_dep`. Restent : `SBuildArray`, `SUpdateVector`/`SUpdateArray` (masques de `upd`), `SReadArrayIndex` (hypothèse de borne), les constantes de genre structuré, puis l'imprimeur lui-même passant par l'arbre.

**Palier 3e fait (2026-11-05)** : `proofs/fid/FidSVU.v` démontre les lemmes de bits d'une somme `a + 2^k·b` (`tb_add`, `tb_small`) et `upd_slot` (le masque `(y & ~(ones << s)) | (x << s)` remplace exactement une tranche), `FidSVUp.v` en déduit `packN_split`, `packN_update` et **`vec_update_ok`** (la mise à jour d'un élément de vecteur par masque est l'encodage du vecteur mis à jour), sans axiome ; l'arbre SV reçoit `VUpdV` et `tosv_sound` couvre `SUpdateVector`. Restent : `SBuildArray`, `SUpdateArray` et `SReadArrayIndex` (l'indice est ramené par `natToFin` dans Kami : hypothèse de borne), les constantes de genre structuré, puis l'imprimeur lui-même passant par l'arbre.

**Constantes (2026-11-05)** : `tosv` traduit désormais toute constante, de tout genre, en littéral `VLit (kw k) (encK k (evalConstT c))` : `tosv_sound` le couvre trivialement, et **l'impression du littéral** (`pconst` : ordre des champs d'une constante structurée, des éléments d'un vecteur) reste donc du ressort de l'afficheur, contrôlé par Yosys. Restent : `SBuildArray`, `SUpdateArray` et `SReadArrayIndex` (hypothèse de borne : Kami ramène un indice hors bornes sur le dernier élément par `natToFin`, SystemVerilog lit autre chose ; les tableaux servent aux tables constantes de décodage de `IsaRv32.v`), puis l'imprimeur lui-même passant par l'arbre (fils, fusion des écritures, noms).

**Palier 3f fait (2026-11-05)** : `tosv_sound` couvre `SBuildArray` (éléments en concaténation, indice 0 à poids faible ; récurrence imbriquée sur le `Vector.t` d'éléments, lien avec `evalArray` par `Fin.of_nat_lt`), sans axiome supplémentaire. Restent : `SUpdateArray` et `SReadArrayIndex`, qui ne valent que pour un indice dans les bornes (hypothèse portant sur les termes qui apparaissent : Kami ramène sinon l'indice sur le dernier élément par `natToFin`), puis l'imprimeur lui-même passant par l'arbre (fils, fusion des écritures, noms).

**Palier 3g fait (2026-11-05)** : `proofs/fid/FidSVA.v` démontre la lecture et la mise à jour d'un élément de tableau (`arr_index_ok`, `arr_update_ok`, `natToFin_of_nat_lt`, `natToFin_min`, `of_nat_lt_inj`), sans axiome ; l'arbre SV reçoit `VIndexC` et `VUpdC`, dont la sémantique ramène l'indice sur le dernier élément par `min` comme `natToFin` de Kami, et **`tosv_sound` couvre tous les constructeurs de `SExp`**, sauf `Mul`/`Div`/`Rem` (que l'imprimeur coupe en entrées libres) et l'égalité des genres structurés. **Écart à porter par l'afficheur** : `VIndexC` et `VUpdC` s'impriment `y[x*w +: w]` et le masque de `upd`, qui ne valent que pour un indice dans les bornes (hors bornes, SystemVerilog lit autre chose que le dernier élément) ; la fidélité d'une règle suppose donc que ses indices de tableau sont dans les bornes, obligation que Yosys exerce et que l'on ne prouve pas ici. Reste : l'imprimeur lui-même passant par l'arbre (fils `tN`, fusion des écritures sous exclusivité des conditions, noms, `sanit`).

**Palier 4a fait (2026-11-05)** : `proofs/fid/FidFlat.v` définit l'aplatissement `flat` d'un arbre SV en programme de fils (un fil par nœud, références `#xxx` disjointes des entrées, largeur par `svw`) et démontre **`flat_sound`** : pour tout arbre dont les entrées ne portent pas de nom de fil (`fresh`), la valeur du fil résultat dans le programme évalué fil par fil est la valeur de l'arbre (`evs`), les références visent des fils antérieurs et le programme prolonge le précédent. **Aucun axiome** (« Closed under the global context »). Avec `tosv_sound`, cela prouve la chaîne `SExp` → arbre SV → programme de fils pour toute expression traduite. Restent, dans l'imprimeur lui-même : fusion des écritures d'un même registre (sous exclusivité des conditions), numérotation et noms réels des fils (`"t" ++ nstr n`, `sanit`, injectivité), assemblage du module (entrées, sorties, déclarations), l'intégration de `tosv` et `flat` dans `FidPrint.v` et dans l'extraction OCaml, et le recontrôle par Yosys du texte engendré.

**Palier 4b fait (2026-11-05)** : `proofs/fid/FidMerge.v` démontre la fusion des écritures d'un même registre par l'imprimeur (`merge_one`, `merge_writes` de `FidPrint.v`, tels que compilés) : **`merge_writes_sound`** (avec `SpecAcc_rev` pour le renversement `rev` de l'imprimeur) — l'accumulateur a une entrée par registre ; la condition d'une entrée est vraie ssi la condition d'une écriture de ce registre est vraie ; sa valeur est alors celle d'une écriture de ce registre dont la condition est vraie ; chaque écriture a une entrée de son registre. Hypothèse : toutes les écritures d'un même registre ont le même genre (`Hkind`, vraie pour un registre de Kami). **Exclusivité non requise pour ce lemme** : elle sert seulement à identifier cette écriture à l'unique écriture activée de la sémantique de Kami. Axiomes : `functional_extensionality_dep` et `eq_rect_eq` (famille déjà présente). Reste : la même fusion pour les écritures de registres natifs (`merge_n_one`), la numérotation et les noms réels des fils (`"t" ++ nstr n`, `sanit`, injectivité), l'assemblage du module, l'intégration de `tosv`/`flat` dans `FidPrint.v` et l'extraction OCaml, et le recontrôle par Yosys.

**Palier 4c fait (2026-11-05)** : `proofs/fid/FidMergeN.v` démontre la même fusion pour les écritures de registres natifs (`merge_n_one`, `merge_nwrites` de `FidPrint.v`, tels que compilés) : **`merge_nwrites_sound`** (avec `SpecN_rev`) — une entrée par registre ; condition vraie ssi celle d'une écriture de ce registre l'est ; validité et charge alors égales à celles d'une écriture de ce registre dont la condition est vraie. Sans genres, donc sans `eq_rect_eq` ; aucun `Admitted`, aucun axiome nouveau. Reste : numérotation et noms réels des fils, assemblage du module, intégration de `tosv`/`flat` dans `FidPrint.v` et l'extraction OCaml, recontrôle par Yosys. T3 reste « atténué ».

**Palier 4d fait (2026-11-05)** : `proofs/fid/FidNames.v` démontre `nstr_inj` (le numéro écrit en décimal par `nstr` détermine `n`, pour `n < 10^20`) et `twire_inj` : les noms `t<n>` des fils de `emit` sont deux à deux distincts. Sans axiome. **Non démontré, et pas démontrable en général** : `sanit` (le point devient un souligné) n'est pas injective (`a.b` et `a_b` collent) ; l'absence de collision entre noms de registres, de fils d'entrée (`c<n>_…`, `nd<n>`, `rvv_…`) et fils `t<n>` reste une propriété de l'ensemble fini des noms de Kami, contrôlée par l'afficheur et par Yosys (déclaration en double), donc laissée à la base de confiance. Reste : assemblage du module, intégration de `tosv`/`flat` dans `FidPrint.v` et l'extraction OCaml, recontrôle par Yosys. T3 reste « atténué ».

**Palier 5 fait (2026-11-05)** : `proofs/fid/FidPrint2.v` imprime chaque expression par `tosv` puis `flat` (un fil `t<n>` par nœud ; constantes en fils), avec repli sur l'ancien imprimeur `pw` quand `tosv` ne traduit pas. `scripts/fid-gen.sh` extrait `out2` (`FID_SV=1` dans `fid_main.ml`). Contrôle : les 24 miters SymbiYosys (références `REF=…/ref2`) donnent PASS. Ce que cela établit : les références obtenues par le chemin dont la préservation est démontrée sont équivalentes à `mkTop`, règle par règle, comme les anciennes. Ce que cela n'établit pas : l'affichage (texte des nœuds, littéraux) et le repli restent non prouvés ; le raccord des fusions démontrées à l'assemblage du module (garde, appels, sorties) n'est pas formalisé. T3 reste « atténué ».

**Précision sur le repli (2026-11-05)** : parmi les 24 règles, seule `execNm` emprunte le repli sur l'ancien imprimeur (16 opérateurs `Mul`/`Div`/`Rem` coupés en entrées libres, mesuré par `grep cut` sur les références) ; les 23 autres sont imprimées intégralement par le chemin `tosv`+`flat`. Ce repli est inhérent, pas une lacune de la preuve : un opérateur coupé n'a pas la sémantique de Kami (entrée libre), `tosv_sound` ne peut donc pas le couvrir ; la branche M est vérifiée à part contre l'ISA (`scripts/formal-m.sh`, `docs/t3-m-formel.md`).

**Palier 6 fait (2026-11-05)** : `proofs/fid/FidNamesCheck.v` établit par calcul dans Coq (`vm_compute`, `sanit_injective_on_regs`) que les noms de registres du processeur aplati sont deux à deux distincts et le restent après `sanit` : aucune collision `a.b`/`a_b` entre registres. Restent contrôlés par Yosys seulement : les autres noms d'entrée (`c<n>_<méthode>`, `nd<n>`, `rvv_*`/`rvd_*`), qui dérivent de numéros et de noms de méthodes. T3 reste « atténué ».

**Palier 6 bis (2026-11-05)** : `regs_not_generated` (`FidNamesCheck.v`, calculé dans Coq) : aucun nom de registre, après `sanit`, n'a la forme d'un nom engendré par l'imprimeur (`t<n>`, `c<n>…`, `nd<n>`, `cut…`, `rvv_…`, `rvd_…`). Avec `nstr_inj` (numéros distincts ⇒ noms distincts) et la distinction des préfixes, les noms d'entrée et de fils ne se heurtent donc pas aux registres ; la déclaration en double de Yosys n'est plus la seule garde. T3 reste « atténué ».

**Palier 7 fait (2026-11-06)** : `proofs/fid/FidMod.v` démontre le lien entre les fusions et l'assemblage, au niveau d'un module *structuré* (liste de fils partagée `flat_all`, une référence par sortie, sémantique = évaluation des fils dans l'ordre, `evprog`). `mk_mod_sound` : les sorties d'un module assemblé à partir d'expressions de Kami valent leur valeur codée (`encK`). `asm_writes_sound` : pour les écritures fusionnées `rev (merge_writes l nil)` (avec `Hkind`), la sortie de condition vaut 1 ssi la condition d'une écriture de ce registre est vraie, et alors la sortie de valeur est celle d'une telle écriture. Axiomes : `functional_extensionality_dep`, `eq_rect_eq`. **Limites, à ne pas surestimer** : (1) seules les écritures ordinaires sont assemblées ainsi (pas encore les écritures natives, les appels, la garde : même schéma, `merge_nwrites_sound` est prêt) ; (2) `FidPrint2.v` imprime chaque expression avec son propre aplatissement, pas le programme partagé de `mk_mod` : le lien formel entre le texte engendré et cette structure n'est pas établi (c'est l'afficheur, dans la base de confiance) ; (3) l'hypothèse `fresh` des arbres SV (aucun nom d'entrée ne commence par `#`) est une hypothèse du théorème, pas démontrée. T3 reste « atténué ».

**Palier 7 bis (2026-11-06)** : `FidMod.v` assemble aussi les écritures natives (`asm_nwrites_sound`, d'après `merge_nwrites_sound` ; trois sorties par registre : écriture, validité, charge). La garde et les appels (condition, argument) ne sont pas fusionnés : leurs sorties sont des instances directes de `mk_mod_sound` (liste d'expressions de sortie). Mêmes limites que le palier 7 : structure du module, pas le texte engendré ; `fresh` en hypothèse. Il reste donc hors preuve : le lien texte engendré ↔ structure (l'afficheur), la sémantique SystemVerilog, `bsc`, Yosys, le repli de `execNm`. T3 reste « atténué ».

**Inventaire d'axiomes du palier 7 bis (2026-11-06, `Print Assumptions`)** : `asm_nwrites_sound` et `mk_mod_sound` dépendent de `functional_extensionality_dep` seul (pas de `eq_rect_eq` : pas de genres dans les écritures natives) ; `asm_writes_sound` : `functional_extensionality_dep` et `eq_rect_eq`. Garde et appels : instances de `mk_mod_sound`, sans théorème séparé.

**Palier 8 (2026-11-06)** : `proofs/fid/FidModAll.v` (ajouté à la liste de `scripts/fid-gen.sh`, après `FidMod`) regroupe en un seul théorème ce que les paliers 7 et 7 bis démontraient séparément. **`asm_rule_sound`** : pour une règle (`Eff` de `FidSym.v`), le module structuré `rule_outs eff` — garde, écritures ordinaires fusionnées (`rev (merge_writes …)`), appels (condition, argument), écritures natives fusionnées (`rev (merge_nwrites …)`), dans l'ordre où `sv_rule` les déclare — est assemblé *en un seul programme de fils* (`mk_mod`, un `ws` partagé) ; si `mk_mod` réussit, `Hkind (e_writes eff)` et `fresh` sur les arbres des sorties tiennent, les sorties se découpent en `rg :: rw ++ (rc ++ rn)` et, tous lus dans le même programme évalué : (i) `rg` vaut la garde de la règle ; (ii) `rw` vérifie `ents_sem` (condition vraie ssi la condition d'une écriture de ce registre l'est, valeur alors celle d'une telle écriture) ; (iii) `rc` vérifie `calls_sem` (condition et argument de chaque appel valent leurs expressions) ; (iv) `rn` vérifie `ents_sem_n` (écriture, validité, charge). Les fusions sont donc traitées pour la règle entière, plus seulement par famille. Un exemple (`rule_triv_assembles`) montre que les hypothèses sont satisfiables (règle triviale). **Axiomes (`Print Assumptions asm_rule_sound`)** : `functional_extensionality_dep` et `eq_rect_eq` (celui-ci vient des genres des écritures ordinaires), aucun `Admitted`, aucun axiome nouveau ; `symA` et `AR` ne sont pas touchés (les preuves de FidAR ne sont pas invalidées). Compilation : `FidModAll` ≈ 2 s, base complète de `fid-gen.sh --coq-seul` ≈ 3,5 min (FidAR ≈ 170 s) sur la machine de développement. **Limites inchangées, à ne pas surestimer** : (1) c'est la structure du module, pas le texte engendré : `FidPrint2.v` imprime chaque expression avec son propre aplatissement, et le lien formel entre le texte de `sv_rule` et `rule_outs` (l'afficheur) n'est pas établi ; (2) `fresh` (aucun nom d'entrée ne commence par `#`) et `Hkind` sont des hypothèses, non démontrées pour les 24 règles ; (3) le lien entre `Eff` et la règle de Kami elle-même (l'évaluateur `symA`, paramétricité du PHOAS) reste ouvert (voir ci-dessus) ; (4) restent hors preuve la sémantique SystemVerilog, `bsc`, Yosys, le repli de `execNm` et les cas que `tosv` ne traduit pas. T3 reste « atténué ».

**Palier 9 (2026-11-07)** : `proofs/fid/FidFresh.v` et `FidFreshAll.v` (ajoutés à `scripts/fid-gen.sh` avant `FidExtract`) remplacent les hypothèses `Hkind` et `fresh` de `asm_rule_sound` par un contrôle booléen. `fresh_b` / `hkind_b` (avec `kind_eqb` sur `decKind`) sont démontrés corrects (`fresh_b_sound`, `hkind_b_sound`) ; `rule_ok r` contrôle `Hkind (e_writes (symRule r))` et, quand `tosv` traduit les sorties, `fresh` sur leurs arbres (`rule_ok_hyps`). **`FidFreshAll.asm_rule_sound_checked`** : sous l'hypothèse `forallb rule_ok (getRules flat) = true`, `asm_rule_sound` s'applique à toute règle du processeur aplati sans autre hypothèse que le succès de `mk_mod`. Axiomes (`Print Assumptions`) : ceux du palier 8 (`functional_extensionality_dep`, `eq_rect_eq`, et les trois constantes de registres natifs `natSome`/`natPayload`/`natIsSome` de `FidSym.v`), rien de nouveau. **Où le contrôle est exécuté** : pas dans le noyau de Rocq. `vm_compute` de `symRule` sur les vraies règles reste bloqué (transports d'égalité sur des preuves opaques comme `KamiProc.width_inst_valid`) ; la tentative a dépassé 12 Go. Le contrôle tourne donc sur le code OCaml extrait (`chk_rules` de `FidExtract.v`, `FID_CHECK=1 ./fid_gen.exe`, comme pour les références) : **24 règles, 23 traduites par `tosv`, 0 échec** ; `execNm` n'est pas traduite (opérateurs `Mul`/`Div`/`Rem` coupés), `mk_mod` y échoue et `asm_rule_sound` ne s'y applique pas. **Limites, à ne pas surestimer** : (1) la valeur de `forallb rule_ok (getRules flat)` est établie par l'exécution du code extrait, pas par la preuve : l'extraction d'OCaml entre dans la base de confiance pour ce point ; (2) les hypothèses « afficheur », lien `Eff` ↔ règle de Kami (`symA`), sémantique SystemVerilog, `bsc`, Yosys et repli de `execNm` sont inchangées. T3 reste « atténué ». Piège : énoncer les théorèmes avec `forallb rule_ok (getRules flat) = true` tel quel ; une constante intermédiaire (`Definition all_rules_ok`) fait évaluer les règles au noyau pour la comparer à sa définition, et la compilation ne se termine pas (2 h 30 constatées).

**Palier 10 (2026-11-07)** : `execNm` n'est plus hors de l'assemblage Coq. `FidSVTree.tosv_g mf` traduit aussi `Mul`, `Div` et `Rem` quand `mf = true` (nouveaux nœuds `VMul`, `VUdiv`, `VUmod`, `VSquot`, `VSrem` ; `FidSV.v` : `sv_mul`, `sv_udiv` (division par 0 = −1), `sv_umod`, `sv_squot`, `sv_srem`, chacun démontré égal à l'opérateur de Kami correspondant) ; `tosv_sound` est démontré pour les deux valeurs de `mf`, `mk_mod` (`FidMod.v`) utilise `tosv_g true`, l'afficheur garde `tosv = tosv_g false`. Les références SystemVerilog sont donc inchangées (24 fichiers identiques octet pour octet à ceux d'avant) et `Mul`/`Div`/`Rem` y restent coupés en entrées libres (le solveur ne compare pas deux diviseurs de structures différentes). `FidFresh.rule_full` ajoute à `rule_ok` que `mk_mod` réussit ; **`FidFreshAll.asm_rule_complete`**, sous `forallb rule_full (getRules flat) = true` (écrit tel quel) : pour chacune des 24 règles, `mk_mod` réussit et la conclusion de `asm_rule_sound` tient. Axiomes (`Print Assumptions`) : ceux du palier 9, rien de nouveau. Contrôle exécuté sur l'OCaml extrait : **24 règles, 24 traduites, 0 échec** ; `scripts/fid-gen.sh --controle` échoue désormais si une règle n'est pas traduite. **Limites, à ne pas surestimer** : (1) la structure de `execNm` ainsi assemblée contient les vrais `Mul`/`Div`/`Rem`, alors que le texte engendré les coupe : le lien entre les deux est celui de l'afficheur, hors preuve ; l'égalité des branches M de `mkTop.v` à l'ISA est démontrée à part (`scripts/formal-m.sh`) ; (2) la valeur du contrôle vient de l'exécution du code extrait (l'extraction d'OCaml entre dans la base de confiance pour ce point) ; (3) restent hors preuve l'afficheur du texte, la sémantique SystemVerilog, `bsc` et Yosys, qui sont des outils externes non vérifiés : T3 ne peut pas devenir « fermé » sans les vérifier. T3 reste « atténué ».

**Palier 11 (2026-11-07) — correction d'un défaut d'énoncé des paliers 7 à 10** : en cherchant à composer l'assemblage avec la sémantique des règles, on a constaté que l'hypothèse de cohérence de `tosv_sound`, `mk_mod_sound`, `asm_rule_sound`, `asm_rule_sound_checked` et `asm_rule_complete`, `forall k0 x, env x = encK k0 (rho k0 x)`, **force `env` à 0 partout** : `encK (Bit 0)` ne prend que la valeur 0 (`FidSVTree.henv_forces_zero`, sans axiome). Ces théorèmes étaient donc vrais mais ne disaient quelque chose que pour la valuation nulle ; les paliers 7 à 10 n'établissaient pas ce qu'on leur faisait dire. **Correction** : la cohérence n'est plus exigée qu'aux noms d'une table de genres `kd` (`forall x k0, kd x = Some k0 -> env x = encK k0 (rho k0 x)`), satisfaisable pour toute valuation (`henv_kd_sat`) ; `tosv_g` prend la table et refuse (`None`) une variable dont le genre ne concorde pas ; `FidFresh.kd_rule` la construit pour chaque règle (registres de `decl`, natifs `rvv_`/`rvd_`, retours d'appels d'après `e_calls`, `nd0` booléen) et le contrôle exécuté sur l'OCaml extrait la valide : **24 règles, 24 traduites, 0 échec**, donc chaque nom de chaque règle a un genre unique, celui de la table. Les théorèmes d'assemblage (`mk_mod_sound`, `asm_rule_sound`, `asm_rule_sound_checked`, `asm_rule_complete`) sont énoncés avec cette hypothèse. Axiomes : inchangés (`functional_extensionality_dep`, `eq_rect_eq`, `natSome`/`natPayload`/`natIsSome`) ; les références SystemVerilog sont inchangées (24 fichiers identiques). **Limites** : la valuation `rho` des théorèmes d'assemblage n'est pas encore celle de `rho_of`/`rho_ofN` des traces de Kami (`FidRho.v`, `FidGlueN.v`) ; la composition « trace de Kami ⇒ sorties du module » reste à énoncer, et c'est elle qui aurait révélé le défaut. T3 reste « atténué », avec cet écart d'énoncé désormais corrigé.

**Palier 12 (2026-11-07) — composition « trace de Kami ⇒ sorties du module »** : `proofs/fid/FidCompose.v` (dans `scripts/fid-gen.sh` après `FidFreshAll`) compose les deux moitiés démontrées jusqu'ici, `FidGlue.rule_conv` (une trace `SemAction` de la règle concrète a les effets de l'évaluateur symbolique sous `rho_of oldRegs calls`) et `FidModAll.asm_rule_sound` (le module assemblé calcule ces effets). **`rule_fidelity`** : pour une règle `nm` dont `ARrule` et `NoNDrule` sont démontrées, sous `forallb rule_full (getRules flat) = true` (écrit tel quel), pour toute trace `SemAction` de la règle, il existe un environnement `env` (cohérent avec la valuation aux noms de la table de genres) et des sorties du module assemblé (`mk_mod` réussit) telles que **la sortie de garde vaut 1** et que, **pour chaque registre fusionné, la sortie de condition vaut 1 ssi la trace écrit ce registre, la sortie de valeur étant alors la valeur (codée) écrite par la trace** (`ents_upd`). Les hypothèses sont satisfaites pour 16 règles (`fidelity_<règle>` : `execBypass`, `pgmInitRq`, `pgmInitRqEnd`, `wrongEpoch`, `decodeLd`, `decodeSt`, `decodeNm`, `modifyPc`, `execNm`, `reqLd`, `reqSt`, `repSt`, `repLdZ`, `repLd`, `reqStF`, `reqLdF`). Le lemme `rl_eq` établit que la liste littérale `rl` de `FidAR` est `getRules flat` (axiome `eq_rect_eq`). Axiomes : ceux du palier 9, rien de nouveau. **Limites, à ne pas surestimer** : (1) garde et écritures ordinaires seulement : les appels (condition et argument) et les écritures natives ne sont pas encore composés ; (2) 16 règles sur 24 : `irqSample` (oracle du timer, `ReadNondet`), les cinq règles à registre natif et les deux retraits `wbNm`/`wbNmZ` (preuves `AR` lourdes, hors `fid-gen.sh`) ne sont pas instanciées ; (3) restent hors preuve l'afficheur du texte, la sémantique SystemVerilog, `bsc` et Yosys, et le contrôle `rule_full` vient de l'exécution du code extrait. T3 reste « atténué ».

**Palier 13 (2026-11-07) — les appels dans la composition** : `FidCompose.rule_fidelity` conclut aussi `calls_trace` : pour toute méthode, la trace appelle la méthode ssi une sortie de condition d'appel du module assemblé vaut 1 pour cette méthode (`call_pairs`, `enC_fst`, `call_pairs_sem`, `calls_trace_of`, d'après `rule_conv` et `calls_sem`). Les arguments des appels ne sont pas comparés à ceux de la trace (`rule_conv` ne les donne pas). Mêmes 16 règles, mêmes axiomes. Reste à composer : les écritures natives, `irqSample`, `wbNm`/`wbNmZ`, les arguments d'appels. T3 reste « atténué ».
