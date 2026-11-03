# T3 : l'ordonnanceur de `bsc` vérifié sur le Verilog engendré

**Français** · [English](t3-ordonnanceur.en.md)

**Point de départ.** L'écart **T3** de [tcb.md](tcb.md) — l'extraction Kami → Bluespec → Verilog n'est pas prouvée — est atténué étage par étage par [t3-m-formel.md](t3-m-formel.md) : chaque règle du processeur engendré est confrontée à l'ISA, aux règles de Kami ou à la spécification privilégiée. Restait l'**ordonnanceur de `bsc`** : la sémantique de Kami exécute **une règle par pas** (`Kami/Semantics.v`, `CanCombineLabel` : deux étiquettes de règle ne se combinent jamais dans un même pas), tandis que `bsc` fait tirer **plusieurs règles le même cycle** (`modifyPc` avec `instFetchRs`, les règles de chargement initial avec les autres…) et promet que le cycle équivaut à leur exécution une à une, dans l'**ordre logique** de son ordonnancement (`bsc -show-schedule`, section « Logical execution order » de `mkTop.sched`), chaque règle lisant l'état laissé par les précédentes et ne tirant que si sa garde y tient. Cette promesse est celle du compilateur ; ce document la vérifie sur `mkTop.v` lui-même.

## 1. Ce qui est vérifié

Pour **tout état** du processeur engendré (les vingt-trois registres de `mkTop.v`, les deux files `FIFO2`, le registre de sortie de la mémoire d'instructions) et **toute entrée** d'un cycle (appels de méthode du système : retrait d'une requête, dépôt d'une réponse, `setMtip` ; mot lu dans la mémoire d'instructions) :

- (A) **gardes** : chaque règle que le matériel fait tirer a sa garde vraie dans l'état que lui présente l'exécution séquentielle, c'est-à-dire l'état laissé par les méthodes et par les règles tirées qui la précèdent dans l'ordre logique ;
- (B) **état suivant** : l'état produit par le cycle du matériel est celui qu'atteint l'exécution séquentielle des règles tirées, chacune seule, dans l'ordre logique (méthodes d'abord, `irqSample` — l'échantillonnage de `setMtip` — en dernier) ; les places d'une file `FIFO2` ne sont comparées que là où elles sont observables (la tête si la file n'est pas vide, la seconde place si elle est pleine : `FIFO2.v` écrit la donnée entrante dans la place inutilisée quand un dépôt et un retrait se croisent, ce qu'aucune lecture ne voit) ;
- (C) **mémoire d'instructions** : les appels au banc de registres de la BRAM (adresse lue, écriture) sont les mêmes, au plus un de chaque par cycle ;
- (D) les **opérandes** des opérateurs `*`, `/`, `%` de l'extension M sont les mêmes dans le matériel et dans la copie séquentielle qui les emploie (`execNm`), ce qui rend sûr le partage de leurs résultats comme valeurs libres (§2).

Seule hypothèse : l'environnement n'appelle une méthode que si elle est prête — retrait d'une requête quand `rqs` n'est pas vide, dépôt d'une réponse quand `rss` n'est pas pleine —, ce que les gardes de Kami imposent et que `system.v` respecte ([t6-system-formel.md](t6-system-formel.md) §1.6). Prouvé par SymbiYosys (`scripts/formal-sched.sh`, tâche `sched_prove`, [à compléter]), contrôle borné de profondeur 1 sur un miter combinatoire : exhaustif. Contre-épreuve `sched_mut` : la requête d'instruction (`instFetchRq`) adresse la mémoire avec le pc écrit le même cycle par `modifyPc` ou `instFetchRs` (lecture après écriture, l'ordre logique est violé) : [à compléter].

**État au 2026-11-03 (chantier en cours).** Le générateur et le miter sont écrits ; trois contre-exemples ont fixé les hypothèses ci-dessus ; la preuve elle-même n'est **pas conclue** : yices ne répond pas en plus de quarante minutes sur le miter aplati (`prep -flatten`, `opt -full`, 4 907 cellules), et ABC (`bmc3`) refuse un réseau combinatoire, même avec un registre factice. Pistes : découper (B) par registre ou par règle en tâches séparées, un autre solveur SMT (bitwuzla, boolector), ou chercher d'abord un contre-exemple réel par simulation aléatoire du miter.

## 2. Méthode

`scripts/formal-sched.py` transforme `mkTop.v`, sans le réécrire, en sa **fonction d'état suivant** `mkTop_ns.v` : les registres d'état deviennent des entrées, leurs `X$D_IN`/`X$EN` des sorties, le bloc d'horloge disparaît ; les décisions `WILL_FIRE_RL_r` sont **coupées** (sortie `WILL_FIRE_RL_r$o`, l'expression de `bsc` ; entrée `WILL_FIRE_RL_r$i`, ce que les consommateurs voient) ; les files `FIFO2` et la BRAM sont remplacées par leurs fonctions d'état suivant (`verif/formal/fifo2_ns.v`, `bram_ns.v`, état en ports ; le banc `RegFile` de la BRAM reste extérieur, ses ports deviennent ceux du module) ; les huit opérateurs arithmétiques de l'extension M sont coupés (entrée `NOM$cut`, opérandes en sorties). Le miter `sched_miter.v` instancie `mkTop_ns` vingt-cinq fois : le matériel **H**, bouclé sur ses propres décisions (`$i` ← `$o`), et une **chaîne** de vingt-quatre copies — les méthodes, puis une copie par règle dans l'ordre logique, forcée à n'exécuter que cette règle (`$i` = 1 pour elle, 0 pour les autres), appliquée si H a fait tirer la règle, sur l'état laissé par la copie précédente ; `mtip` est échantillonné en fin de chaîne (`irqSample`). Les registres à ports multiples de `bsc` (`proc_m3_pff_rv$port3__read`…) implémentent déjà l'ordre à l'intérieur d'un cycle : dans une copie forcée à une règle, ils se réduisent à la lecture du registre d'entrée.

Les sorties des opérateurs coupés sont des entrées libres **partagées** par H et toutes les copies : sans (D), ce partage serait une hypothèse ; avec (D), c'est la définition d'une fonction appliquée aux mêmes arguments.

## 3. Ce que cela dit, et ce que cela ne dit pas

Dit : sur ce processeur, un cycle de `bsc` est une suite de pas de Kami — les règles tirées, dans l'ordre logique, chacune sous sa garde — ; l'écart « plusieurs règles par cycle » de T3 est fermé pour le Verilog vérifié, l'ordre logique étant lu dans `mkTop.sched` (conservé dans `verif/formal/gen/mkTop.order`). Ne dit pas : (1) que chaque règle du Verilog est la règle Kami du même nom (la fidélité à `p4mm`, dernier reste de T3, atténuée règle par règle par t3-m-formel.md) ; (2) rien sur le temps réel ni sur le reset (`RST_N` supposé inactif : un cycle de reset remet tous les registres, sans règle) ; (3) l'ordre logique est celui que `bsc` a imprimé : la propriété vaut pour cet ordre, et c'est bien ce que Kami demande (une suite de pas, dans un ordre quelconque).

## 4. Reproduction

```
scripts/formal-sched.sh                      # GEN=<mkTop.v>, ORDER=<mkTop.sched ou verif/formal/gen/mkTop.order>, OUT=<dossier>
bsc -verilog -show-schedule -g mkTop -u Top.bsv ; scripts/formal-sched.py --order mkTop.sched > verif/formal/gen/mkTop.order
```

Outils : SymbiYosys et yices (`~/formal-tools/inst`). Après `scripts/regen-verilog.sh`, rafraîchir `verif/formal/gen/mkTop.order` depuis le `mkTop.sched` de `bsc -show-schedule` (le Verilog ne diffère que par la date de son en-tête). [à compléter : mesures, clone neuf]
