# T14 — progrès du pipeline Kami : toute trace se prolonge en une trace qui écrit `n` caractères (cadrage, 2026-10-25)

**Point de départ.** C6 (`KHwOut.hw_output`) : toute trace du processeur pipeliné `p4mm` depuis la mise sous tension est reliée au journal `outlog j` d'une machine de spécification (préfixe du message, rien d'autre). C7 (`KLive.system_output_live`, `KHwLive.hw_output_live`) : depuis tout point d'une trace, toute exécution de la *spécification* écrit encore autant de caractères qu'on veut. Il manque le dernier pas : que le *processeur* exécute effectivement des instructions. C'est l'écart **T14** de [tcb.md](tcb.md) (ouvert le 2026-10-25 avec C7).

## 1. L'énoncé visé

Sur les traces de `p4mm` (étiquettes `LabelT` de Kami ; `Behavior p4mm o t` : état `o` atteint depuis la mise sous tension avec la suite d'étiquettes `t`) :

```
Theorem p4mm_output_progress :
  forall n (o : RegsT) (t : list LabelT), Behavior p4mm o t ->
    exists o' t', Multistep p4mm o o' t' /\
      exists t2 j, KamiLabelSeqR (t' ++ t) t2 /\ traces_related t2 (outlog j) /\ (n <= j)%nat.
```

Toute trace **se prolonge** (il existe une suite de pas de Kami) en une trace dont les événements MMIO sont les `j ≥ n` premiers caractères du message. C'est la seule forme vraie : la forme « toute trace assez longue a écrit `n` caractères » est **fausse**, voir §2.1. Avec C7, l'énoncé se réduit à un progrès d'un pas : si depuis tout état atteint le processeur peut toujours retirer l'instruction suivante (au sens de la spécification), alors `hw_output_live` donne le reste (§4, palier T14.5).

Ce que l'énoncé ne dit pas, et que rien ne dira : il parle des traces de la *sémantique de Kami*. Le matériel réel ajoute l'extraction Bluespec/Verilog (T3), la mémoire et les périphériques écrits à la main (`system.v`, T6), l'horloge (T10). En particulier, l'ordonnanceur engendré par `bsc` tire à chaque cycle toute règle activable : dans le silicium, le « pas vide » de Kami n'existe pas, ce qui est précisément ce que T14 ne peut pas formaliser (voir §2.1).

## 2. Pourquoi ce n'est pas un corollaire de l'existant

### 2.1 La sémantique de Kami admet un pas vide à tout état

`Step m o u l` est un ensemble de sous-pas (`Substep` : `EmptyRule`, `EmptyMeth`, `SingleRule`, `SingleMeth`) combinables ; l'ensemble vide est toujours admis, avec l'étiquette vide. Donc, de tout état, `Multistep` peut enchaîner autant de pas vides qu'on veut : une trace de longueur arbitraire sans aucune progression est une trace légale de `p4mm`. Aucune équité n'est imposée. Une vivacité inconditionnelle (« après `N` pas, `n` caractères ») est fausse ; seule la forme « se prolonge » (§1) peut être vraie.

### 2.2 Les étiquettes ne montrent ni les retraits ni les règles

Une étiquette porte `annot : option (option string)` (une règle a tiré ou non ; son nom n'est **pas** comparé par `equivalentLabelSeq`, qui ne regarde que `Some`/`None`), les méthodes définies et les méthodes appelées. Dans `p4mm`, seuls les appels `mmioExec` (événements MMIO) sont visibles de l'extérieur : un retrait d'instruction ALU, un pas d'`irqSample` (échantillonnage du fil de timer, règle `Nondet`), un pas interne de FIFO ou un pas vide avec règle fictive sont **indistinguables** dans la trace. Conséquence : « le nombre d'instructions exécutées par une trace » n'est pas défini ; une trace de `proc` (la spécification Kami à un étage) de `N` étiquettes silencieuses peut être `N` instructions ou `N` échantillonnages du timer. C'est pourquoi `hw_output` et `hw_output_live` quantifient existentiellement la machine reliée, et pourquoi T14 doit s'énoncer sur les événements MMIO (les caractères), pas sur les instructions.

### 2.3 Le raffinement est une inclusion de traces ; la relation d'états est interne

`KamiProc.proc_correct : p4mm <<== proc` (`traceRefines` : à toute trace de `p4mm` correspond une trace équivalente de `proc`), puis `KamiPrivEnd.p4mm_priv_sound` applique T-priv à la trace de `proc`. Une inclusion de traces ne dit rien des prolongements : un module qui s'arrête a *moins* de traces et raffine tout aussi bien. La preuve de `p4mm_correct` (Kami, `ProcMemCorrect.v`, `ProcFDCorrect.v`, `ProcThreeStDec.v`, `ProcDecSC.v`) passe par des simulations avec fonctions d'états `theta` et correspondances de règles, mais ces objets vivent à l'intérieur des preuves (sections de Kami) ; rien n'exporte une relation « état de `p4mm` ↔ état de `proc` ↔ machine riscv-coq ». Or le progrès est une propriété **en avant** : depuis cet état-ci, voici une suite de pas qui retire l'instruction suivante. Il faut donc une relation d'états explicite, avec ses invariants.

### 2.4 Ce que le pipeline contient

`p4mm = (p4st ++ iom) ++ mm` (`Kami/Ex/ProcMemCorrect.v`) :
- `p4st` (`ProcFourStDec.v`) = `fetchDecode` (`fetchICacheDecode` : `pgmInit*`, `modifyPc`, `instFetch` avec **`Nondet npc`** — la prédiction de branchement est non déterministe au niveau Kami, le BTB est l'implémentation —, `decodeLd/St/Nm` avec recherche dans le tableau de bord) `++ regFile ++ scoreBoard ++ fifo d2e ++ fifoF w2d ++ executer (execNm, execBypass) ++ epoch ++ fifo e2w ++ wb` (`wrongEpoch`, `reqLd/St`, `reqLdF/StF`, `repLd`, `repLdZ`, `repSt`, `wbNm`, `wbNmZ`, `irqSample`).
- `iom` (`MemAsync.v`) : mémoire asynchrone (files de requêtes et de réponses) ; `mm` (`SC.v`) : méthode `memOp`, appel externe `mmioExec` pour les adresses MMIO.

Les étages communiquent par FIFO ; les instructions de mauvais chemin (époque périmée) sont écartées par `wrongEpoch` et le pc corrigé par `modifyPc` (file `w2d`) ; le tableau de bord bloque `decode*` tant qu'un registre source est en attente d'écriture. L'argument de progrès classique est : **l'instruction la plus ancienne du pipeline peut toujours avancer** (son étage suivant n'attend qu'elle : la FIFO d'aval a de la place ou se vide par le retrait, la mémoire répond, aucun verrou circulaire), et les instructions de mauvais chemin se vident en un nombre borné de pas. Chaque étape de cet argument est un lemme de construction d'un `Step` de Kami dans un état symbolique (guards des règles : FIFO non vide / non pleine, tableau de bord, époque), ce qui demande les invariants d'états atteignables (ceux de `ProcThreeStInv.v`, 930 lignes, et `ProcFDInv.v` existent pour le raffinement et décrivent ces états).

### 2.5 Ce qui existe comme points d'appui

- Invariants d'états atteignables : `ProcThreeStInv.v`, `ProcFDInv.v`, `SCMMInv.v` (`scmm_inv_ok`, utilisé par T-priv).
- T-priv par pas : `KamiRiscvStep.kamiStep_priv_sound` (un pas de `proc` = zéro ou un pas `run1`) ; `KamiPrivEnd.prelated`/`pkstep1_sound` l'étend à une relation état ↔ machine pour `proc`.
- Construction de pas : les tactiques de Kami (`kinv_constr`, `kinv_magic_with`, `SemFacts`) servent à *construire* des `SemAction`/`Step` dans les preuves de raffinement (côté spécification) ; composition de pas de modules (`ConcatMod`, `hide`, `wellHidden`, `CanCombineLabel`) dans `Kami/ModularFacts.v`.
- C7 : `KHwLive.hinvO_live` fait tout le travail côté spécification ; il ne reste que le progrès matériel.

## 3. Mesure (T14.1, fait le 2026-10-25)

Ce que la simulation peut dire : sur la démo réelle (image de `main`, Verilog `generated-iaddr12`, Verilator), le banc `verif/demo/tb_retire.v` compte les retraits d'instruction (règles `wbNm`, `wbNmZ`, `repLd`, `repLdZ`, `repSt` du troisième étage ; `wrongEpoch` compte à part) et le plus grand nombre de cycles consécutifs sans retrait après le premier. Résultat : voir §3.1. Ce n'est pas une preuve : c'est une borne observée sur une exécution, qui chiffre l'écart.

### 3.1 Résultats

Démo de `main` (image de C4c, Verilog `generated-iaddr12` de C4b, `system.v` corrigé par `fix-system-ram.py`, banc `verif/demo/tb_retire.v`, Verilator) :

| Cycles | Caractères | Retraits | Premier retrait | Plus long intervalle sans retrait (après le premier) | Mauvais chemin écartés | Plus long intervalle entre deux caractères |
|---|---|---|---|---|---|---|
| 3 000 000 | 703 | 825 313 | cycle 4 105 | **8 cycles** (au cycle 4 401) | 9 925 | 7 544 cycles |
| 10 000 000 | 2 347 | 2 753 668 | cycle 4 105 | **8 cycles** (au cycle 4 401) | 33 106 | 7 544 cycles |

Lecture : le pipeline retire en moyenne une instruction tous les 3,6 cycles ; une fois le programme chargé (`pgmInit`, 4 105 cycles), il ne reste jamais plus de 8 cycles sans retrait, sur dix millions de cycles, et la borne est atteinte dès le début puis plus jamais dépassée (le même intervalle maximal aux deux longueurs). Les 7 544 cycles entre deux caractères sont le temps du tour complet producteur → noyau → consommateur → noyau (≈ 2 000 instructions), pas une attente du matériel. Ce sont des mesures d'une exécution déterministe (une seule image, aucune entrée) : elles ne couvrent ni d'autres programmes ni une preuve.

## 4. Plan et durées

| Palier | Contenu | Durée estimée | Risque |
|---|---|---|---|
| **T14.1** | Mesure en simulation (banc instrumenté, §3) ; tcb : écart « atténué par mesure » | ½ journée | faible — **fait** |
| **T14.2** | Progrès de la spécification `proc` : de tout état atteignable de `proc`, une suite de pas (chargement compris) tire une règle `exec*`, reliée à un pas `run1` par les lemmes de cas de T-priv — **fait le 2026-10-25**, `KamiProgress.proc_progress`, §6 | 1 à 2 semaines (réel : 1 jour) | — |
| **T14.3** | Relation d'états `p4mm` ↔ `proc` exportée : rejouer les simulations de `p4st → p3st → pdec → pinst` et `iom ++ mm → mm` avec leurs `theta` et invariants comme **définitions** (pas seulement des preuves), et montrer qu'un pas de `p4mm` est un pas (ou un bégaiement) de `proc` sur les états reliés | 2 à 4 semaines | élevé : code de Kami non prévu pour être exporté ; `fetchICacheDecode` (BTB, cache d'instructions) ; files `iom` |
| **T14.4** | Progrès du pipeline : depuis tout état atteignable de `p4mm`, construction d'une suite de pas qui retire l'instruction la plus ancienne (vidange du mauvais chemin bornée, mémoire qui répond, tableau de bord libéré) et dont l'image par T14.3 est un pas `exec*` de `proc` | 2 à 4 semaines | élevé : construction explicite de `Step` composés (`ConcatMod`, `hide`), preuve de non-interblocage pour chaque cas d'état du pipeline |
| **T14.5** | Composition avec C7 : `p4mm_output_progress` par récurrence sur `runsTo XS s (…)` de `hinvO_live` (à chaque pas de la spécification, T14.4 fournit le prolongement matériel) ; docs, clone neuf | 2 à 3 jours | faible |

**Total : 6 à 10 semaines** de travail à temps plein, à risque élevé sur T14.3–T14.4 (c'est un sujet de recherche — vivacité d'un pipeline en Kami, cadre conçu pour la sûreté). Le résultat final resterait conditionné à T3 (extraction) et T6 (mémoire écrite à la main) pour valoir du silicium.

**Ordre et points d'arrêt.** T14.1 et T14.2 faits (§3, §6). T14.3 est le prochain palier : exporter des preuves de Kami une relation d'états `p4mm` ↔ `proc` (c'est le cœur du problème, §2.3) ; décision explicite requise avant de le lancer (plusieurs semaines, risque élevé).

**Alternatives écartées.** Vérification de vivacité par model checking sur le RTL ou la netlist : hors de portée (≈ 50 000 LUT ; C3 n'a pas obtenu d'équivalence, même bornée, sans hypothèses) ; RVFI + riscv-formal (évalué, non fait : il faudrait des signaux de retrait du pipeline Kami, voir `docs/j2-synthese-ecp5.md`) vérifierait la correction des retraits, pas leur existence.

## 5. Ce que change, et ne change pas, ce cadrage

Au cadrage, rien n'était prouvé de plus ; l'écart T14 est **énoncé** (§1), **expliqué** (§2) et **chiffré** (§3, §4). Le tableau de [tcb.md](tcb.md) porte la mesure de §3 comme atténuation. Le palier T14.2 (§6) est depuis démontré ; T14 reste ouvert au niveau du pipeline.

## 6. T14.2 fait (2026-10-25) : la spécification `proc` progresse toujours

`proofs/priv/KamiProgress.v` (installé dans `processor/` par `scripts/mk-priv-bridge.sh`, compilé par le `make` de bedrock2 ; `Print Assumptions` dans `scripts/kernel-build.sh`).

**Énoncé** (`KamiProgress.proc_progress`) :

```
forall km kt s, prelated (km, kt) s -> forall P, pstep s P ->
  exists km' kt' s', Multistep kamiProc km km' kt' /\ prelated (km', kt' ++ kt) s' /\ P s'
```

De tout état `km` de `proc` atteint depuis la mise sous tension et relié (`KamiPrivEnd.prelated`) à une machine `s` de la plateforme privilégiée, pour tout `P` tel que tout pas `run1` depuis `s` mène dans `P` (`pstep`, pour les deux valeurs du fil de timer), une suite finie de pas de `proc` mène à un état relié à une issue `s'` de ce pas, avec `P s'`. C'est exactement la forme « progrès » qui manquait à `pkstep1_sound` (qui ne disait rien de l'existence d'un pas).

**Comment.** Les pas de Kami sont construits explicitement dans un état symbolique :
- `step_of_rule` : un `Step` qui tire une seule règle, à partir de la sémantique de son corps (`SemAction`) — la liste des sous-pas est le singleton, l'étiquette `{| annot := Some (Some r); defs := ∅; calls := cs |}`, `wellHidden` par `getDefs proc = []`.
- `execLd_fires`, `execLdZ_fires`, `execSt_fires`, `execLdF_fires`, `execStF_fires`, `execNm_fires`, `execNmZ_fires` : pour chaque règle d'exécution du module inliné, le `SemAction` est déroulé mécaniquement (tactiques `ksteps` : lectures par `eassumption` sur les `find` du contexte, `Let_`, écritures, retour ; `kassert` : gardes évaluées par `evalEq_true`/`evalNegEq_true` ; `kmemop` : l'appel `memOp` inliné, branche MMIO — appel externe `mmioExec`, réponse quelconque — ou branche RAM, la condition MMIO étant décidée **avant** le `eexists`, sinon les deux branches partagent les mêmes variables existentielles). Les gardes sont des hypothèses sur l'instruction au `pc` : type d'opération (`rv32GetOptype`, qui ne vaut que `opLd`, `opSt` ou `opNm` : `optype_cases`), destination nulle ou non, faute PMP (`rv32MemFault`) ou non.
- `exec_fires` : programme chargé (`pinit = true`), `scmm_inv`, `priv` et `mtip` présents ⇒ l'une des sept règles tire (partition complète des gardes).
- `mtip_reachable` : `mtip` existe, de type `Bool`, dans tout état atteignable — par un prédicat **syntaxique** `MtipSafe` sur les corps de règles (toute écriture de `"mtip"` est de type `Bool`), vérifié par calcul sur les dix règles, et transporté le long des pas (`mtipsafe_sem`, `step_zero`). Une inversion sémantique complète des règles (`kinv_action_dest`) a été essayée et abandonnée : elle sature la mémoire de WSL.
- `pgmInit_fires`, `pgmInitEnd_fires` : les deux règles de chargement (adresse non MMIO par `pgm_init_not_mmio`) ; `init_phase` : le chargement termine, par récurrence sur la mesure `initLeft = #(~pinitOfs)` (`unsigned_wnot`, `wnot_not_zero_wplusone`), chaque pas étant un bégaiement de la machine reliée (lemmes de cas `kamiStep_priv_case_pgmInit`/`End`).
- `proc_exec_progress` : le pas construit est un pas `run1` — par les lemmes de cas de T-priv (`kamiStep_priv_case_execLd_D`, …, `_execNm`, `_execNmZ`), dont la forme (prémisse `Step` avec l'étiquette de la règle, conclusion `states_related` + `post`) se prête directement à cet usage ; `proc_progress` assemble (un pas, ou le chargement puis un pas).

**Axiomes** (`Print Assumptions`) : `exec_fires`, `init_phase`, `proc_exec_progress`, `proc_progress` : `functional_extensionality_dep`, `eq_rect_eq` — ceux de T-priv, aucun nouveau.

**Vérifié depuis un clone neuf** (`~/risc-v-fresh12`, commit `fe751c2`) : `scripts/mk-priv-bridge.sh` installe `KamiProgress.v` dans `processor/`, `make` incrémental du dossier `processor` (rc=0), puis `scripts/kernel-build.sh` complet : 49 fichiers, 0 erreur, 72 min ; les quatre `Print Assumptions` ci-dessus confirmés. Fusionné dans `main`.

**Ce que ça dit, et ne dit pas.** La spécification Kami du processeur ne bloque jamais : ni le `Nondet` du fil de timer, ni les accès MMIO (réponse quelconque), ni un trou du décodeur (toute instruction a un type d'opération) ; le chargement du programme termine. C'est le palier T14.2 du plan (§4), et la première preuve de vivacité en Kami de ce développement. Ce n'est **pas** le pipeline `p4mm` : `p4mm ⊑ proc` est une inclusion de traces, le progrès de `proc` ne se transporte pas à `p4mm` (§2.3). T14.3 (relation d'états `p4mm` ↔ `proc`) et T14.4 (progrès du pipeline) restent entiers.

**Coût réel** : une journée (estimation : 1 à 2 semaines) — les lemmes de cas de T-priv existaient déjà dans la bonne forme, et la construction de pas s'est révélée mécanique. Pièges rencontrés : `[]` et `]]` sont des mots-clés (écrire `[ ]`, `] ]`) ; `simpl` déplie `M.union` (préférer `change`) ; les arguments de tactique Ltac se passent avec `ltac:( )` ; `Some (existT …) = Some (existT …)` se casse par `Some_inv` puis `inj_pair2` (axiome `eq_rect_eq`, déjà présent) ; `induction` sur un `Multistep` dont le premier état n'est pas une variable perd l'information (`remember`).
