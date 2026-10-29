# Audit d'écarts (J1, lecture du code)

**Français** · [English](gap-analysis.en.md)

Question : pour chaque fonctionnalité dont un micronoyau a besoin, que couvrent déjà la spec ISA (riscv-coq) et le processeur (Kami `p4mm`) ?

**Méthode et limites.** Lecture du code source seule, faite le 2026-10-09 sans rien compiler ni exécuter (WSL non installé). Versions lues : bedrock2 `f3d6551`, dont `deps/riscv-coq` `45dc8df` et `deps/kami` `9217329` (les commits épinglés dans `env/versions.env`). Les références `fichier:ligne` valent pour ces commits ; chemins relatifs à `deps/bedrock2/`, `RC` = `deps/riscv-coq/src/riscv`, `K` = `deps/kami/Kami/Ex`. Ce qui n'a **pas** été lu est listé en fin de document : une case « Non » veut dire « absent là où j'ai cherché », pas « prouvé absent partout ».

## Matrice

| Fonctionnalité | riscv-coq (spec) | Kami `p4mm` (matériel) | Requise par le noyau | Travail restant |
|---|---|---|---|---|
| RV32I de base | **Oui** : `RC/Spec/ExecuteI.v` (272 l.) | **Oui, avec réserves** : LUI, AUIPC, JAL, JALR, branches, loads/stores, OP-IMM, OP (`K/IsaRv32.v:371-443, 481-514`). Preuve de raffinement contre `iset := RV32I` (`processor/src/processor/KamiRiscvStep.v:462`) | oui | FENCE/ECALL/EBREAK sont cités dans le commentaire d'en-tête (`IsaRv32.v:106-107`) mais aucun code ne les traite |
| Extension M (mul/div) | **Oui** : `RC/Spec/ExecuteM.v` (103 l.), `supportsM` (`RC/Spec/Decode.v:427`) | **Oui depuis le 2026-10-14** (J3a, [j3a-extension-m.md](j3a-extension-m.md)) : `rv32DoExec` traite `funct7 = 1`, preuve de raffinement contre `RV32IM`. Avant : **Non** : constantes `funct7_MUL…` définies et jamais utilisées ; `K/Multiplier32.v` et `K/Divider32.v` existent mais aucun autre fichier ne les référence | **oui** : le backend RISC-V de CompCert 3.18 émet `mulw/divw/remw…` (`riscV/Asm.v:161-166`) | **Fait** (fréquence 5,9 MHz, voir j3a) |
| Extension A (atomiques) | Écrite (`ExecuteA.v`, 165 l.) mais **désactivée** : `Execute.v:22` lève « instruction illégale » | Non | non (monocœur) | Aucun |
| Zicsr (CSR) | **Oui** : les 6 instructions + contrôle de permission (`ExecuteCSR.v:37-88`), CSR M/S/U (`CSR.v`, `CSRGetSet.v`) | **Non** : `funct3_CSRR*` définis, jamais utilisés | oui | Matériel + preuve ; côté spec, choisir quels CSR on garde |
| `ecall` / `ebreak` | **Oui** : code 8/9/11 selon le mode, 3 pour ebreak (`ExecuteCSR.v:89-96`) | **Non** | oui (appels système) | Matériel + preuve |
| Entrée de trap (`mtvec`, `mepc`, `mcause`, `mtval`) | **Partiel** : `raiseExceptionWithInfo` (`RC/Spec/Machine.v:112-123`), voir « Écarts de fidélité » | **Non** | oui | Corriger la spec, puis matériel + preuve |
| `mret` | **Oui** : `ExecuteCSR.v:97-113` (exige le mode M, restaure MPP/MPIE/MIE/MEPC) | **Non** | oui | Matériel + preuve |
| Instruction illégale / accès mal aligné | Illégale : **oui** (`Execute.v:20`, code 2 + info). Mal aligné : **fonction présente mais inactive** (`Machine.v:130-134` ; l'instance par défaut ne vérifie rien, `Machine.v:136-141`) | **Non** : un opcode inconnu donne la valeur par défaut `rv32_undefined`, pas une exception (`IsaRv32.v:368-369`) | oui | Décider du comportement voulu, l'implémenter des deux côtés |
| Interruption timer (`mtime`/`mtimecmp`) | **Non modélisée** : les champs CSR `MIE/MIP/MTIE/MTIP` existent (`CSRField.v`) mais `run1` (`RC/Platform/Run.v`) ne teste jamais d'interruption en attente ; aucune occurrence de `mtimecmp` ; `getCSR_Time/Cycle/InstRet` lèvent une exception (`Machine.v:143-146`) | **Non** | oui (préemption) | Spec : ajouter le test d'interruption à `run1` + timer MMIO ; matériel + preuve |
| Modes M/U | **Spécifiés mais jamais instanciés** : type `PrivMode` (`Machine.v:11`), `getPrivMode/setPrivMode`. Les plateformes lues les neutralisent : `Minimal.v:100-101` échoue, `MinimalCSRs.v` renvoie toujours `Machine` et n'accepte que `Machine` en écriture | **Non** | oui | Plateforme avec vrai mode U + matériel + preuve |
| PMP | **Absent** : aucun CSR `pmp*`, `VirtualMemory.v` fait 3 lignes. Point d'accroche naturel : `translate` (`Machine.v:78-86`) | **Non** | oui (isolation) | Tout : CSR, vérification d'accès, preuve |
| `fence` / `fence.i` | `fence.i` = no-op (`ExecuteI.v:246`) ; `fence` appelle la primitive `fence` (`ExecuteI.v:245`), que `Minimal.v:102` et `MinimalCSRs.v` font échouer | Non traité | selon le modèle mémoire (sans cache ni multicœur : un no-op spécifié suffit) | Spécifier le comportement retenu |
| Précision des exceptions dans le pipeline | – | **Sans objet aujourd'hui** : le cœur n'a aucune exception. `p4mm` est un pipeline à 4 étages avec BTB (`processor/src/processor/KamiProc.v:276-289`) prouvé contre `scmm` (`K/ProcMemCorrect.v:208`) | oui | Le point le plus coûteux, voir go/no-go |
| Port RVFI pour riscv-formal | – | **Non** : aucune occurrence de `rvfi` dans bedrock2 et ses sous-modules | oui (T3) | Écrire le port RVFI sur le Verilog généré |

## Écarts de fidélité de la spec riscv-coq

Lus dans `RC/Spec/Machine.v:112-123` (`raiseExceptionWithInfo`, dont le commentaire dit que la spec « ne supporte que le mode machine et aucune interruption ») :

1. `MPP` est toujours forcé à `Machine`, jamais au mode courant : une exception levée depuis le mode U ne se souvient pas qu'elle venait de U.
2. `MPIE` est mis à 0 au lieu de recevoir l'ancienne valeur de `MIE`, et `MIE` n'est pas effacé.
3. Le paramètre `isInterrupt` est ignoré : le bit d'interruption de `mcause` n'est jamais positionné.
4. Le saut se fait à `MTVecBase * 4` : le champ `MTVecMode` n'est pas consulté (pas de mode vectoriel).
5. `translate_with_alignment_check` (`Machine.v:130-134`) lève toujours le code 4 (chargement mal aligné), quel que soit le type d'accès.

Conséquence : pour avoir des processus en mode U, la spec doit être **corrigée** avant d'ajouter du matériel, et ces corrections touchent un fichier dont dépend toute la preuve du compilateur bedrock2. C'est du travail de spec et de preuve, pas seulement du matériel.

## Énoncé de bout en bout, paraphrasé

`end2end_lightbulb` (`end2end/src/end2end/End2EndLightbulb.v:170-175`) :

> Pour toute mémoire initiale `mem0` qui contient, à l'adresse 0, les octets du programme « ampoule » compilé, et pour toute exécution `t` (`Behavior`) du processeur Kami à 4 étages `p4mm` démarrant avec `mem0`, il existe une trace abstraite `t'` d'événements MMIO (nom, adresse, valeur) telle que `t` correspond à `t'` (`KamiLabelSeqR`) et que `t'` est un préfixe (au sens temporel) d'une trace de `goodHlTrace`, la spécification de haut niveau du protocole de l'ampoule.

Ce que cela garantit : les seules observations du monde extérieur, les accès MMIO, restent dans la spec, **pour toute exécution** du processeur. Ce que cela ne dit pas : rien sur l'ISA au-delà de RV32I, rien sur les interruptions, les exceptions ou les modes, qui n'existent pas dans ce modèle. Le noyau et la préemption sont donc entièrement hors de ce théorème.

## Go/no-go J3 : avis (provisoire du 2026-10-09, mis à jour le 2026-10-13)

**À confirmer en J1 par un build et la lecture de `ProcThreeStage.v` et des invariants.** Ce qui est établi par la lecture :

- Le cœur Kami n'a **aucun** mécanisme d'exception, de CSR ni de privilège ; tout est à écrire.
- La preuve `KamiRiscvStep.v` (3549 lignes) relie le cœur à `run1 RV32I` sur une machine sans exception. Toute exception change la spec `scmm` dont `p4mm` doit rester un raffinement, donc chaque preuve de raffinement du pipeline serait à reprendre.
- Côté spec, l'essentiel des instructions existe déjà (Zicsr, `ecall`, `mret`, modes) ; le travail est de corriger la fidélité de l'entrée de trap et d'ajouter interruptions et PMP.

Hypothèse de travail, non tranchée : le repli (**cœur sans pipeline pour la partie privilégiée**) est probablement moins risqué que des exceptions précises dans le pipeline à 4 étages avec BTB, parce qu'il évite de reprendre les preuves de raffinement des étages. Il reste à vérifier que le cœur monocycle `scmm` se synthétise tel quel et que l'on peut l'étendre sans toucher à `p4mm`.

### Mise à jour du 2026-10-13 : ce que la lecture du pipeline change

Lus ce jour (toujours **sans** les compiler ni les modifier) : `K/ProcThreeStage.v` en entier, `K/ProcMemCorrect.v:120-221`, `processor/src/processor/KamiProc.v:221-303`, les en-têtes de `K/SC.v`, `K/ProcDec.v`, `K/IsaRv32.v`. Références relatives à `deps/bedrock2/deps/kami/Kami/Ex/` (`K/`).

1. **La chaîne de raffinement est paramétrique.** `p4mm <<== scmm` se démontre par `p4st ⊑ p3st ⊑ pdec ⊑ pinst` (`ProcMemCorrect.v:179-195`), le tout **génériquement** en trois enregistrements abstraits `AbsFetch`, `AbsDec`, `AbsExec` (`SC.v:24-124`). Seule la dernière marche, `scmm` ⊑ riscv-coq, est propre à RV32I (`KamiRiscvStep.v`, 3 812 lignes). Conséquence directe : **tout ajout qui reste dans les trois classes d'instructions existantes (chargement, rangement, calcul « Nm ») ne touche pas aux preuves du pipeline**, seulement à `rv32DoExec` et à `KamiRiscvStep.v`. L'extension M (mul/div/rem sont des opérations de la syntaxe Kami elle-même, `Syntax.v:317-319`) tombe dans ce cas : travail circonscrit, à confirmer par un build.
2. **Un seul point de validation, dans l'ordre.** Dans `p3st` toutes les instructions s'engagent à l'étage d'écriture (`wb`, `ProcThreeStage.v:498-657`) : écriture du fichier de registres, requête mémoire, et `commitPc` (`:484-496`), qui compare le PC suivant calculé au PC prédit et, s'ils diffèrent, inverse l'époque et réinjecte le bon PC dans l'étage de lecture. Les instructions de la mauvaise voie sont jetées par la règle `wrongEpoch` (`:503-520`). Un trap précis a donc exactement la forme d'une mauvaise prédiction : au point de validation, l'instruction fautive ne s'engage pas, on redirige vers `mtvec` et on jette tout ce qui est en vol. **La structure du cœur est favorable aux exceptions précises ; ce qui coûtera cher est la preuve, pas la microarchitecture.**
3. **Ce qui manque pour un trap** : (a) un état CSR dans le cœur, alors que `getNextPc` ne reçoit que (fichier de registres, PC, instruction) (`NextPcT`, `SC.v:116`) ; (b) une quatrième classe d'instruction « système » (`opType` est sur 2 bits, une valeur est libre) qui sérialise le pipeline ; mais chaque niveau de la chaîne (`pinst`, `pdec`, `p3st`, `p4st`) énumère ses règles par classe (`SC.v:386-471`, `ProcDec.v:106-219`, `ProcThreeStage.v`), donc chaque raffinement et chaque invariant (`ProcThreeStInv.v`, 897 lignes) est à reprendre ; (c) l'extension de `scmm` et de `KamiRiscvStep.v` aux CSR et aux traps, après correction de la spec (écarts 1 à 5 ci-dessus).
4. **Autre contrainte découverte : la mémoire programme.** Le cœur ne lit pas ses instructions dans la RAM : au démarrage il copie `2^iaddrSize` mots dans un registre-vecteur `pgm` (`ProcThreeStage.v:283`, règles `pgmInit*`), puis ne lit plus que cette copie. Pas de code auto-modifiant, pas de chargement dynamique de programme après le démarrage, et un noyau plus ses processus doivent tenir dans l'image copiée (1 024 mots dans la démo ampoule). Pour plusieurs processus il faudra agrandir cette mémoire (bloc RAM : possible, voir `docs/j2-synthese-ecp5.md`) ou changer le mécanisme de chargement.
5. **Le prédicteur de branche est dans la spec comme un choix non déterministe** (`Nondet npc`, `ProcThreeStage.v:368, 398, 430`) : toute prédiction est correcte puisqu'elle est vérifiée au retrait. Le BTB de `p4mm` n'ajoute donc aucune obligation de preuve propre.

**Avis mis à jour (toujours à confirmer par un build) :**

- **Go pour J3a, extension M**, première étape sûre : circonscrite, utile (CompCert émet `mul/div/rem`), et elle exerce toute la boucle « modifier le cœur → recompiler les preuves → régénérer le Verilog → resynthétiser ». Point d'attention matériel : un diviseur combinatoire à 32 bits est grand et lent ; il faudra mesurer l'effet sur le chemin critique (35,88 MHz aujourd'hui pour 35 visés).
- **Zicsr + traps précis : go conditionnel.** Mon avis provisoire du 2026-10-09 (pencher vers le repli sans pipeline) est **affaibli** : la lecture montre que le pipeline accueille naturellement les redirections au point de validation. Le risque dominant devient le volume de preuve (quatrième classe d'instruction sur quatre niveaux de raffinement), pas la faisabilité. Décision à prendre après J3a, avec une estimation fondée sur le coût réel de J3a. Le repli reste disponible : un cœur `scmm` (monocycle) étendu aux traps ne demande pas de toucher aux preuves du pipeline, au prix d'une fréquence moindre.
- **PMP et mode U : inchangé**, après les traps.

## Non lu (à faire avant de conclure)

- `RC/Spec/ExecuteI.v` et `ExecuteM.v` en détail (seules les lignes `fence` ont été vues).
- `RC/Platform/MinimalMMIO.v` : quel comportement a la plateforme utilisée par le théorème bout en bout pour les CSR et le mode.
- `K/ProcThreeStage.v`, `ProcFourStDec.v`, `ProcFDCorrect.v`, les fichiers `*Inv.v` et `*Inl.v` : fonctionnement réel du pipeline (vidage sur mauvaise prédiction, ordre des étages).
- `processor/src/processor/KamiRiscvStep.v` au-delà des grep : forme exacte des invariants à étendre.
- `compiler/` : quelles instructions le compilateur bedrock2 émet réellement (le théorème bout en bout utilise `RV32I`, `End2EndPipeline.v:271`).
- Les builds : rien n'a été compilé, donc aucune des affirmations ci-dessus n'a été vérifiée par Rocq.
