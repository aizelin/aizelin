# Un second noyau indépendant pour Rocq : étude de faisabilité (2026-11-10)

**Français** · [English](second-noyau.en.md)

Branche `second-kernel`. Question : peut-on faire accepter la pile de `KHw.hw_system` par un vérificateur qui ne partage pas le code du noyau de Rocq (T1), au lieu de `rocqchk` (second code de noyau, mais dérivé du même) ? Étude bornée : état de l'art relevé aux sources, inventaire de ce que la pile emploie, un essai réel sur MetaRocq. Sorties brutes : [trust-reduce/](trust-reduce/).

**Verdict : non en l'état.** MetaRocq 1.5.1 compile avec Rocq 9.2 et son vérificateur tourne, mais il rejette à tort, par une erreur d'univers, toute constante qui dépend d'un lemme de `Corelib` quantifié sur `Type` (`eq_trans`, `f_equal`, les listes), ce qui couvre pratiquement toute preuve de la pile ; il transforme les opérations Int63 en axiomes ; et sa conversion remplace la VM très lentement (20 000 : 2 min 40 s ; 100 000 : pas de verdict en 280 s), alors que la pile compte 685 `vm_compute`. Il reste « partiel » en ce sens que de petits termes calculatoires sont acceptés. Coût d'un second noyau complet : §5.

## 1. MetaRocq : ce qui existe, ce que c'est

Faits relevés (dépôt opam `rocq-prover/opam`, GitHub `MetaRocq/metarocq`, README) :

| Point | Fait |
|---|---|
| Version pour Rocq 9.2 | `rocq-metarocq` **1.5.1+9.2**, tag `v1.5.1-9.2` du 2026-06-16 ; `rocq-core` ≥ 9.2 et < 9.3, `rocq-stdlib` ≥ 9.1, `rocq-equations` ≥ 1.3.2, `coq-ext-lib` ≥ 0.12. Antérieures : 1.5.1-9.1 (2026-03-11), 1.4.1-9.1, 1.4-9.1. |
| Ce qui est prouvé | Métathéorie de PCUIC (affaiblissement, confluence, validité, réduction du sujet sans les cas `case`/`cofix`, canonicité) ; **cohérence de PCUIC sous l'hypothèse de normalisation forte** ; un vérificateur de types « sûr » (réduction, conversion, typage) **correct et complet par rapport à la spécification PCUIC, sous le même postulat de normalisation forte** ; traductions Template-Rocq ↔ PCUIC vérifiées ; érasure vérifiée. |
| Ce qui n'est pas prouvé | La normalisation forte de PCUIC (postulat) ; le greffon de citation (OCaml, lit l'environnement de Rocq) ; l'extraction du vérificateur vers OCaml (T1 reste, pour cette partie) ; le typage de Template-Rocq exclut l'η-expansion et le polymorphisme `template` (README). |
| Mode d'emploi | `MetaRocq SafeCheck c.` cite la constante `c` de la session Rocq en cours avec ses dépendances et fait tourner le vérificateur extrait : ce n'est pas un vérificateur de fichiers `.vo`. |

Ce qu'on gagnerait : l'indépendance vis-à-vis du code du noyau de Rocq (conversion, univers, garde, positivité réimplémentés et prouvés contre PCUIC). Ce qu'on garderait : OCaml, l'extraction du vérificateur, le greffon de citation, le postulat de normalisation forte, et le fait que Rocq a chargé les `.vo`.

## 2. Autres vérificateurs (état au 2026-11-10)

| Outil | État relevé | Limites |
|---|---|---|
| `rocqchk` (livré avec Rocq) | Accepte `KHw` ([rocqchk-KHw.txt](trust-reduce/rocqchk-KHw.txt)) | Même équipe, noyau dérivé |
| CoqInE → Dedukti | `Deducteam/coqine` : branche `rocq-9.0`, dernier commit 2025-07-23 (« ported to rocq with coq compatibility package ») ; README : manuel « outdated », développement centré sur le polymorphisme d'univers ; Lambdapi actif (poussé le 2026-11-05) | Aucune branche 9.1/9.2. **Non essayé ici** (greffon OCaml lié à une version de Rocq, Dedukti à installer) |
| Kravanenn (Rust, `ppedrot/kravanenn`) | Dernier push 2017-12-04 | Abandonné |

Aucun autre vérificateur de `.vo` pour Rocq 9.x n'a été trouvé.

## 3. Ce que la pile de `KHw` emploie ([inventaire](trust-reduce/inventaire-sources.txt))

Sur 883 fichiers `.v` (`proofs/` et `deps/bedrock2`, 259 537 lignes) du clone `final-main` :

| Fonction | Occurrences |
|---|---|
| `vm_compute` (tactique) | 685 dans 93 fichiers (dont `Eval vm_compute` : 23 dans 12) ; `vm_cast_no_check` : 2 |
| `native_compute`, SProp, PArray/Float/PrimString, `Cumulative`, `Unset Guard/Positivity/Universe Checking` | **0** |
| Univers polymorphes (`Polymorphic`, `universes(polymorphic)`) | 23 fichiers |
| `Set Primitive Projections` | 1 fichier |
| Int63 | 745 occurrences, presque toutes dans les fichiers de compatibilité de coqutil (`etc/coq-scripts`) ; le contexte chargé contient les primitives Int63 de `Corelib` ([rocqchk-KHw.txt](trust-reduce/rocqchk-KHw.txt)). **Non vérifié** : si une dépendance de `hw_system` en referme une |
| `Axiom`/`Parameter`/`Admitted` | 30 occurrences dans 18 fichiers (voir [reduire-la-confiance.md](reduire-la-confiance.md) pour ceux qui comptent) |

Le point dur est `vm_compute` : la VM de Rocq produit un cast vérifié par la VM du noyau ; PCUIC n'a pas de VM, la conversion passe par l'algorithme de conversion du vérificateur (§4).

## 4. Essai réel

Installation dans un `OPAMROOT` **séparé** (`~/opam-mr`, switch `mr`, OCaml 4.14.2, Rocq 9.2.0, 2,9 Go) ; le switch `riscv-verified` n'a pas été touché. Durées : Rocq 9.2 en 30 min, MetaRocq en environ 1 h ([metarocq-install.txt](trust-reduce/metarocq-install.txt)) ; coqutil (celui de bedrock2) recompilé dans ce switch en 5 min 14 s. Puis `MetaRocq SafeCheck` sur une vingtaine de constantes ([essais 1](trust-reduce/metarocq-essais-1.txt), [2](trust-reduce/metarocq-essais-2.txt), [3](trust-reduce/metarocq-essais-3.txt), [univers](trust-reduce/metarocq-about-univ.txt)).

| Essai | Résultat |
|---|---|
| `fun n:nat => n+0`, `nat`, `Nat.add` | **accepté** (1 à 6 s, démarrage compris) |
| `(Z.of_nat 3000 * 1000 = 3000000)%Z` par `vm_compute` | **accepté**, 6 s |
| même énoncé à 20 000 | accepté, **2 min 40 s** |
| même énoncé à 100 000 | **pas de verdict en 280 s** (`timeout`, 4 min de CPU) |
| `eq_trans` (`Corelib.Init.Logic`) | **rejeté** : `Types are not convertible: Type([Corelib.Init.Logic.39]) and Type([Corelib.Init.Logic.19])`, « while checking Corelib.Init.Logic.eq_trans » |
| `f_equal`, un lemme `n+0=n` par récurrence, `my_trans` écrit dans le fichier | **rejetés**, même erreur |
| `idL : list A -> list A` | rejeté (`Type([l_stdlib.21])` vs `Corelib.Init.Datatypes.190`) |
| lemme de coqutil (`option_all_Some_iff`) | rejeté (`coqutil.Datatypes.List.52` vs `Corelib.Init.Datatypes.34`) |
| `(1000000 + 2000000)%uint63 = 3000000%uint63` par `vm_compute` | **rejeté** : « Quoting primitive add into an axiom », `add` ne se réduit plus |
| `Polymorphic Definition my_id@{u}`, `Definition my_id2 (A:Type)` | acceptés (aucune dépendance à `Corelib` en `Type`) |

`About eq_trans` avec `Set Printing Universes` donne « not universe polymorphic » et `A : Type@{Logic_lemmas.equality.u0}` : un lemme monomorphe dont l'univers porte un nom de section. L'erreur survient en vérifiant `eq_trans` lui-même, avant tout terme de la pile. **Cause exacte non établie** (hypothèse : traitement des niveaux d'univers nommés de `Corelib` 9.2 par la citation ; non confirmée, aucun rapport en amont vérifié).

## 5. Coût et plus petit sous-ensemble

| | Estimation |
|---|---|
| Plus petit sous-ensemble accepté (mesuré) | constantes calculatoires sur `nat`/`Z`/fonctions n'utilisant aucun lemme monomorphe de `Corelib` en `Type` ; aucune preuve de `proofs/kernel` ni de coqutil essayée n'en fait partie |
| Rejet d'univers | **non évalué** : localiser la cause (citation ou conversion d'univers) ; pas d'estimation honnête avant diagnostic |
| Int63 | à ajouter à la réduction du vérificateur ; nécessaire seulement si une dépendance de `hw_system` en referme |
| `vm_compute` | prohibitif tel quel (20 000 : 160 s ; 100 000 : plus de 280 s) ; les preuves de la pile calculent sur des listes de 32 768 mots, non mesuré |
| Citation de tout `KHw` | `SafeCheck` travaille dans une session Rocq : citer 675 modules `.vo` ; mémoire et durée inconnues, non essayé |

Estimation globale : **plusieurs semaines** d'ingénierie (diagnostic des univers, Int63, remplacement de la VM) à l'issue incertaine ; non faisable dans le cadre de ce projet. Le gain serait l'indépendance sur le noyau seulement.

## 6. Écarts et limites

- Aucun axiome ajouté, aucune ligne de `tcb.md` modifiée : T1 reste « hors périmètre ».
- Non essayés : CoqInE/Dedukti, tout `KHw`, une version de développement de MetaRocq.
- Un seul essai par constante ; durées sur WSL partagé (mémoire disputée), indicatives.
