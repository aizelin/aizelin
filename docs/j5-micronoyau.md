# J5 — Micronoyau (2026-10-20)

**Français** · [English](j5-micronoyau.en.md)

## Plan

- **J5.1** spécification abstraite et isolation — **fait** : `proofs/kernel/AbsKernel.v`, 0 axiome (`Print Assumptions noninterference` : « Closed under the global context »).
- **J5.2** spécification concrète : l'état du noyau en mémoire (tables de processus, files d'endpoints, contextes de trap = zone de 144 octets de `trap_entry`), en logique de séparation bedrock2 ; fonction d'abstraction vers `AbsKernel.State`.
- **J5.3** code bedrock2 de `kernel_trap` (appels système `send`, `recv`, `yield`) ; correction fonctionnelle de chaque appel contre la spécification abstraite (LiveVerif ou preuve directe sur `cmd`).
- **J5.4** instanciation de `compiler_correct` pour `kernel_trap` : fournit l'hypothèse `Hk` et l'hypothèse `Hpk` de `kernel_then_exit` (relier `machine_ok` à l'entrée de `trap_exit`).
- **J5.5** isolation de bout en bout du noyau : composition de J5.1, J5.3 et J4.

## J5.1 — le modèle

Processus `p` dans un domaine `dom p` ; endpoints `e` de domaine émetteur `ep_src e` et récepteur `ep_dst e` (configuration statique). État : un état local par processus, une file par endpoint. Opérations d'un processus : `Compute f` (calcul local quelconque), `Send e` (autorisé si `ep_src e = dom p`, ajoute son état local à la file), `Recv e` (autorisé si `ep_dst e = dom p`, retire la tête dans son état local). Les opérations refusées sont sans effet. L'ordonnanceur est quelconque : le théorème vaut pour toute suite d'actions.

`flows a b` : il existe un endpoint de `a` vers `b` ; `reach` en est la clôture réflexive transitive. Ce que voit `d` (`eqv`) : les états locaux de ses processus et les files qui lui arrivent.

**Théorème `noninterference`** : si deux suites d'actions ne diffèrent que par des actions de domaines qui n'atteignent pas `d` (relation `Related`), et si les états initiaux s'accordent sur la vue de tous les domaines qui atteignent `d`, alors les états finaux s'accordent aussi. Preuve classique par « unwinding » : `local_respect` (une action d'un domaine qui n'atteint pas `d` ne change rien de ce qui compte) et `step_consistent` (une action d'un domaine qui atteint `d` se comporte pareil dans deux états qui s'accordent).

**Ce que ça ne dit pas** : le modèle n'a ni canal temporel, ni ordonnancement observable, ni mémoire partagée ; l'état local est un seul entier. C'est une spécification, pas encore le noyau. Les liens avec la mémoire et le code sont l'objet de J5.2 à J5.4.

## J5.2 — disposition en mémoire (2026-10-20)

`AbsKernel.v` gagne une capacité `cap` : `Send` est sans effet si la file est pleine (les lemmes `local_respect`, `step_consistent` et `noninterference` sont refaits, toujours sans axiome).

`proofs/kernel/Layout.v` : la mémoire est une fonction `nat -> nat` (mots) ; l'état local du processus `p` est au mot `p` ; l'endpoint `e` occupe `cap + 1` mots à partir de `qb e` (compteur, puis les messages du plus ancien au plus récent ; le retrait **décale** les messages, ce qui évite toute arithmétique modulaire). Hypothèses sur `qb` : au-dessus de la table des processus, zones deux à deux disjointes. `abs` est la fonction d'abstraction ; `impl` réalise `Compute`, `Send`, `Recv` sur la mémoire.
- `impl_wf` : l'invariant « chaque file contient au plus `cap` messages » est préservé ;
- `impl_refines` : pour toute action valide (processus et endpoint dans les bornes), `abs (impl m a)` s'accorde avec `step (abs m) a` sur les processus et endpoints en bornes.

Reste pour J5.3 : réaliser `impl` en bedrock2 (boucle de décalage de `Recv`) et relier la mémoire fonctionnelle à la logique de séparation du compilateur.

## J5.3a — l'appel `send` en bedrock2 (2026-10-20)

`proofs/kernel/KSend.v` : `send(q, cap, v)` écrit en bedrock2 (`func!`), avec sa spécification en logique de séparation et sa preuve `send_ok` (programme logique avec fuites de bedrock2, `Print Assumptions` : aucun axiome).
- Représentation : `queue q used free` = `scalar32 q |used|` ⋆ `array scalar32 4 (q+4) used` ⋆ `array scalar32 4 (q+4+4|used|) free` ; la capacité est `|used| + |free|`.
- Spécification : si `free = []` la file est inchangée et `send` renvoie 0 ; sinon `send` renvoie 1 et la file devient `queue q (used ++ [v]) rest` (lemme `queue_push`, qui ne repose que sur `array_append`/`array_cons`).
- La trace de fuite est cachée dans `exists k', K = k' ++ k` (tactique `close_trace`) : la spécification n'en dit pas plus.

Pièges : `seprewrite` avec un lemme qui échoue ne dit pas pourquoi (« No matching clauses for match ») ; l'`iff1` se réécrit proprement par `apply (proj2 (Proper_sep_iff1 _ _ lemme _ _ (reflexivity _) m))` ; `ring` sait manipuler `Zmod.of_Z` pour les égalités d'adresses.

Reste pour J5.3 : `recv` (boucle de décalage, invariant de boucle), `compute`/dispatch `kernel_trap`, puis le lien entre `queue` et `Layout.impl` (J5.4).

## J5.3b — l'appel `recv` en bedrock2 (2026-10-20)

`proofs/kernel/KRecv.v` : `recv(q)` renvoie `(ok, msg)` ; si la file est vide `(0, 0)`, sinon `(1, tête)` : le message de tête est lu, les suivants sont décalés d'un cran par une boucle `while i + 1 < c`, puis le compteur est décrémenté. `recv_ok` est démontré (aucun axiome).
- Spécification : `used = []` ⇒ file inchangée ; `used = x :: rest` ⇒ `msg = x` et la file devient `queue q rest (junk :: free)` (le mot libéré contient un reste, d'où le `junk`, sans importance pour l'abstraction).
- Boucle (`LeakageLoops.tailrec`, un fantôme `j`) : invariant « les `j` premiers mots de la file sont `firstn j rest`, le reste est `skipn j (x :: rest)` », mesure `|rest| - j` ; le pas utilise `array_cons` deux fois, `firstn_S_snoc` et `array_append`.
- Pièges : `tailrec` prend d'abord la liste des types des **fantômes** (pas des locaux) ; le nombre de `_` après `lt` est `3 + nombre de fantômes` ; `Set Printing All` sur une hypothèse `unsigned br = 0` montre que `br` est une définition locale (`unfold br`) ; une fois une trace `k'` introduite par `straightline`, `close_trace` demande `unfold k'`.

Reste pour J5 : le dispatch `kernel_trap` (appel système, mise à jour du contexte), le lien entre la mémoire `queue` et la fonction `Layout.impl`, et l'instanciation de `compiler_correct`.

## J5.3c — `syscall` en bedrock2 (2026-10-20)

`AbsKernel.v` est généralisé aux valeurs quelconques (`Context {V : Type}`) : l'état local d'un processus peut être un mot. `Layout.v` (mémoire fonctionnelle) est conservé mais n'est plus sur le chemin critique : le noyau concret raffine directement `AbsKernel.step` en logique de séparation.

`proofs/kernel/KArr.v` : lentille générique sur les tableaux bedrock2 (`array_lens` : un élément et la façon de le remplacer ; `array_split`, `array_setn`).

`proofs/kernel/Kernel.v` :
- `syscall(cbase, p, qbase, tdom, tsrc, tdst, ne, cap)` : lit `a7` (numéro), `a0` (endpoint), `a1` (valeur) dans le contexte du processus `p` ; numéro 1 = `send`, 2 = `recv` ; vérifie `e < ne` et la permission (`tsrc[e] = tdom[p]` pour l'envoi, `tdst[e] = tdom[p]` pour la réception) avant d'appeler `send`/`recv` de `KSend`/`KRecv`.
- Disposition : tous les contextes forment **un seul tableau de mots** (36 par processus ; état local = mot 11 = `a1`) ; les files forment un tableau d'éléments `queue`.
- `syscall_ok` démontré : le résultat mémoire raffine `AbsKernel.step` appliqué à l'action décodée (`decode`) : `Send e`, `Recv e` ou `Compute id`, pour les 9 cas (numéro, borne, permission, file pleine/vide).

Restent : `kernel_trap` (avance de `mepc`, ordonnancement en tourniquet), puis le lien `compiler_correct` (J5.4) et l'isolation de bout en bout (J5.5).

## J5.3d — `kernel_trap` en bedrock2 (2026-10-20)

`kernel_trap(cur, cbase, qbase, tdom, tsrc, tdst, np, ne, cap) ~> nextctx` (dans `proofs/kernel/Kernel.v`) : lit le processus courant `p` (mot à l'adresse `cur`), avance son `mepc` de 4 (contexte, mot 32), appelle `syscall`, passe au processus suivant en tourniquet (`p+1`, ramené à 0 en `np`), écrit `p` dans `cur` et renvoie l'adresse du contexte suivant (`cbase + 144·p`).

`kernel_trap_ok` démontré (`Print Assumptions` : *Closed under the global context*, aucun axiome) :
- trace : suffixe de la trace d'entrée, aucune E/S ;
- mémoire : `cur` contient `(p+1) mod np`, les contextes et les files sont remplacés par `ctxs'`, `qs'` de mêmes longueurs, invariant de capacité conservé ; **`ctxs_rel p ctxs ctxs'`** (ajouté le 2026-10-21 pour le bouclage des phases) : seules la case `a1` (indice 11) de chaque contexte et le `pc` sauvé du processus courant (indice 32) peuvent changer, donc le mot `ksp` (indice 35) de chaque contexte survit au noyau (spécifications de `syscall` et de `kernel_trap` ; preuves refaites dans `Kernel.v`) ;
- `agree_abs` : l'état abstrait (`absOf ctxs' qs'`) coïncide avec `AbsKernel.step` appliqué à l'état abstrait initial et à l'action décodée du processus `p` (l'avance de `mepc` n'est pas visible dans l'état abstrait : lemmes `decode_setn_pc`, `absOf_setn_pc`, `agree_final`).
- arithmétique de l'incrément/retour à zéro : `inc_eq_iff`, `next_wrap`, `next_nowrap`.

Restent : instanciation de `compiler_correct` pour `kernel_trap` et liaison à `kernel_then_exit` (J5.4), isolation de bout en bout (J5.5). Le lien avec `Layout.v` n'est plus nécessaire.

## J5.4a — le noyau compilé (2026-10-20)

**Contrainte découverte** : le compilateur de bedrock2 limite le nombre d'arguments d'une fonction (8 registres `a0..a7`) ; `kernel_trap` en avait 9 et `compile` échouait. Le nombre de processus `np` est désormais lu en mémoire : `cur` pointe sur un bloc de deux mots (`cur` = processus courant, `cur+4` = `np`). `kernel_trap_ok` est refait avec cette précondition (toujours 0 axiome).

`proofs/kernel/KCompile.v` :
- `fs_kernel = &[,kernel_trap; syscall; send; recv]` ; `compile` réussit (295 instructions, pile requise 57 mots, `kernel_trap` à l'offset 848) ; `valid_src_funs` vaut `true` ;
- `kernel_specs` : `spec_of_kernel_trap` dans l'environnement concret (enchaînement `send_ok`, `recv_ok`, `syscall_ok`, `kernel_trap_ok`) ;
- `kernel_trap_compiled` (via `compiler_correct_wp`) : depuis une machine RISC-V dont la mémoire satisfait la précondition de `kernel_trap` (`machine_ok` du compilateur, pc à l'entrée, `ra = ret_addr`, arguments dans `a0..a7`), l'exécution atteint `ret_addr` avec `a0 = nextctx`, la mémoire de la postcondition (contextes et files mis à jour, `cur` avancé), le journal d'E/S inchangé, `machine_ok` conservé et un `agree_abs` avec `AbsKernel.step`.
Axiomes de `kernel_trap_compiled` : `propositional_extensionality` et `functional_extensionality_dep` (comme l'exemple `memequal` de bedrock2 ; deux des trois axiomes de `docs/tcb.md`).

Reste (J5.4b) : le pont avec `kernel_then_exit`. À la sortie du noyau compilé `sp` vaut la pile du noyau alors que `trap_exit` attend `sp = ctx` : il faut une instruction de liaison `mv sp, a0` avant `exit_prog`, puis relier `machine_ok` aux hypothèses `Hpk` (code de `exit_prog` en `Rexec`, mots du contexte lisibles).

## J5.4b/c — noyau compilé + sortie (2026-10-20)

**Deux désaccords découverts et réglés.**
1. *Jeu d'instructions* : le compilateur était instancié avec `RV32I` alors que le processeur raffine `RV32IM` (`patches/bedrock2/0002`). `KCompile.v` est instancié avec `RV32IM` (`bitwidth_iset 32 RV32IM`), comme `end2end` ; le `runsTo` de `compiler_correct_wp` s'identifie alors par unification à celui de `kernel_then_exit`.
2. *Registre du contexte* : à la sortie du noyau compilé, `sp` vaut la pile du noyau et le contexte du processus suivant est dans `a0` (valeur de retour), alors que `trap_exit` attendait `sp = ctx`. `KernelExit.v` : `exit_prog_a0 = [csrw mscratch,a0 ; csrr sp,mscratch] ++ exit_prog` (37 instructions) et `trap_exit_a0_correct` (même conclusion que `trap_exit_correct`, `mscratch` écrit deux fois avec `ctx`) ; `KernelRoundtrip.v` : `ExitFinalA` et `kernel_then_exit_a0`.

**Ponts `machine_ok` → `CodeAt`/`XAt`** (`proofs/kernel/KLink.v`) : `program_CodeAt` (un `program` en logique de séparation, sans `InvalidInstruction`, donne `CodeAt` : chargement de l'encodage par `load_Z_of_sep`, `verify` par `invert_ptsto_instr`) et `program_XAt` (l'empreinte de `program` incluse dans les `xaddrs` donne `XAt`).

**Théorème** (`proofs/kernel/KEnd.v`) `kernel_roundtrip` : pour la mémoire de `kernel_trap` (précondition de `kernel_trap_ok`), un `machine_ok` du compilateur où `Rexec = program RV32IM ret_addr exit_prog_a0` (le code de sortie est rangé à l'adresse de retour du noyau), `hw_ok h1`, `cbase` aligné et la table des contextes sans débordement, et la sûreté globale `RT … PostU` : toute exécution depuis la machine initiale (pc à l'entrée de `kernel_trap`, `ra = ret_addr`) atteint un état où `KPost` tient (postcondition de `kernel_trap_compiled`, y compris `agree_abs` avec `AbsKernel.step` et `a0 = ctx` du processus suivant) puis, 37 pas plus tard, l'état de sortie `ExitFinalA` (pc = `mepc` restauré, mode = MPP, registres restaurés depuis la mémoire laissée par le noyau) d'où la suite reste sûre.
Axiomes de `kernel_roundtrip` (`Print Assumptions`) : `propositional_extensionality` et `functional_extensionality_dep`.

**Hypothèses non démontrées ici** (elles restent des hypothèses du théorème) : `RT … PostU` (sûreté globale en style « élimination », comme pour `kernel_then_exit`), `machine_ok` à l'entrée du noyau, et `hw_ok` (plus aucune hypothèse sur la PMP en mode M depuis le 2026-10-20 : voir `KernelRT2.RT_after_base`). Les construire pour l'état réel après `trap_entry` (exécution du stub d'entrée, `jal` vers `kernel_trap`) est le travail de J5.5.

**Build** : `scripts/kernel-build.sh` compile `proofs/kernel/*.v` (dans l'ordre `AbsKernel KArr KSend KRecv Kernel KIso KCompile KLink KEnd`) contre un arbre où `make processor` est fait ; il imprime les axiomes.

## J5.5 — isolation de bout en bout (2026-10-20)

`proofs/kernel/KIso.v`, **0 axiome** (`Print Assumptions` : *Closed under the global context*).

**Modèle d'exécution concret.** État `CS = (ctxs, qs, cur)`. Deux sortes de pas :
- `CUser` : le processus courant calcule en mode utilisateur ; seul son bloc de 36 mots de contexte change, ce qui se lit dans l'abstrait comme `Compute` sur son état local (mot 11) ;
- `CTrap` : le noyau traite une trap ; la précondition de ce pas est exactement la postcondition de `kernel_trap_ok` (`agree_abs` avec `AbsKernel.step` sur l'action décodée) et `cur` devient `(cur+1) mod np`.
`KEnd.KPost_cstep` (0 axiome) montre que la postcondition `KPost` du noyau compilé (`kernel_roundtrip`) est un pas `CTrap`.

**Résultats.** `sim_step`/`sim_run` : toute exécution concrète bien formée (`wf`) est simulée par l'exécution abstraite (`run` de `AbsKernel`), sur les indices valides ; `run_congr` (les accords se propagent par `step_congr`) ; et

`isolation_concrete` : deux exécutions concrètes dont les suites d'actions sont `Related d` (elles ne diffèrent que par des domaines qui n'atteignent pas `d`) et dont les états initiaux s'accordent (`eqv_reach d`) donnent, à la fin, les mêmes mots d'état local (a1) pour tous les processus de `d` et les mêmes files dont `d` est destinataire.

**Ce que le théorème ne couvre pas (hypothèses/modèles restants)** :
1. `CUser` est une *hypothèse de modélisation* : l'exécution utilisateur ne touche que le bloc de contexte de son processus (et sa propre mémoire). La preuve demande de composer `trap_entry` (sauvegarde dans le bloc du processus), la PMP (mémoire des autres processus inaccessible en mode U) et le comportement des programmes utilisateur (J6/J7 : CompCert) ; **Mise à jour (2026-10-20, J6)** : cette hypothèse est maintenant démontrée au niveau machine par `KChain4.user_phase_cycle` (confinement par la PMP de toute exécution RV32IM en mode U, `docs/j6-programmes-utilisateur.md`), sous ses hypothèses explicites (sûreté, disposition mémoire, instruction CSR utilisateur sans trap non traitée).
2. l'enchaînement des pas `CTrap` du modèle avec les exécutions machine de `kernel_roundtrip` (l'état mémoire après `trap_exit` et `mret` redonne un `CS`, y compris `mscratch`, `mepc`) n'est pas écrit : chaque pas est justifié individuellement mais l'induction sur toute l'exécution machine reste à faire ;
3. les hypothèses de `kernel_roundtrip` (`RT … PostU`, `machine_ok` d'entrée) ;
4. l'action abstraite d'un processus ne dépend que de a7/a0/a1 : l'isolation porte sur ces mots et les files, pas sur les autres registres ni sur la mémoire utilisateur.
