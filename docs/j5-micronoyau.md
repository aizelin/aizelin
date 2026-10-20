# J5 — Micronoyau (2026-10-20)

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
