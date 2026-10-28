# Spécification exécutable : le Verilog simulé rejoué contre la spécification

Fait le 2026-10-28 (branche `spec-exec`). Fichiers : `proofs/priv/SpecExec.v` (installé dans `processor/` par
`scripts/mk-priv-bridge.sh`), `verif/spec/SpecExtract.v`, `verif/spec/spec_check.ml`, `scripts/spec-check.sh`.

## 1. Pourquoi

Les théorèmes portent sur le processeur décrit en Kami. Le Verilog qui tourne en simulation et sur FPGA en est
tiré par des outils non vérifiés : l'extraction Kami vers Bluespec, l'imprimeur porté (`patches/kami/0002`), les
modifications de la bibliothèque Bluespec (`0004`, `0005`) et le compilateur `bsc` (écart **T3** de
[tcb.md](tcb.md)). La colonne « atténuation » de T3 proposait une co-simulation. Jusqu'ici, le Verilog était
contrôlé instruction par instruction : tests différentiels aléatoires contre un interpréteur indépendant,
riscv-arch-test contre QEMU, comparaison au Verilog livré de 2020.

Ce chantier compare une **exécution entière du système** (noyau, deux programmes CompCert, traps, PMP,
sortie MMIO), simulée par Verilator sur le Verilog régénéré, à la **spécification même des théorèmes** : la
plateforme privilégiée de `proofs/priv/PrivPlatform.v` et le `run1` de riscv-coq. La spécification n'est plus
un prédicat sur les issues d'un pas. Elle devient un programme extrait de Coq, prouvé conforme à ce prédicat.

## 2. Ce qui est calculé

`SpecExec.v` calcule un pas, niveau par niveau, avec un résultat `ONormal r s`, `OEarly s` (trap) ou `OStuck
motif` (refus) :

| Niveau | Calcul | Spécification |
|---|---|---|
| primitive, plateforme FE310 | `exec_action` (chargement, rangement RAM ou MMIO, registres, pc, fin de cycle) | `MinimalMMIO.interpret_action` |
| plateforme privilégiée | `exec_priv` (CSR, mode, trap si `trap_ok`, porte PMP sinon faute `pmp_fault`) | `PrivPlatform.interpret_priv` |
| avec métriques | `exec_aprim` | `interp_action_priv` |
| monade libre | `exec_free` | `mcomp_sat_priv` |
| pas complet | `exec_step b` (interruption prise si `irq_takenB`, sinon `exec_free (run1 RV32IM)`) | `sat_step_irq b (run1 RV32IM)` |

Le calcul refuse ce qu'il ne sait pas faire de façon déterministe : lecture MMIO (la valeur lue est un
oracle), fetch hors des adresses exécutables, accès hors de la RAM et hors des adresses MMIO, primitive sans
sémantique, trap que `trap_ok` refuse, interruption avec `mtvec` vectorisé.

**Théorèmes.** Chaque niveau a deux lemmes : `*_sound` (si le calcul rend un résultat, la spécification
l'autorise et n'échoue pas) et `*_outcome` (ce que la spécification garantit de toutes ses issues vaut pour le
résultat calculé). Au sommet :

- `exec_step_outcome` : si `sat_step_irq b (run1 RV32IM) s P` et `exec_step b s = Some s'`, alors `P s'`. Le
  calcul est une issue du pas de la spécification.
- `exec_step_sound` : sans interruption prise, `exec_step b s = Some s'` implique `sat_step (run1 RV32IM) s
  (fun t => t = s')`. Le calcul est la seule issue, et la spécification n'échoue pas.
- `exec_steps_inv` : tout invariant conservé par le pas de la spécification (comme `HInvO`, `hinvO_step`) vaut
  le long de `exec_steps`.

Axiomes (`Print Assumptions`, imprimés par `verif/spec/SpecExtract.v` à chaque contrôle) :
`functional_extensionality_dep` seulement, pour les trois énoncés.

## 3. Extraction

`verif/spec/SpecExtract.v` instancie `SpecExec` en RV32. La mémoire est un arbre `PositiveMap`, de clé
l'adresse plus 1. Les registres sont une `SortedListZ`, l'instance du noyau. La plateforme est `FE310_mmio`.
L'état de reset a pc 0, nextPc 4 et le mode M. Les registres et les CSR valent 0, le journal est vide, la trace de
fuite vaut `None`. La mémoire et les adresses exécutables sont données par le pilote. Le pas extrait est
`exec_step false` lui-même : le fil du timer est à 0, comme dans la démo.

L'extraction est celle de Rocq, avec `ExtrOcamlBasic` (booléens, options, listes, paires) et `ExtrOcamlString`
(caractères et octets, chaînes des motifs de refus). Les entiers restent les entiers binaires de Coq
(`positive`, `Z`), sans correspondance vers `zarith`. Le rejeu d'une trace prend environ 4 minutes, ce qui
suffit. Une seule retouche du code extrait est faite par `scripts/spec-check.sh`. L'extraction écrit `return =
Obj.magic (fun _ x -> Coq_ret x)` pour l'instance de monade de la monade libre. C'est une application, dont le type
ne se généralise pas, et OCaml la refuse face à l'interface engendrée. Le script l'écrit `fun _ x -> Obj.magic
(Coq_ret x)`, qui fait le même calcul.

## 4. Le contrôle

`spec_check TRACE` lit une trace d'Aizelin Lab (`scripts/lab-trace.sh`) : lignes `I` pour l'image, `R` pour
les retraits, `C` pour les caractères écrits sur le port. Il part de l'état de reset, avec une RAM de 32 Kio
égale à l'image et les adresses exécutables [0, 0x4000). Pour chaque retrait, dans l'ordre :

1. le pc de la spécification est celui de l'instruction retirée ;
2. le mot de la mémoire de la spécification à ce pc est l'instruction retirée ;
3. le pas `exec_step` n'est pas refusé ;
4. si le matériel écrit un registre (retraits `N`, `L`), la spécification y a écrit la même valeur ;
5. si le matériel lève une faute d'accès (`F` lecture, `G` écriture), la spécification est en mode M avec la
   cause 5 ou 7.

À la fin, les caractères écrits par la spécification sur `0x1001200c` sont ceux de la trace. La trace peut en
avoir un de plus, écrit sur le bus avant la fin de la simulation et retiré après. La spécification ne doit
avoir fait aucun autre accès MMIO.

## 5. Résultats

| Trace | Retraits rejoués | Écritures de registre comparées | Fautes d'accès | Caractères | Écarts |
|---|---|---|---|---|---|
| `lab/traces/demo.trace` (image vérifiée) | 53 972 | 34 000 | 0 | 46, identiques | 0 |
| `lab/traces/securite.trace` (image modifiée par `scripts/lab-securite.sh`) | 54 114 | 34 232 | 31, cause 7 | 0 | 0 |

La spécification calcule la sortie « Hello from CompCert », répétée. Sur l'image modifiée, elle lève les mêmes
fautes PMP que le matériel, aux mêmes instructions, et n'écrit aucun caractère.

**Contrôle du contrôle.** Cinq copies altérées de la trace de démonstration sont toutes rejetées :

| Altération | Rejet |
|---|---|
| valeur écrite du 500e retrait `N` | valeur différente à ce retrait (le 1 610e) |
| pc du 800e retrait | pc différent au retrait 800 |
| 1 200e retrait supprimé | pc différent au retrait 1 200 |
| premier caractère | sortie différente |
| mot de l'image à 0x2004 | instruction différente au retrait 25 |

## 6. Ce que cela dit, et ce que cela ne dit pas

**Dit** : sur ces deux exécutions complètes, le Verilog engendré, avec la RAM de `system.v`, retire exactement
les instructions que la spécification des théorèmes exécute. Il écrit les mêmes valeurs dans les registres,
lève les mêmes fautes et produit la même sortie. C'est une atténuation de T3, par co-simulation contre la
spécification elle-même et non contre un modèle indépendant.

**Ne dit pas** :

- rien au-delà de ces deux exécutions : c'est un test, pas une preuve. Le fil du timer est à 0, aucune
  lecture MMIO n'a lieu et aucune interruption n'est prise ;
- les registres que le matériel n'annonce pas sont contrôlés seulement par leurs effets, à la lecture
  suivante ou par le flot de contrôle ;
- la trace est lue sur des signaux internes du Verilog dont les positions de champs sont supposées par
  `verif/lab/tb_lab.v`. `scripts/lab-trace.py` les valide, et la concordance les confirme ;
- les lois de `map.ok` ne sont pas démontrées pour l'instance `PositiveMap`. Elle ne sert qu'au contrôle ;
- l'extraction de Rocq et le compilateur OCaml sont de confiance pour ce contrôle (T1).

## 7. Reproduire

Dans un clone construit (`scripts/j0-build.sh`, puis `scripts/mk-priv-bridge.sh` et `make` du dossier
`processor`) :

```bash
scripts/spec-check.sh ~/risc-v
```

Le script rejoue `lab/traces/demo.trace` et `lab/traces/securite.trace`. On peut aussi passer d'autres traces
en arguments, produites par `scripts/lab-trace.sh` puis `scripts/lab-trace.py`.

## 8. Pièges

- `Memory.load_bytes` de riscv-coq est une **notation** (`fun m a => match load_Z m a n with …`), pas une
  constante. Un motif `context [Memory.load_bytes …]` ne trouve rien après réduction : détruire
  `coqutil.Map.Memory.load_Z m a n`.
- Après `Require Import riscv.Platform.MetricRiscvMachine`, `withRegs`, `withMem`, etc. désignent les versions
  sur `MetricRiscvMachine`. Écrire `RiscvMachine.withMem`, `MinimalMMIO.updatePc`.
- `FE310_mmio` est une instance globale (`Hint Resolve`) : sans `Context {mmio_spec}`, `interpret_action` la
  prend.
- OCaml : sans l'interface, les valeurs extraites non utilisées gardent un type faible et le module est
  refusé. Avec elle, seule `coq_Monad_free` pose problème (voir §3).

**Vérifié depuis un clone neuf** (`~/risc-v-fresh12`, commit `652e944`) : `scripts/mk-priv-bridge.sh` installe `SpecExec.v` dans `processor/`, `make` incrémental du dossier `processor` (rc=0, seul `SpecExec.vo` construit), puis `scripts/spec-check.sh` : les trois `Print Assumptions` donnent `functional_extensionality_dep` seulement, les deux traces concordent (7 min). Fusionné dans `main`.
