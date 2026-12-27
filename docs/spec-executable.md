# Spécification exécutable : le Verilog simulé rejoué contre la spécification

**Français** · [English](spec-executable.en.md)

> **Portée.** Les théorèmes `KSpecRun.*` et `KHwOut.*` cités valent pour la version sans interruptions (tag `v0.5-t9-abi`) ; `kernel-build.sh` ne les construit pas par défaut.

Fait le 2026-10-28, en quatre paliers : branche `spec-exec` (le calcul, l'extraction, les traces d'Aizelin Lab),
branche `spec-random` (les issues séparées, le contrôle du bus, les programmes aléatoires), branche `spec-arch`
(les tests d'architecture exécutés par la spécification, comparés à QEMU), puis branche `spec-priv` (la suite
`privilege` de riscv-arch-test). Fichiers :
`proofs/priv/SpecExec.v` (installé dans `processor/` par `scripts/mk-priv-bridge.sh`), `verif/spec/SpecExtract.v`,
`verif/spec/spec_check.ml`, `verif/spec/spec_run.ml`, `scripts/spec-check.sh`, `scripts/spec-random.sh`,
`scripts/arch-test.sh` (`SPEC_RUN`).

## 1. Pourquoi

Les théorèmes portent sur le processeur décrit en Kami. Le Verilog qui tourne en simulation et sur FPGA en est
tiré par des outils non vérifiés : l'extraction Kami vers Bluespec, l'imprimeur porté (`patches/kami/0002`), les
modifications de la bibliothèque Bluespec (`0004`, `0005`) et le compilateur `bsc` (écart **T3** de
[tcb.md](tcb.md)). La colonne « atténuation » de T3 proposait une co-simulation. Jusqu'ici, le Verilog était
contrôlé instruction par instruction : tests différentiels aléatoires contre un interpréteur indépendant,
riscv-arch-test contre QEMU, comparaison au Verilog livré de 2020.

Ce chantier compare des **exécutions entières**, simulées par Verilator sur le Verilog régénéré, à la
**spécification même des théorèmes** : la plateforme privilégiée de `proofs/priv/PrivPlatform.v` et le `run1` de
riscv-coq. Les exécutions sont celles du système (noyau, deux programmes CompCert, traps, PMP, sortie MMIO) et
celles des programmes aléatoires de `verif/rv32i-random/gen.py`. La spécification n'est plus un prédicat sur les
issues d'un pas. Elle devient un programme extrait de Coq, prouvé conforme à ce prédicat.

## 2. Ce qui est calculé

`SpecExec.v` calcule un pas, niveau par niveau, avec un résultat `ONormal r s`, `OEarly s` (trap) ou `OStuck
motif` (refus) :

| Niveau | Calcul | Spécification |
|---|---|---|
| primitive, plateforme FE310 | `exec_action` (chargement, rangement RAM ou MMIO, registres, pc, fin de cycle) | `MinimalMMIO.interpret_action` |
| plateforme privilégiée | `exec_priv` (CSR, mode, trap si `trap_ok`, porte PMP sinon faute `pmp_fault`) | `PrivPlatform.interpret_priv` |
| avec métriques | `exec_aprim` | `interp_action_priv` |
| monade libre | `exec_free` | `mcomp_sat_priv` |
| issue normale | `exec_normal` (l'instruction s'exécute ou lève un trap : `exec_free (run1 RV32IM)`) | `sat_step (run1 RV32IM)` |
| issue interruption | `exec_irq b` (interruption en attente prise, `mtvec` direct) | première moitié de `sat_step_irq b` |
| pas complet | `exec_step b` (interruption si elle est en attente, sinon issue normale) | `sat_step_irq b (run1 RV32IM)` |

Le calcul refuse ce qu'il ne sait pas faire de façon déterministe : lecture MMIO (la valeur lue est un
oracle), fetch hors des adresses exécutables, accès hors de la RAM et hors des adresses MMIO, primitive sans
sémantique (dont `fence` jusqu'à `misa-fence`, voir §6), trap que `trap_ok` refuse, interruption avec `mtvec`
vectorisé.

**Pourquoi deux issues.** Quand une interruption est en attente, `sat_step_irq` impose sa postcondition aux
deux issues : la prise de l'interruption et l'exécution normale de l'instruction. Le matériel peut donc prendre
l'interruption maintenant ou plus tard ; il la retarde par exemple sur les chargements et rangements. `exec_step`
choisit l'interruption. Pour rejouer le matériel, il faut pouvoir suivre l'autre issue.

**Théorèmes.** Chaque niveau a deux lemmes : `*_sound` (si le calcul rend un résultat, la spécification
l'autorise et n'échoue pas) et `*_outcome` (ce que la spécification garantit de toutes ses issues vaut pour le
résultat calculé). Au sommet :

- `exec_step_outcome`, `exec_normal_outcome`, `exec_irq_outcome` : si `sat_step_irq b (run1 RV32IM) s P` et que
  le calcul rend `s'`, alors `P s'`. Chaque calcul est une issue du pas de la spécification.
- `exec_step_sound` (sans interruption prise) et `exec_normal_sound` : le calcul `s'` vérifie `sat_step (run1
  RV32IM) s (fun t => t = s')`. C'est la seule issue normale, et la spécification n'échoue pas.
- `exec_steps_inv` : tout invariant conservé par le pas de la spécification (comme `HInvO`, `hinvO_step`) vaut
  le long de `exec_steps`.
- `exec_step_choice` : `exec_step` est `exec_irq` si une interruption est en attente, `exec_normal` sinon.
- `KSpecRun.spec_run_inv`, `KSpecRun.spec_run_output` (`proofs/kernel/KSpecRun.v`, 2026-10-28) : avec les
  instances du noyau et depuis l'état de reset de l'image (`s_reset … img_vec`, celui de `KHwOut.hw_output`), tout
  état calculé par `exec_steps` vérifie l'invariant `KHwOut.HInvO`, et son journal est un `outlog j` : un préfixe
  de « Hello from CompCert » répété sur le port 0x1001200c, et rien d'autre. Axiomes : `propositional_extensionality`,
  `functional_extensionality_dep`.

Axiomes (`Print Assumptions`, imprimés par `verif/spec/SpecExtract.v` à chaque contrôle) :
`functional_extensionality_dep` seulement, pour les six énoncés imprimés.

## 3. Extraction

`verif/spec/SpecExtract.v` instancie `SpecExec` en RV32. La mémoire est un arbre `PositiveMap`, de clé
l'adresse plus 1. Les registres sont une `SortedListZ`, l'instance du noyau. La plateforme est `FE310_mmio`.
L'état de reset a pc 0, nextPc 4 et le mode M. Les registres et les CSR valent 0, le journal est vide, la trace de
fuite vaut `None`. La mémoire et les adresses exécutables sont données par le pilote. Sont extraits
`exec_step false`, `exec_normal`, `exec_irq b` et le test d'interruption en attente.

L'extraction est celle de Rocq, avec `ExtrOcamlBasic` (booléens, options, listes, paires) et `ExtrOcamlString`
(caractères et octets, chaînes des motifs de refus). Les entiers restent les entiers binaires de Coq
(`positive`, `Z`), sans correspondance vers `zarith`. Le rejeu d'une trace de démonstration prend environ
4 minutes, ce qui suffit. Une seule retouche du code extrait est faite par `scripts/spec-check.sh`. L'extraction
écrit `return = Obj.magic (fun _ x -> Coq_ret x)` pour l'instance de monade de la monade libre. C'est une
application, dont le type ne se généralise pas, et OCaml la refuse face à l'interface engendrée. Le script
l'écrit `fun _ x -> Obj.magic (Coq_ret x)`, qui fait le même calcul.

## 4. Le contrôle

`spec_check TRACE` lit une trace au format d'Aizelin Lab (`verif/lab/tb_lab.v`, `scripts/lab-trace.py`) :
lignes `I` pour l'image, `R` pour les retraits, `M … W` pour les écritures sur le bus, `C` pour les caractères
écrits sur le port. Il part de l'état de reset, avec une RAM de 32 Kio égale à l'image et les adresses
exécutables [0, 0x4000).

La spécification n'est pas déterministe : une interruption en attente peut être prise ou non, et la valeur du
fil du timer est libre. Le pilote suit donc **l'ensemble des états** que la spécification autorise et qui
s'accordent avec la trace jusque-là, comme un automate non déterministe. En pratique il y a un seul état, et
deux quand une interruption et un trap mènent au même gestionnaire : la suite les départage. Un écart est
déclaré quand l'ensemble se vide. Pour chaque retrait et chaque état :

1. le pc de l'état est celui de l'instruction retirée, et le mot de sa mémoire à ce pc est l'instruction retirée ;
2. les issues du pas sont calculées : `exec_normal` et `exec_irq false`. Une issue refusée est écartée.
   `exec_irq true`, l'interruption du timer quand seul le fil la rend en attente, n'est essayée que si aucune autre
   issue ne s'accorde, pour aucun état. Sans cette priorité, chaque trap pris avec `MTIE` et `MIE` levés ouvrirait
   une branche « interruption du timer » qui mène au même gestionnaire et survit jusqu'à la lecture de `mcause` :
   jusqu'à 8 états sur la variante `GEN_TRAP`. Une interruption du timer prise à la place d'un trap était donc
   signalée à tort comme un écart, jamais une trace fausse acceptée ; depuis le 2026-10-30 (campagne
   `scripts/irq-async.sh` avec `PROG=async-trap`, qui en a rencontré), quand le trap et l'interruption du timer
   s'accordent tous deux avec le retrait, la première lecture de `mcause` par le gestionnaire dans la trace (avant
   son `mret`) choisit l'issue, celle que l'ensemble d'états garderait à cette lecture ; sans lecture, la priorité
   reste ;
3. une issue est gardée si elle s'accorde avec le matériel :
   - si le matériel écrit un registre (retraits `N`, `L`), l'issue y écrit la même valeur ;
   - si le matériel retire l'instruction par une faute d'accès (`F` lecture, `G` écriture), l'issue est en
     mode M avec la cause 5 ou 7, ou la cause 1 : faute de fetch de l'instruction elle-même, que le matériel
     retire par la même règle (`rv32MemFault`) ;
   - pour un rangement (`S`), l'écriture suivante sur le bus est à l'adresse calculée par la spécification, avec
     le masque de sa taille et les octets que l'issue a rangés en RAM. Le codage du bus de `system.v` est
     l'adresse exacte de l'octet, un masque non décalé (1, 3 ou f) et le registre source entier. Pour le port
     de sortie, seule l'adresse est contrôlée, la donnée l'est par les caractères ;
   - le pc après l'issue est celui du retrait suivant.

À la fin, les caractères écrits par la spécification sur `0x1001200c` sont ceux de la trace. La trace peut en
avoir un de plus, écrit sur le bus avant la fin de la simulation et retiré après. La spécification ne doit avoir
fait aucun autre accès MMIO, et au plus une écriture sur le bus peut rester sans rangement retiré.

`scripts/spec-random.sh` produit les traces des programmes aléatoires. Pour chaque graine, il appelle
`verif/rv32i-random/gen.py`, complète l'image à 32 Kio, simule avec le banc du Lab, contrôle la trace par
`scripts/lab-trace.py` et la rejoue. Les variantes du générateur sont celles de `scripts/rv32i-random.sh`
(`GEN_CSR`, `GEN_TRAP`, `GEN_IRQ` pour les interruptions logicielles et le mode U, `GEN_PMP`), sauf
`GEN_TIMER`. Le comparateur du CLINT (0x02004000) est hors de la plateforme FE310 de la spécification, qui
refuse donc ses accès. **Depuis `isa-conf`** (2026-10-29), `mip.MSIP` est en lecture seule : `GEN_IRQ` et
`GEN_PMP` exécutent toujours du code en mode U, mais plus aucune variante ne provoque d'interruption (0 sur les
120 graines de la campagne d'`isa-conf`, [tcb.md](tcb.md)). L'entrée d'interruption n'est plus confrontée qu'au
matériel (`scripts/rv32i-random.sh` avec `GEN_TIMER`) ; les campagnes ci-dessous, antérieures, en comptent.
Depuis le 2026-10-30, le programme nu `minuteur` d'Aizelin Lab la confronte de nouveau à la spécification, sans accès
au CLINT : le banc du Lab règle le comparateur à 0 juste après le reset (`#@ banc +mtimecmp=0`, `verif/lab/tb_lab.v`),
le fil du timer est levé pendant toute l'exécution, et les 4 interruptions du programme (trois en mode M, une en mode
U) se rejouent sans écart avec le reste de ses 30 657 retraits ([lab/README.fr.md](../lab/README.fr.md)). Pour une arrivée
asynchrone, `scripts/irq-async.sh` fait lever le fil au cycle N, N parcourant chaque cycle de deux tours d'une boucle
de toutes les classes d'instructions (`verif/irq-async/async.s`) : 208 exécutions sur 208 concordent, une interruption
chacune ; le matériel ne remplace jamais un chargement ni un rangement (il prend l'interruption à l'instruction « Nm »
suivante, 3 à 33 cycles plus tard), ce que `sat_step_irq` permet.

## 5. Résultats

| Trace | Retraits rejoués | Registres comparés | Rangements comparés au bus | Fautes d'accès | Caractères | Écarts |
|---|---|---|---|---|---|---|
| `lab/traces/demo.trace` (image vérifiée) | 53 972 | 34 000 | 15 323 | 0 | 46, identiques | 0 |
| `lab/traces/securite.trace` (image modifiée par `scripts/lab-securite.sh`) | 54 114 | 34 232 | 15 210 | 31, cause 7 | 0 | 0 |

La spécification calcule la sortie « Hello from CompCert », répétée. Sur l'image modifiée, elle lève les mêmes
fautes PMP que le matériel, aux mêmes instructions, et n'écrit aucun caractère.

**Programmes nus d'Aizelin Lab** (2026-10-28, `lab/traces/prog-*.trace`, `scripts/lab-prog.sh`, détail
[lab/README.fr.md](../lab/README.fr.md)) : cinq programmes en mode machine sans noyau, simulés sur le Verilog de `main`
(`00464d6`) et rejoués par le `spec-check` construit au même commit. Aucun écart sur 49 064 retraits, 24 989
registres, 637 rangements comparés au bus et 337 octets émis. Ils exercent ce que l'image vérifiée n'exerce pas :
`mul`, `divu`, `remu` sur des valeurs jusqu'à 12!, la lecture de `misa` (0x40101100), des traps du mode M (`ecall`
cause 11, `ebreak` 3, mot nul 2, saut vers une cible mal alignée 0 ; `mcause`, `mepc`, `mret`) et un `lw` mal aligné,
que le cœur et la spécification exécutent tous deux sans trap (il rend 0x97000081).

**Démo longue** (2026-10-28, `~/risc-v-fresh12` sur `main` `3b88710`, image vérifiée) : 10 000 000 cycles simulés
par `scripts/lab-trace.sh` (`CYCLES=10000000 PIPELEN=0`, trace de 161 Mo, contrôlée par `scripts/lab-trace.py`),
puis rejouée en entier contre la spécification : 2 753 668 retraits, 1 734 892 registres et 781 775 rangements
comparés au bus, 2 347 caractères identiques (« Hello from CompCert » répété), aucun écart, un seul état suivi.
Le rejeu a pris 3 h 54, ralenti par des constructions Rocq lancées en même temps. C'est la mesure de T14.1
(`verif/demo/tb_retire.v`, même nombre de retraits et de caractères) rejouée cette fois contre la spécification
des théorèmes.

**Programmes aléatoires** (`scripts/spec-random.sh`, 600 instructions, 20 000 cycles, graines 1 à 20) :

| Variante | Graines concordantes | Retraits rejoués | Registres comparés | Rangements comparés au bus | Fautes d'accès | Interruptions | États suivis au plus |
|---|---|---|---|---|---|---|---|
| base | 20 / 20 | 105 383 | 8 122 | 1 619 | 0 | 0 | 1 |
| `GEN_CSR` | 20 / 20 | 105 782 | 8 593 | 1 758 | 0 | 0 | 1 |
| `GEN_TRAP` | 20 / 20 | 103 811 | 13 329 | 1 724 | 0 | 0 | 1 |
| `GEN_IRQ` | 20 / 20 | 100 848 | 28 149 | 8 772 | 38 | 111 | 2 |
| `GEN_PMP` | 20 / 20 | 101 678 | 25 089 | 7 554 | 62 | 79 | 2 |
| **total** | **100 / 100** | **517 502** | **83 282** | **21 427** | **100** | **190** | |

Les retraits comptent la boucle d'arrêt (`jal x0, 0`) jusqu'à la fin des 20 000 cycles. Les variantes `GEN_IRQ` et
`GEN_PMP` exécutent du code en mode U : fautes PMP de données et de fetch, interruptions logicielles prises au
milieu du programme.

**Campagne étendue** (même jour, graines 21 à 220, 200 par variante, `~/risc-v-fresh12` sur `main` `77ede3c`) :

| Variante | Graines concordantes | Retraits rejoués | Registres comparés | Rangements comparés au bus | Fautes d'accès | Interruptions |
|---|---|---|---|---|---|---|
| base | 200 / 200 | 1 053 090 | 81 315 | 16 347 | 0 | 0 |
| `GEN_CSR` | 200 / 200 | 1 057 161 | 85 069 | 18 392 | 0 | 0 |
| `GEN_TRAP` | 200 / 200 | 1 038 081 | 133 375 | 17 214 | 0 | 0 |
| `GEN_IRQ` | 200 / 200 | 1 008 928 | 277 990 | 86 588 | 393 | 1 057 |
| `GEN_PMP` | 200 / 200 | 1 016 514 | 245 618 | 73 870 | 553 | 894 |
| **total** | **1 000 / 1 000** | **5 173 774** | **823 367** | **212 411** | **946** | **1 951** |

Au plus 2 états suivis. La campagne a pris une heure.

**Tests d'architecture** (`scripts/arch-test.sh` avec `SPEC_RUN`, riscv-arch-test 3.9.1, Verilog
`generated-iaddr12`). Le pilote `verif/spec/spec_run.ml` charge l'image du test, la même que celle du matériel,
dans l'état de reset. Il enchaîne les pas `exec_step false` jusqu'à l'instruction qui reboucle sur elle-même
(`RVMODEL_HALT`), puis lit la signature dans sa mémoire. Le script compare cette signature à celle de QEMU, en
plus de celle du matériel. QEMU tourne sans l'extension C (`-cpu rv32,c=false`), comme le cœur.

| Suite | Tests | Matériel = QEMU | Spécification = QEMU | Pas de la spécification |
|---|---|---|---|---|
| I | 31 | 31 | 31 | 238 à 3 929 |
| M | 8 | 8 | 8 | 3 463 à 4 032 |
| `privilege` | 15 | 14 | 5 | 169 à 206 |

Ne sont pas exécutés : les six tests de branchement et `jal-01`, dont le code (225 Kio à 1,7 Mio) dépasse les
16 Kio de mémoire programme et les 32 Kio de RAM de l'état de reset ; `fence-01`, hors de la spécification
(§6). `misalign1-jalr-01` demande `MISALIGN=1`. Ici, c'est la spécification des théorèmes elle-même, et non le
matériel qui la raffine, qui produit sur ces tests les mêmes résultats que QEMU, un modèle indépendant. C'est
une atténuation de **T2**, la fidélité de riscv-coq à la spécification RISC-V.

**La suite `privilege`** (`EXTS=privilege MISALIGN=1`) teste `ecall`, `ebreak`, les sauts et branchements vers
une cible mal alignée et les accès mal alignés. Elle devient exploitable une fois corrigées deux choses du
script : les définitions `def X=True` de `RVTEST_CASE`, que le cadre officiel passe en `-D`, sont passées aussi
(`rvtest_mtrap_routine` assemble le gestionnaire de trap d'`arch_test.h`, et sans lui le premier trap saute à
`mtvec` = 0) ; QEMU tourne sans C, sinon une cible alignée sur 2 octets est légale et ne lève rien.

- Le matériel concorde avec QEMU sur 14 tests. Sur `misalign-jal-01`, un mot diffère de 0x80000000 exactement :
  c'est une adresse absolue écrite par le test, et QEMU lie le programme à 0x80000000 au lieu de 0. Ce n'est pas
  un écart de comportement.
- La spécification concorde avec les deux sur les cinq accès mal alignés (`lh`, `lhu`, `lw`, `sh`, `sw`).
- Les dix autres tests prennent un trap, et le gestionnaire d'`arch_test.h` lit alors `misa` pour savoir si C
  est présent. La spécification refuse ce pas (§6). Ces tests sont hors de son domaine.

**Après `misa-fence` (2026-10-28).** `misa` se lit `0x40101100` dans le matériel et la spécification, `fence`
est un nop dans riscv-coq ([misa-fence-cadrage.md](misa-fence-cadrage.md) §5) ; Verilog régénéré, QEMU sans C ni
H (le gestionnaire lit en fait le bit H de `misa`, que QEMU 8.2 active par défaut, pour choisir la largeur de la
signature des traps).

| Suite | Tests | Matériel = QEMU | Spécification = QEMU | Pas de la spécification |
|---|---|---|---|---|
| I | 32 (dont `fence-01`) | 32 | 32 | 115 à 3 929 |
| M | 8 | 8 | 8 | 3 463 à 4 032 |
| `privilege` | 15 | 14 | 14 | 169 à 1 173 |

`misalign-jal-01` donne la même signature sur la spécification et sur le matériel, et diffère de QEMU par
l'adresse absolue déjà vue. Les dix tests qui prennent un trap sont donc maintenant exécutés par la spécification
des théorèmes, avec les signatures de QEMU. Programmes aléatoires (`scripts/spec-random.sh`, graines 1 à 20 des
cinq variantes, `fence` gardés, `misa` tiré parmi les CSR) : 100 / 100 concordent, 517 614 retraits, 82 699
registres et 21 215 rangements comparés au bus, 96 fautes et 188 interruptions identiques, au plus 2 états suivis.
Traces d'Aizelin Lab : refaites sur le nouveau Verilog avec l'image du dépôt, elles sont identiques octet pour
octet aux traces fournies (ni la démo ni l'image de sécurité ne lisent `misa` ni n'exécutent `fence`), et leur
rejeu tamponné concorde de nouveau.

**Contrôle du contrôle.** Sept copies altérées de la trace de démonstration sont toutes rejetées :

| Altération | Rejet |
|---|---|
| valeur écrite du 500e retrait `N` | valeur différente à ce retrait (le 1 610e) |
| pc du 800e retrait | pc différent, vu au retrait 799 (pc suivant) |
| 1 200e retrait supprimé | pc différent, vu au retrait 1 199 |
| premier caractère | sortie différente |
| mot de l'image à 0x2004 | instruction différente au retrait 25 |
| donnée de la 100e écriture sur le bus | octet différent au rangement correspondant |
| adresse de la 200e écriture sur le bus | adresse différente au rangement correspondant |

## 6. Constats

- **`fence` était hors de la spécification (résolu par `misa-fence`).** Sur la variante `GEN_TRAP`, la
  spécification refusait le pas sur chaque `fence` valide : riscv-coq le traduisait par la primitive `fence`, que
  `MinimalMMIO` fait échouer. Le matériel et l'interpréteur de référence l'exécutent comme un nop. C'était déjà
  consigné comme un cas « hors théorème » (`gap-analysis.md`, `j2-synthese-ecp5.md`). Aucun programme du système
  n'en contient. Jusqu'à `misa-fence`, `gen.py` remplaçait les `fence` valides par des nop pour
  `scripts/spec-random.sh` (`GEN_SPEC=1`). Depuis, `fence` est un nop dans riscv-coq même
  (`patches/riscv-coq/0002`, [misa-fence-cadrage.md](misa-fence-cadrage.md) §5) : les programmes aléatoires le
  gardent, et `fence-01` est exécuté.
- **Le matériel choisit entre les issues.** Sur la variante `GEN_IRQ`, une interruption logicielle en attente
  pendant une instruction qui lève un trap est prise à sa place (cause `0x80000003`). La spécification autorise
  les deux issues, qui mènent au même gestionnaire. D'où le suivi d'un ensemble d'états.
- **Deux lectures du banc à corriger.** Une instruction remplacée par une interruption est retirée par `wbNm`,
  qui réécrit l'ancienne valeur du registre : le contrôle « `lui` écrit son immédiat » de `lab-trace.py` la
  signalait à tort. Il ne s'applique plus quand le retrait suivant n'est pas à pc+4. Un chargement ou un
  rangement dont le fetch est refusé en mode U est retiré par `reqLdF`/`reqStF` avec la cause 1, que le pilote
  accepte maintenant.

- **`misa` était hors de la spécification (résolu par `misa-fence`).** La plateforme privilégiée rangeait `misa`
  parmi les CSR « libres » de `CsrSpec.ccls_of` : riscv-coq la lit par les champs `MXL` et `Extensions`, et
  `Extensions` n'était pas modélisé. Sa lecture était donc un échec de plateforme, exclu des théorèmes. Le
  matériel la lisait `0xFFFFFFFF`, comme toute adresse de CSR sans champ (classe « uns », `rv32CsrRead`), ce qui
  n'est pas une valeur légale de `misa`. Aucun programme du système ne lit `misa`. Depuis `misa-fence`, le
  matériel et la spécification la lisent `0x40101100` (`MXL` = 1, I, M et U), écriture sans effet, et les preuves
  des CSR le couvrent ([misa-fence-cadrage.md](misa-fence-cadrage.md) §5). Le premier essai, `0x40001100` (sans
  le bit U), a montré que l'ancien `0xFFFFFFFF` ne concordait avec QEMU que par accident : le gestionnaire
  d'`arch_test.h` lit le bit H (hyperviseur) de `misa`, que QEMU 8.2 active par défaut. `scripts/arch-test.sh`
  lance donc QEMU sans H.

Aucun de ces constats n'est une divergence entre le Verilog et la spécification.

## 7. Ce que cela dit, et ce que cela ne dit pas

**Dit** : sur ces exécutions, le Verilog engendré, avec la RAM de `system.v`, retire exactement des instructions
que la spécification des théorèmes autorise. Il écrit les mêmes valeurs dans les registres et range les mêmes
octets aux mêmes adresses. Il lève les mêmes traps, fautes et interruptions, et produit la même sortie. C'est
une atténuation de T3, par co-simulation contre la spécification elle-même et non contre un modèle
indépendant. Sur 44 tests d'architecture (I, M et accès mal alignés), la spécification produit les mêmes
signatures que QEMU : atténuation de T2. Sur la suite `privilege`, le matériel prend les mêmes traps que QEMU
(`ecall`, `ebreak`, cibles mal alignées : cause, `mepc`, `mtval`).

La boucle se ferme sur la sortie. Le rejeu montre que le Verilog simulé suit, retrait par retrait, un calcul de
`exec_steps`. `KSpecRun.spec_run_output` démontre que tout calcul de `exec_steps` depuis l'image vérifiée n'écrit
qu'un préfixe du message. Le matériel le démontrait déjà par `KHwOut.hw_output` ; ici, c'est le programme même
que le pilote exécute (aux instances près) qui en hérite.

**Ne dit pas** :

- rien au-delà de ces exécutions : c'est un test, pas une preuve. Les lectures MMIO et les interruptions du
  timer ne sont pas couvertes, faute de comparateur dans la plateforme FE310 ;
- les registres que le matériel n'annonce pas sont contrôlés seulement par leurs effets, à la lecture
  suivante ou par le flot de contrôle ;
- la trace est lue sur des signaux internes du Verilog dont les positions de champs sont supposées par
  `verif/lab/tb_lab.v`. `scripts/lab-trace.py` les valide, et la concordance les confirme ;
- les lois de `map.ok` ne sont pas démontrées pour l'instance `PositiveMap`. Elle ne sert qu'au contrôle ;
- l'extraction de Rocq et le compilateur OCaml sont de confiance pour ce contrôle (T1).

## 8. Reproduire

Dans un clone construit (`scripts/j0-build.sh`, puis `scripts/mk-priv-bridge.sh` et `make` du dossier
`processor`, et le Verilog `hw/rtl/generated-iaddr12` pour les programmes aléatoires) :

```bash
scripts/spec-check.sh ~/risc-v
```

```bash
GEN_TRAP=1 scripts/spec-random.sh ~/risc-v 20 600 1
```

```bash
GEN=hw/rtl/generated-iaddr12 CODE_LIMIT=16384 SPEC_RUN=~/risc-v/tmp/spec/spec-run scripts/arch-test.sh
```

```bash
EXTS="I M privilege" MISALIGN=1 GEN=hw/rtl/generated-iaddr12 CODE_LIMIT=16384 SPEC_RUN=~/risc-v/tmp/spec/spec-run scripts/arch-test.sh
```

Avec la suite `privilege`, le script sort en échec à cause de `misalign-jal-01` (adresse absolue, §5) et des dix
tests hors du domaine de la spécification (`misa`, §6) : lire le bilan, pas seulement le code de sortie.

Le premier script rejoue `lab/traces/demo.trace` et `lab/traces/securite.trace` ; avec `STAMP=1`, il écrit dans chaque trace qui concorde la ligne d'en-tête `# spec …` qu'Aizelin Lab affiche. On peut aussi lui passer
d'autres traces en arguments. Il construit aussi `spec-run` dans `tmp/spec`. Le deuxième construit le pilote par
le premier, sauf si `SC` donne un pilote déjà construit, et rejoue les graines demandées. Le troisième exécute
riscv-arch-test sur le matériel, QEMU et la spécification (prérequis : `riscv64-unknown-elf-gcc`,
`qemu-system-riscv32`, le dépôt de tests dans `~/arch/riscv-arch-test`).

## 9. Pièges

- `Memory.load_bytes` de riscv-coq est une **notation** (`fun m a => match load_Z m a n with …`), pas une
  constante. Un motif `context [Memory.load_bytes …]` ne trouve rien après réduction : détruire
  `coqutil.Map.Memory.load_Z m a n`.
- Après `Require Import riscv.Platform.MetricRiscvMachine`, `withRegs`, `withMem`, etc. désignent les versions
  sur `MetricRiscvMachine`. Écrire `RiscvMachine.withMem`, `MinimalMMIO.updatePc`.
- `FE310_mmio` est une instance globale (`Hint Resolve`) : sans `Context {mmio_spec}`, `interpret_action` la
  prend.
- OCaml : sans l'interface, les valeurs extraites non utilisées gardent un type faible et le module est
  refusé. Avec elle, seule `coq_Monad_free` pose problème (voir §3).
- Les `.hex` de `gen.py` n'ont que la longueur du programme ; `lab-trace.py` attend 8 192 lignes par voie.
  `scripts/spec-random.sh` les complète par des zéros, ce que la RAM de `system.v` contient de toute façon.
- riscv-arch-test, suite `privilege` : passer les `def X=True` de `RVTEST_CASE` en `-D` (sinon pas de
  gestionnaire de trap), compiler avec `-march=rv32im_zicsr`, lancer QEMU sans C. Le modèle de test du dépôt
  imprime la signature depuis `RVMODEL_HALT` : un test qui ne l'atteint pas n'en produit aucune.
- Choisir l'issue au premier accord, avec un seul retrait d'avance, ne suffit pas : une interruption et un trap
  mènent au même pc. Garder toutes les issues, mais n'essayer l'interruption du timer qu'en dernier recours
  (voir §4) ; `SPEC_DEBUG=1` affiche l'ensemble quand il a plus d'un état.

**Vérifié depuis un clone neuf, premier palier** (`~/risc-v-fresh12`, commit `7497ea2`) : `scripts/mk-priv-bridge.sh` installe `SpecExec.v` dans `processor/`, `make` incrémental du dossier `processor` (rc=0, seul `SpecExec.vo` construit), puis `scripts/spec-check.sh` : les trois `Print Assumptions` donnent `functional_extensionality_dep` seulement, les deux traces concordent (7 min). Fusionné dans `main`.

**Vérifié depuis un clone neuf, second palier** (`~/risc-v-fresh12`, commit `65514f6`) : `scripts/mk-priv-bridge.sh`, `make` incrémental du dossier `processor` (rc=0 ; seul `SpecExec.vo` reconstruit, au premier passage sur `c9e3574`, le commit suivant ne changeant que le pilote), `scripts/spec-check.sh` (six `Print Assumptions` : `functional_extensionality_dep` seulement ; les deux traces concordent, rangements comparés au bus compris, 7 min), puis `scripts/spec-random.sh` sur les cinq variantes, 20 graines chacune : 100 / 100 concordent, 2 états suivis au plus (6 min). Fusionné dans `main`.

**Vérifié depuis un clone neuf, troisième palier** (`~/risc-v-fresh12`, commit `3a09aa4`) : `scripts/mk-priv-bridge.sh`, `make` incrémental du dossier `processor` (rc=0), construction de `spec-check` et `spec-run` par `scripts/spec-check.sh`, puis `scripts/arch-test.sh` avec `SPEC_RUN` : 38 signatures identiques à QEMU sur le matériel et sur la spécification, 9 tests ignorés (4 min). Fusionné dans `main`.

**Vérifié depuis un clone neuf, quatrième palier** (`~/risc-v-fresh12`, commit `515223a`) : construction de `spec-run`, puis `EXTS="I M privilege" MISALIGN=1 scripts/arch-test.sh` avec `SPEC_RUN` : matériel = QEMU sur 53 tests sur 54, spécification = QEMU = matériel sur 44, 10 tests hors du domaine de la spécification (4 min). Fusionné dans `main`.

**Vérifié depuis un clone neuf, ligne « # spec » d'Aizelin Lab** (`~/risc-v-fresh12`, commit `eb6ab07`) : `STAMP=1 scripts/spec-check.sh` sur des copies des deux traces privées de leur ligne `# spec` : les traces produites sont identiques octet pour octet à celles du dépôt (7 min). Fusionné dans `main`.
