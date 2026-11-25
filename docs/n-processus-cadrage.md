# N processus — cadrage (2026-11-25)

**Français** · [English](n-processus-cadrage.en.md)

Projet 7 : noyau et théorèmes finaux pour N processus au lieu de 2. Cadrage seul : aucune preuve n'est touchée. Relevé par `grep` ciblés sur `main` (2e21599).

## 1. Où le « 2 » est codé en dur

**Déjà générique.** `Kernel.v` : `kernel_trap` lit `np` en mémoire (`cur+4`), tourniquet `(p+1) mod np`, contextes de 144 octets à `cbase + 144·p`. `AbsKernel.v` (non-interférence), `KIso.v`, `KChain*.v` : paramétrés par `Params` (`pr_npn`, `Stat P` : `0 < npn`, `length doms = npn`, contextes disjoints du stub). `kernel_trap_compiled` ne change donc pas.

**En dur** (fichier → nature) :
- `scripts/mk-image.py` : `NP, NE = 2, 2`, `PARTS = [0x2000, 0x3000]`, `SNIP = [0x60, 0x9C]`. `sw/boot/boot.s` : PMP du producteur, plan mémoire. `sw/user/*.ld`, `producer.c`, `consumer.c` : partitions et endpoint 0.
- `KImageStat.imgP` : `npn = 2`, `doms [0;1]`, `srcs [0;1]`, `dsts [1;0]`, `disj_ok` pour `p < 2` ; `KImage*`, `KImageLayout`, `KImageMem` : adresses (contextes 0x840–0x960, files 0xA00, tables 0xA40–0xA60).
- Identité d'un processus = plage de pc, coupée à 0x3000 : `KUCon.PcCfg`, `KernelUSys.PmpPc` et `USt3`, `KChain8.CtxAll`, `KernelPmpSnip.cfg_of_snip` / `snip_addr` (test sur 0x60), `cfgP0` / `cfgP1`. 34 fichiers de `kernel/`, `priv/`, `user/` citent 0x2000, 0x3000, `cfgP*` ou 0x9C ; 55 dans `compcert-bridge/`.
- PMP par processus (C4c) : `KernelPmpProc`, `KernelPmpSnip` (749 lignes) : deux routines de 15 mots à 0x60 et 0x9C. La zone libre [0x5C, 0x100) n'en contient pas une troisième (0xD8–0x114 recouvre `trap_entry` à 0x100).
- Programmes : `KernelUProd` (552 lignes), `KernelUCons`, `KernelUT`, `KernelUSys`, `KernelUSysR` : un `UT_*` par binaire et par adresse ; `RamOnly c` et `OwnSt c` : pile [0x4000, 0x6000) ou [0x6000, 0x8000), binaires en `c`.
- Sortie : `KOut.v` (`img_npn = 2`, automate A–F producteur puis consommateur, mesure `mu` de 1 à 4 phases), `KLive`, `KHwOut`, `KHwLive`.
- Théorèmes finaux : `hw_system` (`KHw`), `hw_system_iso/ni/abs/sys`, `hw_output`, `hw_output_live`, `system_from_reset_C` (`KFinalC`) sont énoncés sur `imgP`, non sur un `P` quelconque. `Stat2` (`KChain8`) impose en outre le message et les deux binaires.
- T8 : 20 fichiers avec `HnP : pr_npn P = 2`, hypothèse `cfg_of_snip cur <> cfg_of_snip suivant` ; `T8End.v` : « plus de deux processus non traité ».

## 2. Ce qu'il faut généraliser

- Une table processus → programme (adresse d'entrée, routine PMP, pile, région propre) à la place des plages de pc : `PcCfg`, `PmpPc`, `USt3`, `CtxAll`, `cfg_of_snip` indexés par `p`.
- PMP : le matériel n'a que 4 entrées TOR, mais la routine les réécrit à chaque sortie du noyau. Elles bornent donc ce que voit un processus (2 régions disjointes, 3 si contiguës), pas N. Mot 0 du contexte = adresse de routine : une routine par processus (zone à déplacer) ou une routine unique lisant sa table (le contexte n'a que 3 mots libres : 0, 33, 34).
- Isolation : `RamOnly`, `OwnSt`, `high_of_dyn`, `NIPhase` : « les autres » devient tout `q ≠ p` ; un contrat `UCon` par programme.
- Ordonnancement : le tourniquet est déjà démontré pour `np` quelconque ; la mesure de vivacité `mu` croît avec N (jusqu'à N phases par écriture).
- Sortie : le message dépend de l'ensemble de programmes. Pour N quelconque, seuls l'isolation et l'ordonnancement s'énoncent ; la sortie ne s'énonce que pour une famille de programmes fixée.
- Bornes réelles de N : RAM de 32 Kio (noyau et données sous 0x2000, code 4 Kio par programme, piles de 8 Kio : N = 3 exige des piles plus petites, N > 4 exige une RAM plus grande, donc T6 et `system.v`) ; contextes dans [0x840, 0xA00) : 3 au plus sans déplacer les files ; zone des routines PMP : 2.

## 3. Étapes (jours de travail, calés sur C4c, C6, C7 : environ 1 jour chacun ; T8 : 10 jours)

0. Tests sans preuve (1–2 j) : `mk-image.py` à N = 3, troisième programme en assembleur (boucle `yield`, domaine 2 sans endpoint) ; démo Verilator, SpecExec, Lab, QEMU, `check-image.py` ; contrôle des régions PMP disjointes ; `Stat` de la nouvelle `imgP` par `vm_compute` ; borne de cycles par tour.
1. Image et `Stat` à N = 3 : `KImage*`, disposition, routines PMP déplacées (3–4 j).
2. Identité par table : `PcCfg`, `PmpPc`, `CtxAll`, `cfg_of_snip`, routines PMP (4–5 j ; la couche `processor` se recompile entièrement).
3. `UT` du troisième programme (1–2 j pour `yield` ; 4–5 j pour un relais producteur → relais → consommateur, qui change aussi `consumer.c`).
4. Isolation et non-interférence : `RamOnly`, `KIsoMem`, `KHwIso`, `KHwNI` (4–5 j).
5. Sortie : automate `KOut`, `mu`, `KLive`, `KHwOut`, `KHwLive` (4–6 j).
6. Théorèmes finaux, T8, `tcb.md`, vérification en clone neuf (une à deux reprises, 1 à 12 h chacune) (5–8 j).

Total N = 3 : 22–32 jours de travail, avec des sous-sessions en parallèle 3–5 semaines. T8 : 5–8 j de plus si le consommateur est rejoué sur des tours à trois processus ; sinon l'écart est nommé dans `tcb.md`.

**Risque principal.** L'identité du processus lue dans le pc et les `UT_*` par binaire : un seul changement (table) touche environ 90 fichiers et invalide la couche `processor`. Second risque : l'automate de sortie et T8 supposent que le successeur du producteur est le consommateur.

## 4. Recommandation

N = 3 d'abord, avec un troisième processus trivial (`yield`) : il force la table, la PMP par indice, l'isolation et le tourniquet sans toucher aux binaires prouvés ni à la sortie. Écrire dès cette étape les définitions indexées par `p` (non par « 0 ou 1 »), pour que N quelconque ne demande plus que des paramètres et une RAM plus grande. Un relais (N = 3 avec flux réel) vient ensuite, séparément. N quelconque d'emblée est écarté : la sortie et T8 ne s'y énoncent pas, et le gain d'isolation est le même.
