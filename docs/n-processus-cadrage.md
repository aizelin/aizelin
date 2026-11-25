# N processus — cadrage (2026-11-25)

**Français** · [English](n-processus-cadrage.en.md)

Projet 7 : noyau et théorèmes finaux pour N processus au lieu de 2. Cadrage seul : aucune preuve n'est touchée. Relevé par `grep` ciblés sur `main` (2e21599).

## 1. Où le « 2 » est codé en dur
**Déjà générique.** `Kernel.v` : `kernel_trap` lit `np` en mémoire (`cur+4`), tourniquet `(p+1) mod np`, contextes de 144 octets à `cbase + 144·p`. `AbsKernel.v` (non-interférence), `KIso.v`, `KChain*.v` : paramétrés par `Params` (`pr_npn`, `Stat P` : `0 < npn`, `length doms = npn`, contextes disjoints du stub). `kernel_trap_compiled` ne change donc pas.
**En dur** (fichier → nature) : `scripts/mk-image.py` : `NP, NE = 2, 2`, `PARTS = [0x2000, 0x3000]`, `SNIP = [0x60, 0x9C]`. `sw/boot/boot.s` : PMP du producteur, plan mémoire. `sw/user/*.ld`, `producer.c`, `consumer.c` : partitions et endpoint 0.
- `KImageStat.imgP` : `npn = 2`, `doms [0;1]`, `srcs [0;1]`, `dsts [1;0]`, `disj_ok` pour `p < 2` ; `KImage*`, `KImageLayout`, `KImageMem` : adresses (contextes 0x840–0x960, files 0xA00, tables 0xA40–0xA60).
- Identité d'un processus = plage de pc, coupée à 0x3000 : `KUCon.PcCfg`, `KernelUSys.PmpPc` et `USt3`, `KChain8.CtxAll`, `KernelPmpSnip.cfg_of_snip` / `snip_addr` (test sur 0x60), `cfgP0` / `cfgP1`. 34 fichiers de `kernel/`, `priv/`, `user/` citent 0x2000, 0x3000, `cfgP*` ou 0x9C ; 55 dans `compcert-bridge/`.
- PMP par processus (C4c) : `KernelPmpProc`, `KernelPmpSnip` (749 lignes) : deux routines de 15 mots à 0x60 et 0x9C. La zone libre [0x5C, 0x100) n'en contient pas une troisième (0xD8–0x114 recouvre `trap_entry` à 0x100).
- Programmes : `KernelUProd` (552 lignes), `KernelUCons`, `KernelUT`, `KernelUSys`, `KernelUSysR` : un `UT_*` par binaire et par adresse ; `RamOnly c` et `OwnSt c` : pile [0x4000, 0x6000) ou [0x6000, 0x8000), binaires en `c`. Sortie : `KOut.v` (`img_npn = 2`, automate A–F producteur puis consommateur, mesure `mu` de 1 à 4 phases), `KLive`, `KHwOut`, `KHwLive`.
- Théorèmes finaux : `hw_system` (`KHw`), `hw_system_iso/ni/abs/sys`, `hw_output`, `hw_output_live`, `system_from_reset_C` (`KFinalC`) sont énoncés sur `imgP`, non sur un `P` quelconque. `Stat2` (`KChain8`) impose en outre le message et les deux binaires. T8 : 20 fichiers avec `HnP : pr_npn P = 2`, hypothèse `cfg_of_snip cur <> cfg_of_snip suivant` ; `T8End.v` : « plus de deux processus non traité ».

## 2. Ce qu'il faut généraliser
- Une table processus → programme (adresse d'entrée, routine PMP, pile, région propre) à la place des plages de pc : `PcCfg`, `PmpPc`, `USt3`, `CtxAll`, `cfg_of_snip` indexés par `p`.
- PMP : le matériel n'a que 4 entrées TOR, mais la routine les réécrit à chaque sortie du noyau. Elles bornent donc ce que voit un processus (2 régions disjointes, 3 si contiguës), pas N. Mot 0 du contexte = adresse de routine : une routine par processus (zone à déplacer) ou une routine unique lisant sa table (le contexte n'a que 3 mots libres : 0, 33, 34).
- Isolation : `RamOnly`, `OwnSt`, `high_of_dyn`, `NIPhase` : « les autres » devient tout `q ≠ p` ; un contrat `UCon` par programme.
- Ordonnancement : le tourniquet est déjà démontré pour `np` quelconque ; la mesure de vivacité `mu` croît avec N (jusqu'à N phases par écriture). Sortie : le message dépend de l'ensemble de programmes. Pour N quelconque, seuls l'isolation et l'ordonnancement s'énoncent ; la sortie ne s'énonce que pour une famille de programmes fixée.
- Bornes réelles de N : RAM de 32 Kio (noyau et données sous 0x2000, code 4 Kio par programme, piles de 8 Kio : N = 3 exige des piles plus petites, N > 4 exige une RAM plus grande, donc T6 et `system.v`) ; contextes dans [0x840, 0xA00) : 3 au plus sans déplacer les files ; zone des routines PMP : 2.

## 3. Étapes (jours de travail, calés sur C4c, C6, C7 : environ 1 jour chacun ; T8 : 10 jours)
0–1. Tests sans preuve, disposition à N = 3 et `Stat` : faits (§5).
2. Identité par table : `PcCfg`, `PmpPc`, `CtxAll`, `cfg_of_snip`, routines PMP (4–5 j ; la couche `processor` se recompile entièrement).
3. `UT` du troisième programme (1–2 j pour `yield` ; 4–5 j pour un relais producteur → relais → consommateur, qui change aussi `consumer.c`).
4. Isolation et non-interférence : `RamOnly`, `KIsoMem`, `KHwIso`, `KHwNI` (4–5 j).
5. Sortie : automate `KOut`, `mu`, `KLive`, `KHwOut`, `KHwLive` (4–6 j).
6. Théorèmes finaux, T8, `tcb.md`, vérification en clone neuf (une à deux reprises, 1 à 12 h chacune) (5–8 j).

Total N = 3 : 22–32 jours de travail, avec des sous-sessions en parallèle 3–5 semaines. T8 : 5–8 j de plus si le consommateur est rejoué sur des tours à trois processus ; sinon l'écart est nommé dans `tcb.md`. **Risque principal.** L'identité du processus lue dans le pc et les `UT_*` par binaire : un seul changement (table) touche environ 90 fichiers et invalide la couche `processor`. Second risque : l'automate de sortie et T8 supposent que le successeur du producteur est le consommateur.

## 4. Recommandation
N = 3 d'abord, avec un troisième processus trivial (`yield`) : il force la table, la PMP par indice, l'isolation et le tourniquet sans toucher aux binaires prouvés ni à la sortie. Écrire dès cette étape les définitions indexées par `p` (non par « 0 ou 1 »), pour que N quelconque ne demande plus que des paramètres et une RAM plus grande. Un relais (N = 3 avec flux réel) vient ensuite, séparément. N quelconque d'emblée est écarté : la sortie et T8 ne s'y énoncent pas, et le gain d'isolation est le même.

## 5. Étapes 0 et 1 : résultats (2026-11-25, branche `n3-etape0`)
Image à trois processus sans recompiler Coq : `mk-image.py --n3` repart de `KImageWords.v` (noyau, amorce, deux programmes inchangés), porte `np` à 3, ajoute le processus 2 (`sw/user/idle.s` : boucle `ecall`) et change une immédiate de la routine du processus 1. Contrôles : `scripts/nproc-check.py` (interpréteur de `image-emu.py`), `scripts/nproc-sim.sh` (Verilator, RTL d'`isa-conf2`), `proofs/kernel/KImageStat3.v` (nouveau, rien d'existant modifié).
- Disposition : noyau, stubs, routines PMP 0 et 1 : 0x0–0x7C0 (inchangés) ; routine PMP 2 : 0x7C0–0x800 ; `cur`/`np` 0x800, contextes 0x840–0x9F0, files 0xA00, tables 0xA40–0xA68, pile du noyau 0x1000–0x1820. Code R-X : processus 2 0x1C00–0x1E00, 0 0x2000–0x3000, 1 0x3000–0x4000. Piles RW : processus 0 0x4000–0x6000, 2 0x6000–0x7000, 1 0x7000–0x8000 (puis le port) : tout rangement du mode U est au-dessus de `lo = 0x4000`. Seul changement aux deux routines existantes : `pmpaddr2` du processus 1, 0x6000 → 0x7000.
- Tourniquet 0, 1, 2, 0, … sur 2 144 `ecall`, sortie = message répété (Verilator, 3 M cycles : 490 caractères contre 703 à deux processus), aucune autre trappe. PMP : sur toute la RAM, par mots et pour R, W, X, chaque processus n'a que ses régions (0 écart), régions RW disjointes, accès réussis tous dans la région du processus. Variante `hostile.s` (14 accès interdits par tour) : 239 fautes de cause 5, 429 de cause 7, rien d'écrit hors région, sortie correcte (RTL aussi).
- `KImageStat3` (pc2, rocq-guard, sans axiome) : `Stat2 imgP3` (`np = 3`), régions de la disposition deux à deux disjointes, régions PMP RW disjointes des codes R-X et au-dessus de `lo`, noyau sous 0x7C0. Écarts : le noyau traite une faute d'accès comme un `yield` qui saute l'instruction (`mepc + 4`), hors de `TrapAny` ; le consommateur garde RW sur [0x7000, 0x10013000) ; `Rexec` n'a pas encore le code du processus 2 ni sa routine ; SpecExec et QEMU non faits.
Étape 2 (preuves), dans l'ordre :
1. Table processus → programme : `PcCfg`, `PmpPc`, `USt3`, `CtxAll`, `cfg_of_snip`, `snip_addr` indexés par `p` (aujourd'hui : pc < 0x3000 ou non) ; `boot.s` et `KernelBoot` inchangés.
2. `RuserCode`, `RsnipK`, `Pcode` (donc `Pcode_below`, `Pcode_avoid`, `UEnv_of_Dyn`) : ajouter le code 0x1C00 et la routine 0x7C0 ; `KernelPmpSnip` (processus 1 : RW dès 0x7000) ; la couche `processor` se recompile.
3. `UT` du processus 2 (boucle `yield`) dans `KernelUSys` ; `PmpPc` à trois cas ; `RamOnly` / `OwnSt` à trois piles.
4. `imgP` → `imgP3` dans `KOut`, `KIsoMem`, `KHwIso`, `KHwNI`, `KFinalC` ; automate de `KOut` pour l'ordre 0, 1, 2 et mesure `mu` jusqu'à 6 phases.
5. Noyau : rien (`kernel_trap_compiled` inchangé) ; T8 : rondes à trois processus (`Hdiff`, `HnP`) ou écart nommé.
