# Latence d'interruption — cadrage (2026-11-26)

**Français** · [English](latence-irq-cadrage.en.md)

> Cadrage daté du 2026-11-26, antérieur au port des interruptions : l'image autorise désormais l'interruption du minuteur, `KHw*`, `KHwProg` et `KSafeN` sont exclus du build ; état actuel : [tcb.md](tcb.md), T16.

Projet 17 : borne prouvée, en cycles d'horloge, entre l'assertion de l'IRQ du minuteur et la première instruction du gestionnaire (puis la reprise du processus). Cadrage seul : aucune preuve touchée. Relevé par `grep` sur `main` (e166233).

## 1. Ce qui existe
- Bornes de cycles : `KBoundSys`, `KBoundDischarge`, `KSafeN` (caractère écrit en `12 (17 + Bk)` pas à N = 3, `Bk` = 3 103 pas de noyau, image sans interruptions) ; `KHwCycles.hw_char_cycles` (9 cycles par pas) sous `Hgap_K`, `Hcyc_mono`, `cyc` (T3).
- Borne matérielle : `verif/formal/top_gap_props.v` (`full_gap_prove`) : un retrait tous les 9 cycles (`f_gap ≤ 8`) dans `mkTop.v` avec le vrai `system.v`, hors adresses non servies (`f_lost`).
- Progrès du pipeline (T14.2–T14.5) : `KHwProg.p4mm_output_progress` ; `irqSample` = règle `Nondet`, hors retraits (`retiring`).
- Interruptions co-simulées (Lab, `scripts/irq-async.sh`) : 208/208, 330/330, 416/416 exécutions concordent avec la spécification ; l'interruption remplace l'instruction au retrait, sauf chargements et rangements (le matériel les laisse finir : 3 à 33 cycles après le fil). `PrivPlatform.sat_step_irq` autorise ces deux issues.

## 2. Ce qui manque
- **Les théorèmes excluent l'interruption.** Le fil du minuteur est un oracle, la machine ombre a `IrqOff` (`KHwCycles`, `KHw.hinv_step`) ; `tcb.md` : `mip.MTIP` se lit 0 côté Sail. L'image n'ouvre jamais les interruptions (`boot.s` : `mstatus = 0` avant `mret`, pas de `mie`) : il n'y a pas de gestionnaire d'IRQ. À vérifier : le noyau traite toute trappe comme un `yield` (`mepc + 4`) ; pour une interruption cela sauterait l'instruction interrompue.
- Modèle du temps du pipeline : `retb` dit « au moins un retrait en 9 cycles », rien sur **quelle** instruction est prise ni quand `irqSample` tire : le retard fil → prise n'est pas borné dans Rocq (mesuré 3 à 33 cycles en simulation).
- Plus long chemin masqué : une interruption n'est prise ni pendant un gestionnaire (MIE = 0, prise dès `mret`) ni sous un trap en cours : latence = fin du gestionnaire courant (noyau ≤ `2 466 + 133 · capn` pas, mesuré ≤ 331) + entrée 42 + tremplin 9.
- `mulh`/`div` : combinatoires en un cycle (M, J3a), donc 1 cycle de retrait ; la borne reste valable tant que le matériel ne change pas. Un diviseur multi-cycle (piste de fréquence) ajouterait un cale à modéliser.
- Chargements/rangements : latence mémoire non bornée par l'énoncé tant que `f_lost` ; l'interruption attend leur fin.

## 3. Énoncé visé
Pour toute trace de `p4mm` d'état chargé, avec `MIE = 1` (ou `MPIE = 1` en U) et le fil `mtip` levé au cycle `c` : il existe `d` avec `c < d ≤ c + L` tel que le pas retiré au cycle `d` est le premier du gestionnaire (`pc = mtvec`, `mcause = 0x80000007`, `mepc` = instruction interrompue). `L = L_pipe + L_masque` : `L_pipe` (matériel : vidange de pipeline, au plus un chargement ou un rangement en cours) et `L_masque` = 9 · (plus long chemin sans interruption, en pas de spécification). Forme : composition d’une partie logicielle Rocq (plus long chemin masqué, `runsToN`) et d'une partie matérielle SymbiYosys (`mtip` levé ⇒ trap pris sous `L_pipe` cycles), composées comme `hw_char_cycles`. Variante de reprise : le processus reprend au plus `L + coût du noyau` plus tard.

## 4. Étapes (jours de travail, calés sur T14.3–T14.5)
1. Mesure en simulation (§6) et décision de conception : le noyau ouvre `MTIE`/`MIE` en U, ou un programme dédié. Image et `boot.s` changent : `KImage*`, `KernelBoot` se recompilent (3–5 j).
2. Spécification : gestionnaire d'IRQ du noyau (cause lue, `mepc` sans `+ 4`), preuve de non-interférence conservée sans `IrqOff` (7–10 j ; `HInv*`, `IrqOff` sont partout).
3. Partie matérielle : propriété « prise d'interruption sous `L_pipe` cycles » sur `mkTop.v`, avec contre-épreuve (4–6 j ; la mémoire non servie `f_lost` doit être exclue).
4. Plus long chemin masqué en pas, puis composition en cycles (5–8 j).
5. `tcb.md`, clone neuf, docs bilingues (3–5 j).
Total : 22–34 jours de travail (4–6 semaines en parallèle), conforme à l'estimation du projet.

## 5. Risque principal
Les invariants `IrqOff`/`HInv*` sont dans les théorèmes finaux (`hw_system*`, `hw_output*`) : les retirer rouvre l'isolation et la sortie avec des interruptions (pas du noyau décalés, `mepc`). Second : la borne de `L_pipe` dépend de la latence des chargements, qui n'est bornée que hors `f_lost`.

## 6. Mesure préalable (sans preuve)
Verilator sur `verif/lab/tb_lab.v` (`+mtimecmp`, `scripts/irq-async.sh`, `nproc-sim.sh`) : programme `async-u` (U sous PMP), fil levé à chaque cycle N d'un tour ; histogramme du délai fil → premier mot du gestionnaire, par classe d'instruction en cours (ALU, `mulh`/`div`, saut, chargement, rangement, trap) ; maximum, médiane, queue. Coût : ½ jour de script ; la campagne de 416 exécutions fait déjà ce balayage, il suffit de relever le délai.

### Résultat (2026-11-26, `scripts/irq-latence.sh`, `verif/latence/histogramme.txt`)
- `async-u`, Verilog figé de `verif/formal/gen` : 416 exécutions (fil de N = 1361 à 1776, deux tours), délai fil → retrait du premier mot du gestionnaire (`mcause` bit 31) : **maximum 73 cycles**, médiane 38, p99 72 ; sans contrôle contre la spécification.
- Par classe en cours : ALU 4–73, branchement 13–15, chargement 9–12, `div` 9–11, `mul` 9–71, rangement 65–70, faute/`ecall` 64–72 ; pendant le gestionnaire de trap (332 cas sur 416) 11–69 (interruption prise dès `mret`).
- Les 33 cycles du cadrage mesuraient le fil → retrait remplacé ; fil → gestionnaire ajoute entrée et tremplin (≈ 40 de plus) : `L_pipe` visé ≥ 73 sur ce programme, à confirmer par d'autres.
- Cause des maxima de `async-u` (isolée) : ce n'est pas l'instruction en cours mais le trap qui la suit. Distance au prochain trap : +1 (l'instruction est le trap) 64–72, +2 64–71, +3 71–73 ; sans trap proche 9–15 ; la faute PMP ou l'`ecall` est pris d'abord (MIE = 0 en M) et l'interruption l'est dès le `mret` de ce gestionnaire (≈ 60 cycles). Aucun rangement ni chargement permis n'est en cause.
- Second programme `async` (`verif/irq-async/async.s`, mode M, sans faute ni trap, `verif/latence/histogramme-async.txt`) : 208 exécutions, **maximum 39**, médiane 10, p99 38. Les maxima tombent sur les rafales d'accès mémoire consécutifs (`0x40`–`0x50` : `addi`, `sw`, `lw`, `lbu`, `sb`, puis `lh`, `sh`) : 37–39, 31–36, 27–30, 23–26, 17–22 cycles, soit ≈ 4 à 5 cycles par accès restant jusqu'à la première instruction non mémoire ; l'interruption attend la fin de la rafale. Hors rafale 8–15.
- `L_pipe` visé : 39 cycles de rafale mémoire (ici 6 accès consécutifs, plus long dans une rafale plus longue) ; le chemin par faute (≈ 73) relève de `L_masque` (gestionnaire en cours), non de `L_pipe`.
- Limite : deux programmes, un tour de pas 1 (`async-u` deux tours), pas de chargement lent (`f_lost` exclu) ; la borne de rafale est à confirmer par une propriété formelle (`L_pipe` dépend de la longueur de la rafale).

## 7. Recommandation
Lancer d'abord §6 (½ jour) : le maximum observé fixe `L_pipe` visé et dit si l'écart de 33 cycles vient des chargements. Puis étape 1 avec un seul processus de test ouvrant `MTIE`, noyau inchangé ; ne toucher à `IrqOff` qu'après décision sur la forme de l'énoncé (non-interférence avec interruptions : décision du propriétaire du projet).

Phase 1 de la non-interférence avec interruptions (observation, gestionnaire, énoncé visé, estimation) : `irq-noninterference-cadrage.md`.
