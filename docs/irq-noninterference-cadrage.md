# Non-interférence avec interruptions — phase 1 (2026-11-27)

**Français** · [English](irq-noninterference-cadrage.en.md)

Choix initial (option b) : prouver l'isolation et la sortie **avec** les interruptions du minuteur, donc retirer à terme `IrqOff`. Phase 1 : observation, spécification du gestionnaire, énoncé visé, preuves à rouvrir. Aucun théorème ni fichier Rocq modifié ; l'image vérifiée est inchangée. Suite : `docs/latence-irq-cadrage.md` (borne de latence).

## État (2026-11-27)
Décision de l'utilisateur : option (a) tir unique d'abord, puis (b) périodique. Travail sur la branche `irq-phase2`, par paliers du tableau § 5 ; chaque palier vérifié puis fusionné dans `main`.
- **Palier 1 fait** (build sur la machine de calcul secondaire, `Print Assumptions` : « Closed under the global context », aucun axiome) : `proofs/kernel/KTrapIrq.v` définit `kernel_trap_i` (lit `mcause` en `ctx + 132` ; cause synchrone : appelle `kernel_trap` inchangé ; interruption : `mepc` intact, pas d'appel système, tourniquet) et démontre `kernel_trap_i_ok` : sa spécification est la disjonction du § 2 (`ctxs_irq` : contextes et files inchangés, ou `ctxs_trap` + `agree_abs` comme `kernel_trap`), borne `nb k' ≤ 20 + capn` (à resserrer). Ajouté à `scripts/kernel-build.sh`. `kernel_trap` et l'image vérifiée sont inchangés ; `boot.s` n'est pas encore modifié (avec l'image : palier « Image »).
- **Vérification de `main` 3ea99b4** en clone neuf sur la machine de calcul secondaire (`processor` réutilisé : `proofs/priv`, `patches`, `env` inchangés depuis e166233) : `kernel-build.sh` rc 0, 76 `.vo`, `KTrapIrq` compris. Constat : le bloc `Print Assumptions` de `kernel-build.sh` était cassé par la fusion du palier 1 (espace perdu dans `KIso KChain`) ; corrigé, bloc rejoué (voir ci-dessous).
- **Palier 2, partie additive** (build sur la machine de calcul secondaire, un seul axiome : `functional_extensionality_dep`, comme `tramp_correct`) : `proofs/priv/KernelTrampIrq.v` (`tramp_irq_prog` : le tremplin plus `csrw mie, zero` avant le saut, 10 instructions, `jal_imm` à diminuer de 4 ; `tramp_irq_correct` : mêmes registres qu'avant, `mie` ← 0) et `proofs/priv/KernelBootIrq.v` (`boot.s` armant `MTIE`/`MPIE` : le dernier mot `csrw mstatus, zero` et le `mret` deviennent un saut en 0xd8 vers `li t0,0x80 ; csrw mie,t0 ; csrw mstatus,t0 ; mret` ; `boot_irq_correct`, 26 pas, état final exprimé par `exec_list`/`csr_set`). Choix : `csrw mie, zero` est inconditionnel (toute entrée dans le noyau, pas seulement sur interruption) : même effet, une instruction sans branche. Fichiers ajoutés à `scripts/mk-priv-bridge.sh` ; rien n'est branché dans l'image ni dans la chaîne (`KImage*`, `KChain*`, `static_ok` inchangés).
- Reste (palier 2) : brancher le tremplin et `boot.s` dans l image (`static_ok`, `KImage*`), recompilation (`KCompile`, `KChain*`), pas utilisateur avec `irq_entry`, `HInvI` et variantes, vivacité, `tcb.md`.
- **Palier 3, en cours (branche `irq-phase2`, non fusionné ; build sur la machine de calcul secondaire, clone `~/irq-work`)** : tremplin et `boot.s` branchés dans l'image. Fait et compilé : `KernelTramp` (10 instructions, `csrw mie, zero`, `jal` 860, `hclr`), `KernelMT2`/`MT2N`, `KernelBoot` (22 mots, `jal` en 0xd8, bloc final `li t0,0x80 ; csrw mie ; csrw mstatus ; mret` ; `hboot` explicite, `hfirst` avec `MIE = 1`), `KernelBootRT`/`BootN` (régénéré par `mk-bootn.py`) ; `sw/boot/boot.s`/`boot.ld`/`demo.sh`/`mk-image.py`/`check-image.py`/`check-boot.sh` (rejoué : OK, 22 + 4 mots) ; `KImageWords.v` régénéré (build-user, `mk-image.py`, `--n3`, `hex-to-coq.py` ; différences avec l'ancien : mots 21-22 et 54-57 de l'amorce, mot du `csrw mie` et du `jal` du tremplin) ; `KChain` à `KChain8`, `KImage*`, `KRTEmbed`, `KSafeImg`, `KRTEmbedQ`/`QN`, `KChain9`, `KFinal`, `KReset`, `KFinalC` compilent. Le `make processor` complet (Kami compris) passe.
- **Palier 3, ce qui échoue** : `KHwIrq.static_ok` (« aucun mot exécutable n'écrit `mie` ») est maintenant faux : deux écritures, l'amorce en 0xdc et le tremplin en 0x270. À faire : `HInvI`, les neuf variantes du pas ombre (`KHw*`, `KChain10`, `KOut`...), les théorèmes finaux, les fichiers `T8*` (après la fusion de t8-suite), puis `KCycleN`/`KSafeN`/`KBound*` (comptes +1 déjà propagés dans les sources) et `tcb.md`.
- **Palier 3, relecture avant `HInvI` (2026-11-27 ; `irq-phase2` rebasée sur `main` 2f3abc7, sans conflit)** : (1) le noyau de l'image est toujours `kernel_trap` (aucun usage de `kernel_trap_i` hors `KTrapIrq`) : tant que `KCompile`, `KChain*`, `KKernelCost` et `KImageWords.v` ne passent pas à `kernel_trap_i`, une interruption saute encore une instruction. (2) Le pas permissif `sat_step_irq` rend `static_ok` et `MieOk` inutiles : la preuve doit traiter une interruption prise à tout instant en mode U, quel que soit `mie`. Reste nécessaire : `MIE = 0` en mode M (aucune écriture de `mstatus` hors `mret` et amorce ; à ajouter à `Good2`). (3) Le travail réel : `Good2` avec `MIE = 0`, `UT` avec une issue `irq_entry` (postcondition : état d'entrée de trap de cause 2^31 + 7, `mepc` = pc utilisateur non retiré, registres et mémoire d'un état atteint par des pas utilisateur confinés), phase à une seule action `Compute` (`ctxs_irq`), `SysInvI` sur `XSI`, puis `HInvI` et ses variantes. Non commencé.

## 1. Le noyau actuel traite une interruption comme un `yield` fautif
Lecture : `kernel_trap` (`proofs/kernel/Kernel.v`) ne lit jamais `mcause`. Il avance toujours le `mepc` sauvé (contexte + 128) de 4, décode `a7`/`a0` du processus comme un appel système (`decode` : `Send`/`Recv` si `a7 ∈ {1, 2}`), puis passe au processus suivant. `ctxs_trap` le dit : « le processus reprend 4 octets après son `ecall` ».

Observation en simulation (`scripts/irq-noyau.sh`, `scripts/irq-noyau.py`) : image réelle de `KImageWords.v`, noyau, stubs et processus inchangés ; seul `boot.s` est modifié (saut en 0xd8, dans le vide laissé après les routines PMP, vers `li t0,0x80 ; csrw mie,t0 ; csrw mstatus,t0 ; mret` : `MTIE = 1`, `MPIE = 1`). Banc du Lab, Verilog à mémoire d'instructions de 4 096 mots (celui de `verif/formal/gen` n'en a que 1 024 : 0x2000 s'y replie sur 0), `+mtimecmp = 0xbb8`.
- 18 interruptions en 20 000 cycles, toutes de cause `0x80000007` ; **les 15 reprises mesurées sont à `mepc + 4`** : l'instruction interrompue n'est jamais exécutée (premier cas : `mepc = 0x2000`, reprise `0x2004`).
- Le fil `MTIP` reste levé (le noyau ne réarme pas le comparateur) : chaque `mret` vers le mode U est suivi d'une nouvelle interruption avant tout retrait utilisateur. Chaque processus avance d'un mot par tour sans rien exécuter : livelock, plus de sortie.
- Un `a7`/`a0` quelconque du processus interrompu serait de plus pris pour un `Send`/`Recv`.
- Conclusion : le noyau actuel n'est pas sûr avec `MTIE` ouvert (instructions sautées, appel système fantôme, plus de progrès). C'est ce que `IrqOff` écarte aujourd'hui. Le `boot.s` modifié viole d'ailleurs `static_ok` (`KHwIrq` : aucun mot exécutable n'écrit `mie`).

## 2. Spécification du gestionnaire d'interruption
La cause se lit dans le contexte (`ctx + 132`, rangée par `trap_entry`) ; bit 31 levé = interruption. `kernel_trap'` (bedrock2, même signature) :
```
p = load4(cur); np = load4(cur + 4); c = cbase + 144 * p;
cause = load4(c + 132);
if (cause >> 31) == 0 {            // trap synchrone : inchangé
  pc = load4(c + 128); store4(c + 128, pc + 4); syscall(...)
}                                   // interruption : mepc intact (ni +4, ni appel système)
p = p + 1; if p == np { p = 0 }; store4(cur, p); nextctx = cbase + 144 * p
```
- Côté abstrait : une interruption est `Act p (Compute id)` ; `AbsKernel.step` la laisse l'état inchangé et le noyau abstrait accepte déjà toute suite d'actions, donc `noninterference` et `abs_isolation` ne changent pas.
- Côté concret : `ctxs_irq` = comme `ctxs_rel` (seules les cases `a1` bougent ; ici aucune) **sans** avance du pc sauvé ; `kernel_trap_ok` devient une disjonction selon le bit 31 de `mcause`.
- Invariant à tenir : `MPIE = 1` après chaque `mret` (le noyau tourne avec `MIE = 0`, il n'est jamais interrompu).

Armement du minuteur (décision à prendre : le gestionnaire doit faire tomber le fil, sinon le livelock du § 1) :
- (a) tir unique : `csrw mie, zero` dans `trap_entry` sur cause d'interruption (asm, prouvé au niveau ISA comme `KernelEntry`). Après la première interruption l'état vérifie de nouveau `IrqOff`. Le moins cher ; l'instant d'arrivée est quelconque, mais il n'y en a qu'une.
- (b) périodique : écrire `mtimecmp` (CLINT, 0x02004000) depuis le noyau. Événement MMIO de plus dans le journal (`outlog` perd « aucun autre événement » : `KHwOut`/C6 à rouvrir) et lecture de `mtime` (entrée oracle). Seul à donner des interruptions en nombre non borné.
Recommandation : (a) d'abord (jalon vérifiable), (b) ensuite.

## 3. Énoncé visé
`HInvI` : `HInv` sans `IrqOff`, avec `MieOk` (`mie ∈ {0, MTIE}`, `msie = 0`), `MPIE = 1` hors du noyau, et `Unch`.
1. `shadow_step_I` : pour tout `b` (fil `mtip` libre), `sat_step_irq b (run1) s0 (SysInvI ∧ Unch ∧ MieOk)`. Le cas `irq_taken` ajoute le pas `irq_entry` : `mepc = pc` aligné, `mcause = 0x80000007`, mode M, pc = `mtvec`, `MIE ← 0`.
2. `SysInvI s := runsTo XSI s (Good2 imgP)` avec `XSI s Q := ∀ b, sat_step_irq b run1 s Q` (pas permissif du matériel : interruption prise ou instruction normale) : toute exécution, quel que soit le fil, atteint un bon état.
3. Théorèmes finaux, mêmes formes, `HInv` → `HInvI` : `hw_system_I`, `hw_system_abs_I`, `hw_system_iso_I`, `hw_output_I` (journal = préfixe de « Hello from CompCert » répété, aucun autre événement), puis `hw_output_live_I`. Axiomes inchangés.
4. Non-interférence : deux exécutions qui ne diffèrent que par le fil `mtip` et par des actions de domaines n'atteignant pas `d` donnent la même vue de `d` (états locaux, files entrantes), par `AbsKernel.noninterference` sur la suite d'actions, où chaque interruption est un `Compute id`.
Ce que l'énoncé ne dit pas : quand l'interruption est prise (latence : `latence-irq-cadrage.md`) ; aucun canal temporel.

## 4. Preuves à rouvrir
| Zone | Fichiers | Travail |
|---|---|---|
| Invariant | `KHw.v` (`IrqOff`, `HInv`, `shadow_step`, `irq_off_not_taken`, `hinv_step`) | `MieOk` remplace `IrqOff` ; `irq_off_not_taken` devient le cas `irq_taken` |
| Variantes du pas ombre | `KHwL`, `KHwIso`, `KHwNI`, `KHwOut`, `KServed`, `KHwSimN`, `KHwCycles` (`xs_step_inv`, `runsToN_inv`), `KHwProg` | 9 fichiers qui répètent `IrqOff` : même modification, mécanique (couche matérielle ≈ 1 560 lignes) |
| `static_ok` | `KHwIrq`, `KernelIrq`, `KernelIrqRun` (`FetchOK`, `run1_irq`) | « aucune écriture de `mie` » devient « la seule écriture est celle de `boot.s` (`0x80`) » |
| Image | `boot.s`, `KImageWords`, `KImageHex*`, `KImageStat`, `KernelBoot*` | `boot.s` ouvre `MTIE`/`MPIE` : reprouver `boot_correct`/`boot_RT`, adapter les segments |
| Stubs | `KernelEntry`, `KernelExit`, `KernelTramp`, `KernelSaves` | entrée sur interruption (`mepc` = pc non retiré, `mcause ≥ 2³¹`) : lemmes déjà généraux en `mepc`/`mcause`, à vérifier ; option (a) : une instruction de plus |
| Noyau | `Kernel.v` (`kernel_trap`, `ctxs_trap`), `KCompile`, `KChain*`, `KKernelCost`, `KBound*` | `kernel_trap'`, branche sur `mcause`, coût (quelques pas de plus), recompilation par `compiler_correct_wp` |
| Pas utilisateur | `KernelUT*`, `KernelUser*`, `KernelU*N`, `KChain9` (`LiveC`) | un pas utilisateur peut être remplacé par `irq_entry` : chaque `runsTo` gagne un cas ; confinement mémoire inchangé (aucune écriture) |
| Théorèmes finaux | `KHw`, `KHwL`, `KHwIso`, `KHwOut`, `KHwLive`, `KFinalC`, `KReset` | énoncés relus, preuves à la suite |
| Matériel | `top_gap_props.v` (9 cycles par retrait), `irqSample` | `irqSample` tire déjà hors retrait ; l'entrée en trap au retrait est déjà vérifiée (`top_trap_props.v`) |
Hors périmètre : T3, T4, T6.

## 5. Estimation (jours de travail)
| Étape | Jours |
|---|---|
| Décision (a)/(b), `kernel_trap'`, `ctxs_irq`, `boot.s` | 3–4 |
| `Kernel.v`, `KCompile`, `KChain*`, `KBound*` (recompilation, coût) | 6–9 |
| Pas utilisateur avec `irq_entry` (`KernelUT*`, `KernelUser*`, `KChain9`) | 8–12 |
| `static_ok`, `boot_correct`, `KImage*` | 4–6 |
| `HInvI`, 9 variantes, théorèmes finaux | 5–8 |
| Vivacité (`KLive`, `KHwLive`, `KHwProg`) avec fil libre | 4–6 |
| `tcb.md`, clones neufs, docs bilingues | 3–5 |
| **Total, option (a)** | **33–50** |
L'option (b) ajoute 8–12 jours (CLINT dans le noyau, journal MMIO). Risque principal : l'étendue du chaînage logiciel (136 fichiers, ≈ 31 000 lignes) qui suppose un pas `run1` sans interruption. Second : la vivacité avec un fil libre (le processus doit progresser malgré des interruptions répétées ; sans réarmement, livelock du § 1).

## 6. Reproduction
```
scripts/irq-noyau.sh    # variables : CLONE, GEN (Verilog à 4 096 mots), MTC (cycle du fil, hex), CYCLES, OUT
```

## 7. État de la preuve (2026-12)

**Acquis (Rocq, sans `Admitted`).**
- Noyau d'interruption : `kernel_trap_i` fusionné dans l'image (303 instructions, `KERNEL_COST_B` = 2643 + 133 cap), amorce `csrw mstatus, zero`, `MIE = 0` en mode M (`KernelMie`, `KernelMieRun.run1_mie`, contrôle statique `KHwMie`), `RTstep` exigeant le mode M.
- Reprise après interruption : `ut_resume` (`KUtRel`, `KIrqTransport`) ; `RelS`/`PRelC` portent `CsrRelM` (CSR égaux à `mscratch` près) ; `Good2I`/`CtxAllI` (`KGood2I`) ; branches `good2_after_cycle_irq` (`KIrqCycle`) et `good2_after_cycle_wI` (`KLoopI`).
- Isolation mémoire sous interruption : `KMemHi`, `KHiNone`, `KStepIG`, `hw_system_Q_iso`/`hw_system_Q_isoF` (`KStepIGF`).
- Journal de sortie : contrats du consommateur et du producteur par pc (`KUConLog`, `KUConPc`, `KUConPcP`, `KUConPcPV`), invariant `QQO` (`KStepIGO`, `KStepIGO2`, `KStepICO`), famille `KOutQ`…`KOutQW` (automates `AutoP`/`AutoQI`, `goodOQI_step`), prologue depuis l'état initial réel (`KUConProlQ`, `KUConProlQI`), `KHwOutQ` : `hw_system_Q_out` sans `IrqOff`.
- Bornes : `KSafeNQ` (`KSafeGWAN`, `KSafeGWN`, `ksafeGWN_img_final`, `Bk_img`).
- Axiomes de ces théorèmes : `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq` (certains fichiers : `functional_extensionality_dep` seul).

**Hypothèse `H_prol_irqoff`.** Dans `hw_system_Q_out`, le prologue du producteur (0x2000..0x2074, avant le premier envoi) peut être interrompu sur l'image réelle (MTIE armé, `mret` vers le mode U) : `IrqOffI` n'y est pas déductible, d'où l'hypothèse nommée `H_prol_irqoff` (argument, pas un axiome). Elle est supprimée dans le théorème principal par le port KHw (`hw_system_Q_out_D`, `reset_boot_stepsD` : `docs/tcb.md`).

**Limites connues.**
- Les fichiers de bornes de cycles et de vivacité (`KBoundSys`, `KBoundDischarge`, `KResetN`, `KHwCycles`, `KHwSimN`, `KLive`, `KHwLive`) ne sont pas portés sur l'invariant avec journal ; il manque un pas compté sous `XSI` (`UT_XSIN`/`RT_XSIN`, compte 17 pour la phase utilisateur), les chaînes comptées du producteur repris en milieu de boucle (0x2030..0x2098) et un lemme « `k` inchangé ⇒ `mu` décroît » pour `AutoQI`. Après le premier trap `mie = 0` : au plus une interruption, pendant la première phase ; aucune borne n'est faussée.
- Un `KHwOut.vo` périmé ne doit pas être importé (hypothèses incohérentes sur `KCompile`) : copier les lemmes.

**Pièges techniques.**
- Tout changement de `processor` ou de `KernelBoot` invalide tous les `.vo` du noyau.
- `cbv [csr_set …]` avec `bitSlice` fait exploser la mémoire : lemmes `h_*_hclr` par `reflexivity` et `rewrite`. Une conversion sur des états liés par `let` explose : variables abstraites, équations, `clearbody`.
- Un `destruct` de `CycPostI` doit finir par autant de `& _` que de conjoints restants ; `Dyn` a 14 composantes ; `S_img` est trop grossier au-dessus de 0x1C00 : utiliser `S_fine`.
- `Words32Naive` et `Bitwidth32.BW32` donnent des `getLog` syntaxiquement différents : `rewrite Hb` après `unfold logOf`, avec l'instance explicite.
- Un script Python qui génère du Rocq perd `\n` et `/\` : utiliser `chr(92)`.
