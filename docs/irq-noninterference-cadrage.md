# Non-interférence avec interruptions — phase 1 (2026-11-27)

**Français** · [English](irq-noninterference-cadrage.en.md)

Choix initial (option b) : prouver l'isolation et la sortie **avec** les interruptions du minuteur, donc retirer à terme `IrqOff`. Phase 1 : observation, spécification du gestionnaire, énoncé visé, preuves à rouvrir. Aucun théorème ni fichier Rocq modifié ; l'image vérifiée est inchangée. Suite : `docs/latence-irq-cadrage.md` (borne de latence).

## État (2026-11-27)
Décision de l'utilisateur : option (a) tir unique d'abord, puis (b) périodique. Travail sur la branche `irq-phase2`, par paliers du tableau § 5 ; chaque palier vérifié puis fusionné dans `main`.
- **Palier 1 fait** (build sur pc2, `Print Assumptions` : « Closed under the global context », aucun axiome) : `proofs/kernel/KTrapIrq.v` définit `kernel_trap_i` (lit `mcause` en `ctx + 132` ; cause synchrone : appelle `kernel_trap` inchangé ; interruption : `mepc` intact, pas d'appel système, tourniquet) et démontre `kernel_trap_i_ok` : sa spécification est la disjonction du § 2 (`ctxs_irq` : contextes et files inchangés, ou `ctxs_trap` + `agree_abs` comme `kernel_trap`), borne `nb k' ≤ 20 + capn` (à resserrer). Ajouté à `scripts/kernel-build.sh`. `kernel_trap` et l'image vérifiée sont inchangés ; `boot.s` n'est pas encore modifié (avec l'image : palier « Image »).
- **Vérification de `main` d051eba** en clone neuf sur pc2 (`processor` réutilisé : `proofs/priv`, `patches`, `env` inchangés depuis baaf9d1) : `kernel-build.sh` rc 0, 76 `.vo`, `KTrapIrq` compris. Constat : le bloc `Print Assumptions` de `kernel-build.sh` était cassé par la fusion du palier 1 (espace perdu dans `KIso KChain`) ; corrigé, bloc rejoué (voir ci-dessous).
- **Palier 2, partie additive** (build sur pc2, un seul axiome : `functional_extensionality_dep`, comme `tramp_correct`) : `proofs/priv/KernelTrampIrq.v` (`tramp_irq_prog` : le tremplin plus `csrw mie, zero` avant le saut, 10 instructions, `jal_imm` à diminuer de 4 ; `tramp_irq_correct` : mêmes registres qu'avant, `mie` ← 0) et `proofs/priv/KernelBootIrq.v` (`boot.s` armant `MTIE`/`MPIE` : le dernier mot `csrw mstatus, zero` et le `mret` deviennent un saut en 0xd8 vers `li t0,0x80 ; csrw mie,t0 ; csrw mstatus,t0 ; mret` ; `boot_irq_correct`, 26 pas, état final exprimé par `exec_list`/`csr_set`). Choix : `csrw mie, zero` est inconditionnel (toute entrée dans le noyau, pas seulement sur interruption) : même effet, une instruction sans branche. Fichiers ajoutés à `scripts/mk-priv-bridge.sh` ; rien n'est branché dans l'image ni dans la chaîne (`KImage*`, `KChain*`, `static_ok` inchangés).
- Reste (palier 2) : brancher le tremplin et `boot.s` dans l image (`static_ok`, `KImage*`), recompilation (`KCompile`, `KChain*`), pas utilisateur avec `irq_entry`, `HInvI` et variantes, vivacité, `tcb.md`.
- **Palier 3, en cours (branche `irq-phase2`, non fusionné ; build sur pc2, clone `~/irq-work`)** : tremplin et `boot.s` branchés dans l'image. Fait et compilé : `KernelTramp` (10 instructions, `csrw mie, zero`, `jal` 860, `hclr`), `KernelMT2`/`MT2N`, `KernelBoot` (22 mots, `jal` en 0xd8, bloc final `li t0,0x80 ; csrw mie ; csrw mstatus ; mret` ; `hboot` explicite, `hfirst` avec `MIE = 1`), `KernelBootRT`/`BootN` (régénéré par `mk-bootn.py`) ; `sw/boot/boot.s`/`boot.ld`/`demo.sh`/`mk-image.py`/`check-image.py`/`check-boot.sh` (rejoué : OK, 22 + 4 mots) ; `KImageWords.v` régénéré (build-user, `mk-image.py`, `--n3`, `hex-to-coq.py` ; différences avec l'ancien : mots 21-22 et 54-57 de l'amorce, mot du `csrw mie` et du `jal` du tremplin) ; `KChain` à `KChain8`, `KImage*`, `KRTEmbed`, `KSafeImg`, `KRTEmbedQ`/`QN`, `KChain9`, `KFinal`, `KReset`, `KFinalC` compilent. Le `make processor` complet (Kami compris) passe.
- **Palier 3, ce qui échoue** : `KHwIrq.static_ok` (« aucun mot exécutable n'écrit `mie` ») est maintenant faux : deux écritures, l'amorce en 0xdc et le tremplin en 0x270. À faire : `HInvI`, les neuf variantes du pas ombre (`KHw*`, `KChain10`, `KOut`...), les théorèmes finaux, les fichiers `T8*` (après la fusion de t8-suite), puis `KCycleN`/`KSafeN`/`KBound*` (comptes +1 déjà propagés dans les sources) et `tcb.md`.
- **Palier 3, relecture avant `HInvI` (2026-11-27 ; `irq-phase2` rebasée sur `main` 1871ba6, sans conflit)** : (1) le noyau de l'image est toujours `kernel_trap` (aucun usage de `kernel_trap_i` hors `KTrapIrq`) : tant que `KCompile`, `KChain*`, `KKernelCost` et `KImageWords.v` ne passent pas à `kernel_trap_i`, une interruption saute encore une instruction. (2) Le pas permissif `sat_step_irq` rend `static_ok` et `MieOk` inutiles : la preuve doit traiter une interruption prise à tout instant en mode U, quel que soit `mie`. Reste nécessaire : `MIE = 0` en mode M (aucune écriture de `mstatus` hors `mret` et amorce ; à ajouter à `Good2`). (3) Le travail réel : `Good2` avec `MIE = 0`, `UT` avec une issue `irq_entry` (postcondition : état d'entrée de trap de cause 2^31 + 7, `mepc` = pc utilisateur non retiré, registres et mémoire d'un état atteint par des pas utilisateur confinés), phase à une seule action `Compute` (`ctxs_irq`), `SysInvI` sur `XSI`, puis `HInvI` et ses variantes. Non commencé.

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

## 7. Note de reprise (2026-11-27, branche `irq-phase2`)
**État de `bb589e5` (2026-11-28)** (non fusionnée, rien poussé). Fait et compilé sur pc2 : `kernel_trap_i` fusionné dans l'image (une fonction, 303 instructions, position 848 inchangée ; `KERNEL_COST_B` = 2643 + 133 capn ; postcondition `ctxs_k`/`decode_k` dans `KCompile`, `KKernelCost`, `KEnd`, `KIso`, `KChain*`) ; amorce `csrw mstatus, zero` (MPIE inutile en mode U ; seule écriture de `mstatus` de l'image) ; MIE = 0 en mode M (`KernelMie`, `KernelMieRun.run1_mie`, contrôle statique `KHwMie`) ; `RTstep` exige le mode M (9 fichiers `priv`) ; `KernelUserCsr.run1_ucsr` (un pas U garde CSR et mode sauf trap) ; `KHwInvI` : `XSI`, `RT_XSI`, `UT_XSI`, `UT_XSI_C`. Chaîne noyau compilée jusqu'à `KHwMem` ; `KHwIrq`/`KHw` et suivants non relancés (`static_ok` faux), `T8*` non adaptés. **Ajouté (2026-11-28)** : `KTrapG` (`TrapStateG` sans la borne `cause < 2^31`, `TrapState_G`, `hw_ok_trap_i_userG`, `TrapStateG_irq` : `irq_entry` d'un état U est un `TrapStateG`) ; `KChain4.leaf_cycle` prend `TrapStateG` (appelants KChain4/6/8 adaptés) ; `KIrqOb.irq_leaf_cycle` (cycle du noyau après `irq_entry sl`, `PC K s0 sl`) ; `KHwInvI.UT_XSI_I` (`UT_XSI_C` pour un invariant de nœud quelconque). Compilé sur pc2 jusqu'à `KHwInvI` (axiomes standard). **Ajouté ensuite (2026-11-28)** : `KUserPC.run1_upc` (un pas du mode U conserve `PC K` pour toutes ses issues normales, les issues de trap étant en mode M ; `okUK` exclut `SetCSRField`, `SetPrivMode`, sources virtuelles et doubles mots ; `ctor32` pour les instructions) ; `KIrqPhase.UT_XSI_PC` (invariant de nœud `PC K s0 / Unch`), `MieInv_irq_entry`, `irq_obligation` (`RT (irq_entry u) PostU` + `Q` donne l obligation de `UT_XSI_PC`) ; `leaf_safe`/`leaf_safe_Q` sur `TrapStateG` ; `KIrqSafe.ksafeI_img` (`RT (irq_entry sl) PostU` pour l image). Compilé sur pc2, axiomes standard. **Prochaine étape exacte** : (1) FAIT (4c01c83, `KIrqPhase.UT_BC`) ; c était : étendre `run1_upc` aux issues de trap (`BC K` conservé : copie de `TrapOnly_raiseI` avec `BC`) pour que la phase entière donne `UT s0 (P / BC K)` ; (2) `Good2I` : contexte interrompu de `p0` (tir unique : seule la première phase peut être interrompue, `mie` = 0 après la première entrée) = état `u` d un nœud de `UT`, avec `UT u P` par inversion ; (3) FAIT (b2cc8e9 `KUtCsr.ut_csr`, puis 3cb7af0 : `KUtRel.ut_rel` relâché au journal prolongé et aux adresses exécutables équivalentes, `KIrqTransport.ut_resume` = `ut_ni` puis `ut_rel`, hypothèse de lecture MMIO indépendante du journal déchargée pour FE310ExtSpec) transport de `UT` de `u` à l état de reprise `r` : variante de `KernelUserNI.ut_ni` où les CSR peuvent différer en `mscratch, mepc, mtval, mcc, mci, mpie, mpp` (écrits avant d être lus en mode U ; `MIE`, `mtvec`, PMP égaux) et la mémoire de `p0` est celle de `u` (conservée par le noyau, par les phases de `p1`, `p2` : `PC K` avec `K` = région de `p0`) ; (4) `SysInvI`/`HInvI`, neuf variantes, `T8*`, `KCycleN`/`KSafeN`/`KBound*`, docs, clone neuf. Détail : note `irq-phase2-conception.md` du dossier de notes de session.

**Tâches, dans l'ordre**
1. `kernel_trap_i` (de `KTrapIrq`) à la place de `kernel_trap` dans `KCompile`, `KChain*`, `KKernelCost` et `KImageWords.v` (régénérer l'image, `scripts/hex-to-coq.py`, bornes de `KImageHex*`).
2. `MIE = 0` en mode M dans `Good2` (pas d'écriture de `mstatus` hors `mret` et amorce ; contrôle statique sur l'image).
3. `UT` avec une issue `irq_entry` (cause 2^31 + 7, `mepc` = pc utilisateur non retiré) ; phase à une seule action `Compute` (`ctxs_irq`).
4. `SysInvI` sur `XSI` (`sat_step_irq`), puis `HInvI` et ses neuf variantes (`KHw`, `KHwL`, `KHwIso`, `KHwNI`, `KHwOut`, `KServed`, `KHwSimN`, `KHwCycles`, `KHwProg`), théorèmes finaux `*_I`. `static_ok`, `MieOk`, `KHwIrq` et `KernelIrqRun` ne servent plus avec le pas permissif.
5. Fichiers `proofs/compcert-bridge/T8*.v` contre le nouveau boot (`boot_regs`, `hboot`, deux blocs de code, signature de `boot_RT`, `172 860`).
6. `KCycleN`, `KSafeN`, `KBound*` (comptes +1 déjà propagés dans les sources, générateurs `mk-cyclen.py`/`mk-leafn.py`/`mk-mtn.py` à rejouer et comparer).
7. `tcb.md` et `tcb-journal.md` (FR+EN), bloc `Print Assumptions` de `kernel-build.sh`, `check-docs.py`.
8. Reproduction en clone neuf (pc2), axiomes revérifiés (trois standard) ; fusion seulement ensuite.

**Pièges rencontrés**
- Calcul sur pc2 (`~/coord/claim.sh`, `-j4`, `ulimit -v`) ; les `.vo` du PC principal ne valent pas sur pc2 ; tout changement de `processor` ou de `KernelBoot` invalide tous les `.vo` du noyau (relancer la liste entière).
- `cbv [csr_set …]` avec `bitSlice` fait exploser la mémoire (20 Go) : utiliser des lemmes `h_*_hclr` démontrés par `reflexivity` et `rewrite`.
- Une conversion sur des états liés par `let` explose : variables abstraites, équations, `clearbody`.
- Le `jal` du tremplin vaut 860 (noyau en 0x5D0), pas 828.
- Cibles de `Makefile.coq.all` en chemins absolus ; entrée périmée de `KernelBootIrq.v` (fichier vide factice sur pc2).
- `pkill -f` tue ses propres sessions : tuer par PID. Pas de Python côté Windows (passer par WSL). `kernel-build.sh` : l'espace de `KIso KChain` se perd à l'édition.
- Le `check-image.py` final sur l'image à trois processus échoue encore sur `cur` ; la preuve Coq de l'image fait référence.

**Reprise (2026-11-28 soir).** Dernier code : `ut_resume` relâché (`KUtRel.v`, `KIrqTransport.v`, 3cb7af0). `Good2I` reste à écrire, en quatre lots :
- L1 : `Good2I` = `Good2` ou « repris » (pc et registres de `p0` = un nœud de l'UT interrompue, mémoire de `p0` égale à un instantané sur `Acc`, CSR reliés) ; `CtxAllI` sans `USt3` sur le slot 32 de `p0`. `loop_step2` n'utilise `USt3` que pour `user_ut` : le reste consomme `proj2 HP` (`TrapState`, `pcE`, `TrapSite`, `UEnv`, journal).
- L2 : branche d'interruption de la phase (`good2_after_cycle_w` exige le bit 31 de `mcause` nul) : version fondée sur `irq_leaf_cycle` et `ctxs_k` (prouvés), puis phases de `p1` et `p2`.
- L3 : `ut_rel` ne rend que `RelS`, et `CsrRel` efface `mepc`, `mtval`, `mcc`, `mci`, `mpie`, `mpp`, `mscratch`. Or `trap_final (raise_regs c pc code info)` fixe tous ces champs sauf `mscratch` : lemme `trap_final_scr` (et `pmp_fault_final`, chemin d'interruption), conjoint « mode M ⇒ CSR égaux à `mscratch` près » ajouté à `RelS`, `mscratch` égal par `Dyn` des deux côtés.
- L4 : mémoire de `p0` conservée de l'interruption à la reprise (`PC K` et `HighSame` pour le noyau, `PhaseIso` pour `p1`/`p2`).
Estimation : 1 à 3 jours par lot ; L1 et L3 d'abord. Compilation sur pc2 (`~/irqc.sh`).

**L3 fait (2026-11-28, `KUtRel`, `KIrqTransport`).** `RelS` et `PRelC` portent un 4ᵉ conjoint « mode M ⇒ `CsrRelM` » (CSR égaux à `mscratch` près, `setscr c 0`) ; lemmes `CsrRelM_raise`, `CsrRelM_pmp_fault_final`, `CsrRelM_pf`, `vmu` (conjoint vide en mode U). `ut_resume` rend donc, pour chaque état final `t2` en mode M de la phase reprise, ses CSR égaux à ceux de `t1'` (phase interrompue) à `mscratch` près ; `mscratch` se relie par `Dyn` (`ZToReg mscratch = ctx_of cbase p`) des deux côtés. Compilé sur pc2 (15 s + 5 s), axiome : `functional_extensionality_dep` seul. Reste : L1 (`Good2I`, `CtxAllI`), L2 (branche d'interruption de `good2_after_cycle_w`), L4, puis `SysInvI`/`HInvI`.

**L1 fait (2026-11-28 soir, `KGood2I.v`, compilé sur pc2 en 7 s, axiome `functional_extensionality_dep` seul).** `CtxAllI npn p0 ctxs` (point sain `USt3` pour `q <> p0`, `PcCfg` pour tous ; `CtxAll_CtxAllI`, `CtxAllI_CtxAll`), `Pending p0 ctxs m0 u cs0 Pu` (nœud interrompu `u` de `UT`, `pmpsame`, pc de `u` = slot 32 de `p0` aligné, registres sauvés = ceux de `u`, trace, adresses exécutables et mémoire sur `Acc cs0` égales à celles de `m0`), `ResumeRel u r` (CSR, mode, registres, pc, nextpc), `resume_UT` (= `ut_resume` sur ces hypothèses), `GoodI`/`Good2I := Good2 \/ GoodI` (`curp <> p0` avec `USt3` du pc, ou `curp = p0` avec `ResumeRel`), `Good2_Good2I`, `Good2I_user`. **Reste** :
- L2 : généraliser `loop_step2`/`good2_after_cycle_w` (KChain8) : (a) `CtxAllI` à la place de `CtxAll` (la preuve de `HC'A` ne lit l ancien `CtxAll` que pour `q <> p`, donc `CtxAllI p0` suffit pour `p <> p0`) ; (b) l UT de la phase vient soit de `user_ut` (`USt3`), soit de `resume_UT` (cas `curp = p0`) : `phase_of_UT` ne consomme que `UT s0 (Machine /\ TrapAny (phase_log …) h0 t)` ; pour le cas repris, `TrapAny` s obtient de `RelS` (L3) et du journal prolongé ; (c) branche d interruption : `bitSlice mcause 31 32 = 1`, `irq_leaf_cycle` et `ctxs_k` à la place de `good2_after_cycle_w` ; le slot 32 de `p0` reçoit `mepc` (non `USt3`), d où `Pending` produit dans `GoodI` du processus suivant (`UT_XSI_PC` fournit `u` et `PC K s0 u`, `UT_BC` la conservation de `K`) ; (d) un cycle normal vers `p0` produit le cas `curp = p0` (il faut alors `ResumeRel`, donc les CSR de reprise : routine PMP de `p0`).
- L4 : conservation de `Acc cs0`, des adresses exécutables et de la trace de `u` à `m0` par la phase de `p1`, `p2` (`PhaseIso`/`HighSame`) : lemme à écrire sur `Phase`.
- Puis `SysInvI := runsTo XSI s (Good2I imgP)` et `HInvI`.

**L2, branche d'interruption faite (2026-11-28, `KIrqCycle.v`, compilé sur pc2 en 1 542 s, axiome `functional_extensionality_dep` seul).** `good2_after_cycle_irq` : copie de `good2_after_cycle_w` pour `bitSlice mcause 31 32 = 1` ; `ctxs'` = `entry_ctxs` (`ctxs_k_irq`) ; hypothèses `CtxAllI npn p ctxs`, `PcCfg (slot 36p de ctxs) (ZToReg mepc)` et `mepc` aligné (au lieu de `TrapSite`/`CfgOfPc`) ; conclusion `CtxAllI npn p ctxs'` (slot 32 de `p` = `mepc`), `USt3` du pc seulement si `curp' <> curp`, `PmpPc`, `CRun` via `decode_k`. Lemmes `bit31_big`, `irq_of_entry_true`. **Reste de L2** : (a) `loop_step2` avec `CtxAllI` pour la branche normale (`HC'A` ne lit `CtxAll` que pour `q <> p`) ; (b) `UT` de la phase par `resume_UT` quand `curp = p0` ; (c) assemblage : `Pending` produit par la branche d'interruption (`UT_XSI_PC`, `UT_BC`, `PC K s0 u`) ; (d) cycle normal vers `p0` = cas repris (`ResumeRel`). Puis L4. Piège : pc2 chargé (load 8–14), `irqc.sh` doit tourner par `nohup timeout 3400` (le `tail` en pipe tue à 900 s) ; ~25 min pour ce fichier.

**L2, branche normale (2026-11-28 soir, `KLoopI.v`).** `good2_after_cycle_wI` : copie de `good2_after_cycle_w` avec `CtxAllI npn p0` ; conclusion : `CtxAllI` conservé, `CtxAll` si `W2N curp = p0`, `USt3`/`PmpPc` du pc seulement si `W2N curp' <> p0`, slot 32 de `p0` inchangé si `curp <> p0`. Compilation sur pc2 : ~55 min (charge 9), prévoir `timeout 7000`.
**Bloquant de l'assemblage (reste de L2)** : `UT_XSI_PC` ne donne au cas terminal que `P t`, pas l'état utilisateur `sl` précédent ; or `KSafe`/`KSafeI` exigent `PC K s0 sl` et `TrapState h0 sl t`. `Phase`/`phase_of_UT` ne suffisent pas : `user_step_cases` ne livre que « il existe `t` de trap dans `mid` », pas que toute issue en mode M soit ce `t`. À faire : (1) variante déterministe de `user_step_cases` (toute issue de `sat_step` en mode U est `PC K` ou le `t` de `TrapState`), (2) `phase_XSI` par induction sur `UT` avec `Unch`, obligation d'interruption `irq_obligation` et `ksafeI_img`, (3) cas repris : `resume_UT` (KGood2I) à la place de `user_ut`, `ResumeRel` fourni par la routine PMP de `p0`, (4) `Pending` produit par la branche d'interruption (`UT_XSI_PC`, `UT_BC`, `PC K s0 u`). L4 (conservation de `Acc cs0`, des adresses exécutables et de la trace de `u` par les phases de `p1`, `p2` : `PhaseIso`, `HighSame`) n'est pas commencé.
**État exact (2026-11-28, nuit).** Commité : jusqu'à 3392e12 + cette note. Non commité : `proofs/kernel/KLoopI.v` (`good2_after_cycle_wI`, pas encore vérifié). Compilation en cours sur pc2 (lancée 21:13, `timeout 7000`, journal `~/irq-work-kb/KLoopI.log`, sortie `~/irq-work-kb/KLoopI.out`, verrou `irq2-l2-loopi` à libérer avec `~/coord/claim.sh --release irq2-l2-loopi irq2-l2`) ; un premier essai a échoué sur un nom d'hypothèse (`Hne`, corrigé). Suite : si `KLoopI.vo` existe, ajouter `Print Assumptions good2_after_cycle_wI` (attendu : `functional_extensionality_dep` seul), commiter `KLoopI.v`, puis le bloquant ci-dessus.
