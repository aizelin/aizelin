# T14 — borne en cycles sur la sortie : cadrage

**Français** · [English](t14-borne-cycles.en.md)

## 1. Énoncé visé

Pour tout `n`, le délai (en cycles d'horloge) entre la mise sous tension et l'écriture du `n`-ième caractère sur le port 0x1001200c, puis entre deux écritures, est au plus `9·B`, où `B` est une borne explicite en instructions retirées. Deux moitiés :

- **(L) logiciel** : depuis un état `GoodO k` de la machine de spécification, au plus `B` instructions (pas de `run1`, traps comprises) séparent l'état de l'écriture suivante, quelle que soit l'exécution.
- **(M) matériel** : sur le Verilog engendré, au moins un retrait tous les 9 cycles (`top_gap_props.v`, `GAP_N = 8`).

## 2. Ce qui existe

- **Matériel** : (M) est une propriété SymbiYosys (induction sur `mkTop.v`, `full_gap_prove` avec le vrai `system.v`), valable après le chargement et tant qu'aucune requête ne vise une adresse non servie par `system.v` (`f_lost`).
- **Logiciel** : `KOut.mu` donne une mesure (1 à 4 phases avant l'écriture suivante, `goodO_step_m`) ; `KLive.goodO_reach_m` récurre dessus. Mais chaque phase est un `UT` ou un `RT`, c'est-à-dire un `runsTo` inductif **sans compte de pas** : la preuve donne « fini », pas « au plus `B` ». Le nombre de phases (≤ 4 par caractère) est explicite, la longueur d'une phase ne l'est pas.
- **Compteur disponible** : la machine porte des métriques (`addMetricInstructions 1` dans les règles `UT_*` de `KernelUT.v`), et `compiler_correct_wp` de bedrock2 raisonne sur les métriques du noyau compilé. La borne en instructions est donc exprimable comme postcondition sur ce compteur ; elle n'est pas énoncée aujourd'hui.
- **Le port ne bloque pas** : `uart_tx.v` perd l'octet si une trame est en cours (pas de statut à interroger). Le nombre d'instructions entre deux écritures ne dépend donc pas du débit série ni d'un oracle de lecture ; l'intervalle mesuré (4 255 à 4 258 cycles, `t14-progres-pipeline.md` §3) est celui du programme.
- **Timer = oracle** : la machine ombre de `HInvO` a les interruptions désactivées (`IrqOff`) ; la borne (L) vaut donc pour toute valeur du fil de timer. Hors de cette machine (code qui réactiverait les interruptions), rien n'est dit.

## 3. Où se fait la composition

Aucune des deux moitiés ne vit dans le même outil : (M) est un résultat de SymbiYosys sur du Verilog, (L) sera un théorème Rocq sur la spécification. Le pont « un retrait du Verilog = un pas de la spécification » est la fidélité T3 (Verilog engendré ≡ `p4mm`, par morceaux et hors preuve pour `bsc`/Yosys) plus T14.3/T14.4 (un retrait de `p4mm` se lit comme un pas de `proc`, donc `run1`), et T6 pour `system.v`. Le théorème visé est donc un **énoncé Rocq conditionnel** :

> si le Verilog retire au moins une instruction tous les 9 cycles (hypothèse `Hgap`, résultat d'outil), et si chaque retrait est un pas de la spécification (hypothèse `Hret`, T3), alors le délai en cycles avant le caractère `n` est ≤ `9·B·n` (+ chargement).

`Hgap` et `Hret` restent des hypothèses nommées, pas des théorèmes ; le produit n'est pas un résultat d'un seul outil. Réserves à dire : les instructions de mauvais chemin ne comptent pas comme retraits (`wrongEpoch`) mais n'ont pas de pas de spécification, donc `Hgap` borne bien les pas ; une interruption prise est un retrait de `wbNm` (inexistante sur la machine ombre).

## 4. Coût et plan en lots

Total estimé : 2 à 4 semaines (au-delà d'une semaine), le risque étant dans (L).

| Lot | Contenu | Estimation |
|---|---|---|
| **1** | Cadrage (ce document) ; notion de pas comptés `runsToN` (ou postcondition sur `getMetrics`) et lemme de transport de `UT`/`RT` vers une version comptée ; énoncé du théorème conditionnel (§3) avec `B` paramètre | 2 à 3 jours |
| **2** | Bornes en instructions des règles `UT_*` et des phases des deux programmes : `KernelUTN`, `KernelUProdN`, `KernelUConsN`, `KernelUSysN` (engendrés par `scripts/mk-utn.py`), `user_UTN` : **au plus 17 instructions entre deux `ecall`**, **fait** (le code de chaque phase est sans boucle : toute boucle de `main` passe par un `ecall`) | 1 semaine (réel : une journée) |
| **3a** | **Fait (§6)** : borne source du noyau compilé : les preuves de `Kernel`/`KSend`/`KRecv` sont dans `LeakageProgramLogic`, sans métriques ; `compiler_correct_wp` ne borne les instructions machine que par `mcH'` (coût source) ; il faut un énoncé `MetricLeakageSemantics.call` avec `mc' ≤ mc + B(capn)` (seule boucle : `recv`, au plus `capn` tours) | 1 à 2 semaines (réel : une journée) |
| **3b** | Lemme générique `KernelCount.runsToN_of_metric` : si chaque pas ajoute 1 à une métrique et que les fins la bornent par `b`, alors `runsToN (b - μ s)` — **fait** | 1 jour |
| **3c** | Stubs `trap_entry`, tremplin, `trap_exit`, `KernelPmpSnip` avec compte : les `Trip n` de `KernelTrip.v` ignorent `n` et supposent déjà la sûreté (forme « élimination ») ; c'est la forme « introduction » (`KernelMT`, `KernelMT2`, section `KernelSnipRT`) qui est refaite avec `runsToN`, par `scripts/mk-mtn.py` : `KernelMTN`, `KernelSnipN`, `KernelMT2N` — **fait** : entrée 42, tremplin 9, routine PMP 15, sortie 52 (54 avec la liaison `a0`) instructions | 2 à 3 semaines (réel : une demi-journée) |
| **4 (conditionnel)** | **Fait sous hypothèse** : `KBoundSys.output_char_cycles`, hypothèses nommées `KernelBound Bk` (lots 3a/3c) et propriété des 9 cycles (SymbiYosys) ; mesure de `Bk` : 331 au maximum sur 183 cycles (`scripts/t14-bk-mesure.py`) ; reste le déchargement de `KernelBound` | 3 à 5 jours |
| **4 (final)** | **Fait** (`KSafeN.output_char_cycles_img`, `Bk_img = 3103`) ; rejoué en clone neuf (42 min). Assemblage : `B` explicite par caractère, théorème (L), puis conditionnel (§3) ; `Print Assumptions`, clone neuf | 3 à 5 jours |

Pièges attendus : `vm_compute` sur 32 768 mots, saturation par `kinv_action_dest` (non utilisé ici : tout est côté spécification), `Opaque instrs_kernel`.

## 5. Ce que le lot 1 ne fait pas

Aucune borne explicite : tant que les lots 2 et 3 manquent, l'écart T14 garde « aucune borne en cycles sur la sortie du système ».

## 6. Lot 3a : borne d'instructions du noyau compilé

**Résultat** (`proofs/kernel/KKernelCost.v`) : `kernel_trap_compiled_cost` — dans les hypothèses de `KCompile.kernel_trap_compiled`, l'exécution compilée de `kernel_trap` (`FlatToRiscvCommon.runsTo`) finit avec `instructions(getMetrics final) ≤ instructions(getMetrics initial) + KERNEL_COST_B capn`, `KERNEL_COST_B capn = 2466 + 133 · capn`. Axiomes : `propositional_extensionality`, `functional_extensionality_dep`.

**Voie retenue** : une variante de (i). Une induction pure sur `MetricLeakageSemantics.exec` donne le coût de tout le code sans boucle, mais pas le nombre de tours de la boucle de `recv` (il dépend de la mémoire, que seules les preuves fonctionnelles connaissent). Les tours sont donc comptés par la trace de fuite : `nb k` = nombre d'événements `leak_bool _` ; chaque tour de boucle et chaque `if` en ajoute un.

- `KCost.v` (générique, sans axiome) : `cbnd e fuel c = Some (S, P)` (bornes syntaxiques, appels suivis dans l'environnement), `cost_exec` (toute exécution de `c` coûte au plus `S + P · (nb k' − nb k)` instructions source), `cost_call`.
- `KSend.v`, `KRecv.v`, `Kernel.v` : les spécifications gagnent `nb k' ≤ …` à côté de `exists k', K = k' ++ k` (`send` ≤ 2, `recv` ≤ `1 + length used`, `syscall` ≤ `8 + capn`, `kernel_trap` ≤ `9 + capn`) ; les preuves changent peu (tactique `close_trace`, invariant de la boucle de `recv` : `nb ≤ tours restants + 1`).
- `KKernelCost.v` : `(S, P) = (1074, 133)` pour `kernel_trap` (`vm_compute`, carburant 3) ; la `post` de `compiler_correct_wp` porte la borne ; `raiseMetrics final − (initial + 95) ≤ mcH' − mcH` et `cost_spill_spec` (+100) donnent `95 + 100 + 1074 + 133 · (9 + capn)`.

**Ce que cela ne fait pas** : la borne est celle du modèle de coût de bedrock2 (très large : 133 par événement booléen, `if` compris ; mesure du Lab : 331 au maximum, borne ≈ 3 000 pour `capn` = 4) ; c'est un énoncé sur le compteur `getMetrics.instructions`, pas encore un `runsToN` sur `RTstep` (reste : relier ce compteur au pas de `RTstep` à l'endroit où `KRTEmbedQ` plonge le `runsTo` du compilateur, et le lot 3c pour les stubs). `KernelBound` n'est donc pas déchargée.

### 6 bis. Du compteur du compilateur aux pas comptés (suite du lot 3a)

- **Correction du lot 3b** : `KernelCount.runsToN_of_metric` demande `Hinc : ∀ s mid, step s mid → ∀ s' ∈ mid, mu s' = S (mu s)`, fausse pour `mid := True` (donc inutilisable sur une vraie plateforme). Version corrigée : `runsToN_of_metric_inv` (le pas peut être raffiné par « la métrique augmente de 1 » et un invariant ; chaque pas a une issue).
- `KernelCountRun.v` : `Cnt d m` (toute exécution du calcul monadique `m` ajoute exactement `d` au compteur d'instructions de `MetricMinimalMMIO`), `Cnt_run1 : Cnt 1 (run1 RV32IM)` par analyse de toutes les familles d'instructions (prédicat dans l'esprit de `NAP` de `Transfer.v`), `run1_cnt`, `cstep_inc` (un pas depuis une machine valide a une issue, ajoute 1, conserve `valid_machine` : `run1_sane` de riscv-coq), `cstep_counted` / `runsTo_bound_N` : un `runsTo` de la plateforme de base dont les fins ont au plus `B` instructions de plus que le départ est un `runsToN` de `B` pas, et `RTN_embed_S` (pendant compté de `RT_embed_S`).
- `KernelCountGate.v` : `RTN_frame`, `RTN_embed_restricted` (pendants comptés de `RT_frame` et `RT_embed_restricted`, machine restreinte à l'empreinte du noyau).
- `KKernelCost.kernel_trap_compiled_N`, `KKernelCostLog.kernel_trap_compiled_log_cost` / `_N` (forme de `KChain.kernel_trap_compiled_log` : trace de fuite de départ quelconque, journal inchangé) : le noyau compilé s'exécute en `KERNEL_COST_B capn = 2466 + 133 · capn` pas de la plateforme de base.
- `KRTEmbedQN.kernel_exit_RTN_Q` : pendant compté de `kernel_exit_RT_Q` — le noyau compilé puis la sortie font au plus `KERNEL_COST_B capn + nx` pas de `RTstep`, **sous l'hypothèse `HXC`** (même forme que `exit_cont_Q`, avec un compte `nx` : `trap_exit` en pas comptés, lot 3c).

Reste pour décharger `KernelBound` : les stubs avec compte (3c : `trap_entry`, tremplin, `trap_exit`, routines PMP) fournissant `nx` et `HXC`, puis l'assemblage (`tramp_kernel_exit` / `trap_cycle_RT_Q` en `runsToN`).
- `KRTEmbedQN2.kernel_exit_RT_QN : KCycleN.KernelExitQN_spec (fun capn => KERNEL_COST_B capn + 54)` : interface avec le lot 3c — `kernel_exit_RTN_Q` avec `nx := 54` et `HXC := exit_cont_QN`. Les trois pièces (`tramp_kernel_exit_RT_QN`, `trap_cycle_RT_QN` du lot 3c, ce théorème) se composent donc en un cycle noyau compté : `42 + 9 + KERNEL_COST_B capn + 54` pas de `RTstep` du trap à l'état `ExitFinalA`.

## 6. Énoncé obtenu (état au 2026-11-12)

**`KSafeN.output_char_cycles_img`** (Rocq, `Print Assumptions` : `propositional_extensionality`, `functional_extensionality_dep`). Pour toute suite `ret : nat -> Prop` de cycles de retrait telle que toute fenêtre de 9 cycles contient un retrait, et tout bon état `GoodO k s` de la machine de spécification :

1. **En instructions** (théorème Rocq, sans hypothèse matérielle) : toute exécution de la spécification depuis `s` atteint `GoodO (k+1)` en au plus `4 · (17 + Bk_img) = 12 480` pas de `run1` (traps comprises) ; `Bk_img = 3103` pour l'image du système (capacité de file 4). Quatre phases au plus par caractère (mesure `mu`), chacune : phase utilisateur ≤ 17 instructions, puis cycle du noyau ≤ 3 103 (entrée 42, tremplin 9, noyau compilé 2 466 + 133 · capn, sortie 54).
2. **En cycles** (énoncé conditionnel) : pour tout cycle de départ `c`, ces 12 480 pas se retirent avant le cycle `c + 9 · 12 480` — **si** la suite `ret` est celle des retraits du processeur et si le `k`-ième retrait est le `k`-ième pas de la spécification.

**Hypothèses restantes.** (a) *Les 9 cycles par retrait* sont une hypothèse (`Hgap`) sur `ret` : c'est la propriété SymbiYosys `verif/formal/top_gap_props.v` sur le Verilog engendré, **pas un théorème Rocq**, valable tant qu'aucune requête ne vise une adresse que `system.v` ne sert pas (`f_lost`). (b) *Retrait du Verilog = pas de la spécification* : non formalisé comme théorème. Les morceaux existent séparément — un pas de `p4mm` qui retire se lit comme un pas de `proc` donc de `run1` (T14.3/T14.4, Rocq) ; les règles du Verilog engendré sont les règles de `p4mm` (T3, `FidSVFinal.rule_fidelity_text`, plus `bsc` et Yosys hors preuve) ; l'ordonnanceur de `bsc` (T3, SymbiYosys) — mais leur composition « le `k`-ième cycle de retrait du Verilog correspond au `k`-ième pas `run1` » n'est pas un énoncé unique, ni en Rocq ni dans un outil. C'est le **maillon manquant** entre la borne en instructions et une borne en cycles d'horloge du système complet : il demande de relier les cycles du Verilog (sémantique SystemVerilog de `FidSVText.v`) aux pas de Kami sur des traces entières, avec `system.v` (T6, hors Rocq pour le Verilog écrit à la main) ; ce n'est pas un lot de ce chantier (estimation : plusieurs semaines, dépend de T3 et T6).

**Ce que l'énoncé ne couvre pas.** Le démarrage (`boot.s`, chargement du programme) : la borne part d'un bon état. Le timer, oracle : la borne vaut pour toute valeur du fil de timer car la machine ombre a les interruptions désactivées. Les instructions de mauvais chemin du pipeline (écartées par `wrongEpoch`) : elles ne sont pas des retraits et ne sont pas des pas de la spécification, donc la borne sur les retraits les borne. Une borne *inférieure* sur les cycles (la mesure donne 4 255 cycles par caractère, bien en dessous de `c + 112 320`). Les bornes sont larges : le modèle de coût de bedrock2 majore (331 instructions de noyau mesurées par cycle, contre 3 103 bornées).

## 7. Le dernier maillon : du pas de spécification au cycle d'horloge (plan en lots)

**Énoncé visé.** Pour tout fonctionnement du Verilog engendré (`mkTop.v` avec `system.v`) depuis le reset, il existe une projection sur la spécification, `exec : nat -> MPrivMachine` indexée par les cycles, et `ret : nat -> bool` (cycles de retrait), telles que `HwSim XS exec ret` (à chaque cycle de retrait, `exec` passe à une issue de `run1` ; sinon il ne change pas), `ret` est la suite des retraits du Verilog (`f_retire` de `top_gap_props.v`), et `exec` part d'un état de reset. Avec la propriété des 9 cycles (SymbiYosys) et `output_char_steps_img`, il en résulte qu'un caractère de plus est écrit avant `c + 9 · 12 480` cycles, sans autre hypothèse que celles du Verilog et des outils.

**Lots.**

| Lot | Contenu | Estimation |
|---|---|---|
| **5.1** | **Fait** — `proofs/priv/KernelHwSim.v` : `HwSim`, `IsOutcome`, `cycles_bound` (sans axiome) : si toute exécution de la spécification depuis `exec c` atteint `P` en `n` pas et si toute fenêtre de 9 cycles contient un pas, alors `P` tient à un cycle `d ≤ c + 9 n` ; `KSafeN.output_char_cycles_sim` l'instancie à `XS` et `Bk_img` : l'interface du maillon est un énoncé précis, plus une phrase | fait |
| 5.2 | Niveau Kami, en pas : de toute trace `Behavior p4mm`, construire `exec` et `ret` (un pas de la spécification par règle retirante, bégaiement sinon), à partir de `KamiPrivEnd.pkstep1_sound`, `PipeRS_table` (T14.3) et des lemmes de cas de T-priv. Point délicat : la spécification avance quand la mémoire sert la requête (`processLd`, `processSt`), le Verilog retire plus tard (`repLd`, `repLdZ`, `repSt` : `f_retire` n'est pas la liste `retiring` de T14.4) ; l'alignement se règle par un recalage (attribuer le pas au retrait de la même instruction ; la spécification précède le retrait, donc la borne reste valable) | 1 à 2 semaines |
| 5.3 | Du cycle de Verilog aux règles de Kami : un cycle = les règles qui tirent dans l'ordre de `mkTop.sched` (T3 : `FidSVFinal.rule_fidelity_text`, ordonnanceur de `bsc` vérifié par SymbiYosys `scripts/formal-sched-parts.sh`) ; `ret c` ⇔ l'un des `WILL_FIRE_RL_*` de `f_retire` ; hypothèse nommée `HwKami` d'abord, puis démonstration dans la mesure où la fidélité de T3 le permet (restent `bsc`, Yosys, le branchement des miters) | 2 à 4 semaines |
| 5.4 | `system.v` (T6) : la mémoire répond dans les délais supposés par `p4mm` et le système n'adresse que la RAM et les dix registres connus (`f_lost` jamais levé) : `KSysMem.sysMem` (modèle Kami) et `top_compose.v` ; le lien `system.v` ↔ `sysMem` n'est pas mécanisé (T6) | 1 à 2 semaines |
| 5.5 | Démarrage : compter `boot.s` et le chargement du programme (4 105 cycles mesurés) pour partir du reset et non d'un bon état | 1 semaine |

Total : **6 à 10 semaines**, au-delà de la semaine ; seul le lot 5.1 est fait. Les lots 5.3 et 5.4 dépendent de T3 et T6, eux-mêmes ouverts : le résultat final resterait conditionné à `bsc`, Yosys et au Verilog de `system.v`.

**Exploration du lot 5.2 (2026-11-13).** Deux résultats et trois obstacles précis.

*Résultats.* (1) La forme fonctionnelle `HwSim` de 5.1 est trop forte pour ce que fournit `KamiPrivEnd.pkstep1_sound` (sémantique « démonique » : pour tout majorant `P` des issues, il existe `s2 ∈ P`, qui dépend de `P`). On a donc ajouté à `KernelHwSim.v` la forme relationnelle `HwSimR R ret` (`R c s` : `s` représente le matériel au cycle `c` ; à un cycle de retrait, pour tout majorant `mid`, une issue de `mid` représente le cycle suivant ; aux autres cycles la spécification bégaie **ou** avance) avec `window_step`, `cycles_bound_R` (sans axiome) et `KSafeN.output_char_cycles_simR`. (2) `KamiHwProg.proc_step_class` + `KamiPipeRelD.p4mm_step_rel` donnent déjà la classification dont 5.2 a besoin, mais pas sous la forme d'une relation `R` le long d'une trace.

*Obstacles.* (a) Il faut que le chargement soit terminé et le reste : `proc_step_class` ne donne la mesure `MuIs` que décroissante ; après une règle d'exécution rien ne dit que `MuIs km 0` se conserve (les lemmes `exec_progress`/`kamiStep_priv_case_exec*` n'exposent pas les registres `pinit`/`pinitOfs`) : un lemme « chargé reste chargé » (induction sur `step_cases`, sans inverser toutes les règles) est à écrire. (b) `pkstep1_sound` ne dit pas si un pas est un bégaiement ou un pas ; pour une règle retirante en phase chargée il faut le pas (`exec_progress` le donne), pour une règle non retirante `HwSimR` accepte l'une ou l'autre. (c) **Alignement** : les événements du Verilog (`f_retire` : `repLd`, `repLdZ`, `repSt`, `reqLdF`, `reqStF`, `wbNm`, `wbNmZ`) ne sont pas ceux où la spécification avance (`processLd`/`processSt`, puis `wbNm`, `reqLdF`, `reqStF`) : un chargement ou un rangement fait avancer la spécification quand la mémoire sert la requête, avant son retrait. Comme au plus deux instructions sont en vol, la propriété matérielle sur `f_retire` donne la borne sur les pas de la spécification à une constante près (deux pas) ; ou bien on refait la propriété SymbiYosys sur les événements « la mémoire sert une requête » (visibles à l'interface de `system.v`). Estimation de 5.2 inchangée (1 à 2 semaines), à reprendre avec ces trois lemmes.

**Lot 5.2 (2026-11-13) : fait sous une hypothèse nommée.** `proofs/priv/KamiHwSim.v` : `p4mm_hwsimR` (compilé) — pour une exécution `os`, `us`, `ls` de `p4mm` dont le programme est chargé, `HwSimR pstep RR ret` avec `RR i s` = « `s` représente `os i` » (`PipeRel` de T14.3, `prelated` de T-priv, `MuIs km 0`) et `ret i` = « `ls i` est une règle retirante de T14.4 » ; un pas retirant est toujours un vrai pas de la spécification, les autres bégaient ou avancent. Axiomes : `functional_extensionality_dep`, `eq_rect_eq` (ceux de T-priv). **Hypothèse nommée `Hloaded_stable`** (« chargé reste chargé » : aucune règle d'exécution n'écrit `pinit`/`pinitOfs`) : à démontrer par lecture des corps de règles (ou un lemme de `KamiRiscvStep`) ; l'obstacle (a) ci-dessus. Restent (b'), le passage de `pstep` (interruptions comprises) à `XS` par la machine ombre (`liveI_ev` compté), et l'alignement (c).
