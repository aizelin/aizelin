# C6 — correction de la sortie : le système affiche « Hello from CompCert » (cadrage, 2026-10-25)

**But.** Les théorèmes actuels (`KHw.hw_system`, `KHwL.hw_system_abs`, `KHwIso.hw_system_iso`) disent que toute exécution du processeur est celle d'un système sûr, isolé, qui enchaîne ses phases ; **aucun ne dit ce que le système écrit sur le port de sortie**. Cible : toute trace de `p4mm` depuis la mise sous tension ne contient que des écritures sur le port 0x1001200c, et les valeurs écrites sont, dans l'ordre, un préfixe de `msg[0] << 16, msg[1] << 16, …` répété (`msg` = « Hello from CompCert\n »).

**Pourquoi c'est vrai.** Chaque trap change de processus (`curp' = curp + 1 mod 2`) : le producteur envoie `msg[i]` (trap, passage au consommateur), le consommateur le reçoit (trap), le producteur calcule `i + 1` et cède (trap), le consommateur écrit le caractère reçu puis cède (trap). La file n'a jamais plus d'un élément ; aucun caractère n'est perdu.

**Obstacle.** Le journal des entrées-sorties (`getLog`) n'est suivi par aucune preuve : `USt` (programmes), `St`/`StRet` (stubs du noyau) le laissent libre, `KPostM` seul dit que le noyau compilé ne le change pas.

**Étapes.**
1. **Programmes** : `USt` porte le journal ; les règles `UT_*` le conservent, `UT_sw_mmio` y ajoute l'écriture ; `user_UTR` rend le journal à la trap (inchangé, ou un événement du port pour la phase du consommateur qui suit `recv`).
2. **Cycle du noyau** : le journal ne change pas de la trap au bon état suivant (stubs d'entrée et de sortie, tremplin, routines PMP, noyau compilé) — variantes des règles `MT_*` et de la chaîne `KRTEmbedQ` qui portent le journal.
3. **Valeurs** : invariant aux bons états reliant l'indice du producteur, la file de l'endpoint 0, le registre de retour de `recv` du consommateur et le journal (automate à quatre états) ; préservé par chaque phase (`good2L_step` renforcé).
4. **Processeur** : monotonie du journal, existence d'une exécution (non-vacuité), composition avec `p4mm_priv_sound` comme `hw_system`.

**Coût estimé.** Plusieurs longues sessions (étapes 1 et 2 : refonte des prédicats d'état ; étape 3 : preuves sur les valeurs). Lancé le 2026-10-25 (« continu d'avancer » après la recommandation).

## Avancement

- **Étape 1 (faite, 2026-10-25)** : `TrapState` dit que la trap ne change pas le journal ; `USt pc regs mem xa lg h` porte le journal, les règles `UT_*` le conservent et `UT_sw_mmio` y ajoute l'écriture (`mmioStoreEvent`, en tête comme `withLogItem`) ; `TrapAt … lg h` et `TrapAny lg h` portent le journal à la trap. Le consommateur repris après `recv` (0x3068) écrit `cons_out v lg` (`KernelUCons`) : rien si `v = −1`, sinon l'écriture de `v << 16` sur 0x1001200c ; `user_UT`/`user_UTR` rendent `phase_log pc regs lg` (`KernelUSys`). Côté noyau, `KSafe`/`KSafeG`/`KSafeH` quantifient le journal de la trap (aucun usage encore).
- **Étape 2 (faite, 2026-10-25)** : `St pc regs mem xa lg h` et `StRet regs mem xa lg h` portent le journal, toutes les règles des stubs (`TripE_*`, `Trip_*`, `MT_*`, routines PMP, tremplin, entrée, sortie, `boot.s`) le conservent ; `ExitFinalA` le relie à la machine rendue par le noyau ; `KChain.kernel_trap_compiled_log` : le noyau compilé rend le journal de départ (`KPost`). `KChain9.KSafeG` dit maintenant : depuis l'état d'arrivée d'une trap de journal `lg`, toute exécution du noyau atteint un état `Good2L` **de journal `lg`** (`logOf s = lg`) ; `ksafeG_img` démontré. Les théorèmes depuis le reset partent du journal vide.
