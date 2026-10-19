# J4 — Modèle d'exécution du noyau (conception, 2026-10-19)

Objectif du jalon ([PLAN.md](../PLAN.md)) : une spécification du noyau qui s'exécute en mode M, interruptions masquées, sur la plateforme privilégiée (`proofs/priv/PrivPlatform.v`), et des stubs `trap_entry` / `trap_exit` prouvés au niveau ISA, composables avec `compiler.Pipeline.compiler_correct`.

## 1. Constats de lecture

- **Ce qu'on a déjà.** `sat_step` (un pas de `run1` sur la plateforme privilégiée, trap compris), `run1_priv` (un pas privilégié : CSR, `mret`, mot illégal → `psem_ins`), `Transfer.v` (`transfer`, `NAP` : une instruction non privilégiée se ramène à `MetricMinimalMMIO`), `mcomp_sat_embed` (un calcul sûr sur `MetricMinimalMMIO` l'est sur la plateforme privilégiée si la PMP permet tout : mode M, `pmpcfg0 = 0`).
- **Ce que bedrock2 fournit** (`compiler/RunInstruction.v`) : `run_Addi`, `run_Lw`, `run_Sw`, `run_Jal`, `run_Jalr0`… sur `MetricMinimalMMIO`. Les instructions du stub qui ne touchent pas aux CSR (sauvegarde et restauration des registres, appel du noyau) s'y ramènent par `Transfer.v` ; seules `csrrw`/`csrr` et `mret` passent par `psem_ins`.
- **Ce qui manque** : une notion de « n pas » sur la plateforme privilégiée (seul `sat_step` existe), un prédicat de programme en mémoire pour cette plateforme, et une convention de contexte.

## 2. Décisions

| # | Décision | Raison |
|---|---|---|
| **K1** | Le noyau tourne en mode M avec `MIE = 0` (interruptions masquées) et PMP éteinte pendant son exécution ; seul le mode U est contraint par la PMP | Le noyau compilé par bedrock2 est alors un calcul de `MetricMinimalMMIO` : `compiler_correct` et `mcomp_sat_embed` s'appliquent tels quels |
| **K2** | Convention de contexte : en mode U, `mscratch` contient l'adresse de la zone de contexte du processus courant ; en mode M il contient 0 | Une seule instruction (`csrrw sp, mscratch, sp`) échange la pile utilisateur et le pointeur de contexte, sans registre libre |
| **K3** | `trap_entry` (à l'adresse de `mtvec`, mode direct) : échange `sp`/`mscratch`, sauve `x1..x31` (sauf `sp`) et `sp` utilisateur, `mepc`, `mcause`, `mtval` dans la zone de contexte, charge la pile du noyau, appelle `kernel_trap` | Forme classique, 40 instructions environ, sans branche |
| **K4** | `trap_exit` : restaure `mepc`, les registres, replace `mscratch` sur le contexte, `mret` | Symétrique de K3 |
| **K5** | Énoncés sur la plateforme privilégiée, pas sur Kami : le théorème T-priv relie déjà le matériel à elle | Pas de nouvelle preuve de matériel dans J4 |
| **K6** | Une instruction non privilégiée est exécutée via `Transfer.v` + `RunInstruction.v` ; une instruction CSR via `run1_priv` | Réutilisation maximale |

## 3. Étapes

- **J4.0** conception (ce fichier).
- **J4.1** `proofs/priv/KernelModel.v` : `steps n` (n pas de `run1`, sans trap), prédicat `prog_at` (un programme d'instructions à une adresse alignée, dans `getXAddrs`), lemmes d'avance : une instruction non privilégiée et une instruction `csrrw` font avancer d'un pas avec l'effet attendu.
- **J4.2** `trap_entry` : définition des instructions (`Encode`), lemme `trap_entry_correct`.
- **J4.3** `trap_exit` : définition et lemme `trap_exit_correct` (état restauré, mode ← MPP, pc ← mepc).
- **J4.4** composition avec `kernel_trap` compilé : énoncé « entrée, appel, sortie » sous les hypothèses de `compiler_correct`.
- Critère de repli : si `steps` sur la plateforme privilégiée s'avère trop lourd, énoncer les stubs sur `MetricMinimalMMIO` avec des primitives CSR abstraites (écart à consigner dans `docs/tcb.md`).
