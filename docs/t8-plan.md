# T8 — plan de fin (2026-11-11)

**Français** · [English](t8-plan.en.md)

État : [t8-compcert-riscv-coq-cadrage.md](t8-compcert-riscv-coq-cadrage.md) (validation de traduction, simulation de toutes les formes d'instruction des deux programmes, composition `sim_run`, appels externes contre l'`ecall` relativement à `ecall_contract`). Branche `t8-compcert-riscv-coq`, rejeu : `scripts/t8-validate.sh`.

## Lots

| Lot | Contenu | Dépend de | Branche | Fini quand | Estimation |
|---|---|---|---|---|---|
| L1 | étape externe dans `run_ok` (fait : `T8Run2.v`, `sim_runx`) ; instancier sur une exécution concrète du producteur — **fait jusqu'au retour du premier `sys_send`** (`T8Prod.v`, `producer_run_sim`, branche `t8-concrete-run` : genv, mémoire de `Genv.init_mem`, image du binaire, `sp = 0x6000`, opérandes démontrés sur les valeurs réelles) ; producteur : tous les tours de boucle (`producer_run_loop`), octets des routines `sys_*` décodés contre `void_code`/`recv_code` ; consommateur : chemin sans message jusqu'au retour de `sys_yield` (`T8Cons.v`, `consumer_run_sim`) ; consommateur : tous les tours du chemin sans message (`consumer_run_loop`) ; reste : la branche avec message (écriture vers le port, décision L5) | — | `t8-compcert-riscv-coq` | `producer_run_sim` jusqu'au retour du premier appel : fait ; programmes entiers : ouvert | reste 1 à 2 semaines |
| L2 | `ecall_contract` depuis les théorèmes du noyau (`KernelUSys`, `ctxs_trap`, isolation C4) — **fait pour l'image, deux processus** (`T8KernelSp.v` : `ecall_contract_img`, sans `Hsp` ni `Hmem`, sans modifier les preuves du noyau) ; restent `Hdom` et `Hcov` (sur le programme : la région couvre les octets que CompCert lit), le lien de `w` au message de l'autre processus, plus de deux processus | L3 | `t8-compcert-riscv-coq` | `ecall_contract_from_kernel` sans `Hsp` ni `Hmem` — **fait** | fait ; reste 1 à 2 semaines |
| L3 | l'interprétation réduite (`ia`, `step`) est une restriction de celle de MinimalMMIO / PrivPlatform (`run1`) pour les registres, le `pc`, la mémoire et `translate` — **fait** (`T8Real.v`, sans axiome) ; réciproque `step` ⇒ `stepG` faite pour les dix formes ; restent les variantes à métriques (2 jours) ; le programme de fuite ne lisant que des registres est prouvé pour les dix formes ; `run1_restriction` (cycle complet) est fait | — | `t8-compcert-riscv-coq` | `step` ⇔ `run1` forme par forme | 1 à 2 semaines |
| L4 | AST de CompCert au lieu du texte `.s` : `-sdump` (`AsmToJSON.ml` est vide) rendu réel par un patch appliqué par `scripts/setup-compcert.sh` ; le générateur lit l'AST — **fait** (aucune différence avec l'imprimeur sur les deux programmes) ; le dumper reste non vérifié | CompCert construit | `t8-compcert-riscv-coq` | — | fait |
| L5 | port de sortie `0x1001200c` (sans sens dans CompCert) — **décidé le 2026-11-12 (propriétaire du projet) : option A, le port reste hors du périmètre de T8**, écart consigné dans `tcb.md`. Analyse des deux options conservée dans [t8-l5-port-de-sortie.md](t8-l5-port-de-sortie.md) (B = symbole volatile : change le binaire du consommateur, non retenue) ; piste notée pour plus tard, non lancée : lire l'Asm avant `Asmexpand` (`Pbuiltin EF_vstore`) pour couvrir l'écriture volatile | — | — | décision écrite | fait |
| L6 | clôture : fusion des branches, `tcb.md` et README, rejeu en clone neuf | L1 à L4 | `t8-compcert-riscv-coq` | `Print Assumptions` relevés, `check-docs.py` vert, tag | 2 à 3 jours |

## Organisation

- Session « noyau » : L3 puis L2 (même construction du noyau, une seule à la fois sur la mémoire de WSL).
- Session « AST » : L4 (construction de CompCert seulement).
- Session principale : L1, L5 (décision), L6.
- Chaque session travaille dans son propre clone WSL (`~/risc-v-t8-<lot>`), sur sa branche issue de `t8-compcert-riscv-coq`, ne modifie pas les clones des autres sessions (`~/risc-v-fresh*` en lecture seule), pousse sa branche seulement. Les fichiers partagés (`T8Sim.v`, `T8Ext.v`, `scripts/t8-validate.sh`) ne changent que par ajout, signalé dans le message de commit ; la fusion est faite par la session principale.
- `scripts/t8-validate.sh` reste vert à chaque commit ; chaque lot met à jour `tcb-journal.md` (et sa version anglaise) pour ce qu'il établit et ce qu'il laisse.
- Notes de passation : un fichier par lot dans le dossier de notes partagé.
