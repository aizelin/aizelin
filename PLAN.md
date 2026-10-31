# Feuille de route d'Aizelin

**Français** · [English](PLAN.en.md)

Plan rédigé le 2026-10-09, mis à jour le 2026-10-17 (bilan, limites et pistes en fin de document). Chaque jalon livre quelque chose d'utilisable seul. J0–J2 donnent déjà une chaîne « CPU vérifié → portes logiques ». J3–J8 forment un projet de recherche de longue haleine (le travail PLDI'21 dont on part est celui d'une équipe) : les points d'arrêt sont volontaires.

## Principes d'architecture

1. **Noyau non préemptible** : interruptions masquées en mode M pendant le noyau. Pour l'utilisateur, une entrée dans le noyau est un pas atomique ; le théorème du compilateur bedrock2 s'applique alors sans modification entre deux événements.
2. **Noyau statique** : 2 à 4 processus fixes, partitions mémoire fixes protégées par PMP, pas d'allocation dynamique, ordonnanceur round-robin sur timer.
3. **Appels système minimaux** : `yield`, `send`/`recv` sur endpoints fixes, `uart_write`, `exit`. Chacun a une spec abstraite.
4. **Stubs assembleur** d'entrée/sortie de trap (~50 instructions) prouvés au niveau ISA sur riscv-coq, puis exposés à bedrock2 comme appels externes spécifiés.
5. Côté CompCert, les appels système sont des **fonctions externes** à trace d'événements.
6. **Toute extension du CPU** (M, Zicsr, traps, timer, PMP) est ajoutée **avec** sa preuve de raffinement, jamais après.

## Écarts au plan

Le plan est révisable (accord de l'utilisateur, 2026-10-09). Chaque écart est daté et justifié ici.

| Date | Écart | Raison |
|---|---|---|
| 2026-10-09 | Distribution WSL sur **C:** (plus de D:), pas d'export/import | Le nouveau PC n'a qu'un disque, C: SSD, 155 Go libres |
| 2026-10-09 | `.wslconfig` : 11 Go / **6** processeurs / swap 8 Go sur `C:\WSL` | Core Ultra 5 226V : 8 threads, pas 12 ; garder 2 threads à Windows |
| 2026-10-09 | GitHub (`kovarci/RISC-V`, privé) devient le dépôt de référence, builds dans `~/risc-v` | Remplace le montage Windows + `updateInstead` ; permet de travailler depuis n'importe quel PC |
| 2026-10-09 | Rocq **9.2.0** / OCaml **4.14.2** retenus, pas « Coq 8.12 » | La CI de bedrock2 compile Kami `rv32i` avec Rocq 9.2 ; CompCert 3.18 l'accepte aussi. L'hypothèse « Kami exige Coq 8.12 » venait d'un README périmé (ADR-0001) |
| 2026-10-09 | Sous-modules **riscv-formal, sail-riscv, riscv-arch-test reportés** à J1/J2 | Inutiles avant J1 ; alourdissent le clone ; le dépôt `riscv-arch-test` a changé de branche par défaut (`act4`) et son choix de version demande une lecture avant épinglage |
| 2026-10-09 | L'audit J1 (matrice + énoncé bout en bout) est fait **avant** J0, par lecture du code | Il ne demande ni Linux ni build ; WSL n'étant pas installé, c'est le travail avançable. Les affirmations restent « lues, non compilées » |
| 2026-10-10 | **Jalon J1b ajouté** : fermer T11/T12 avant d'étendre le CPU | Le premier `Print Assumptions` réel montre que `end2end_lightbulb` publié dépend de l'axiome `cheat` (preuves Kami désactivées) et de 4 lemmes admis volontairement par l'auteur en 2025. Étendre un socle non vérifié n'aurait pas de sens |
| 2026-10-09 | bedrock2 épinglé sur `f3d6551` (2026-09-18), pas sur la pointe de `master` | Dernier commit dont les jobs CI Rocq 9.2 et `master` sont tous deux verts |
| 2026-10-14 | Extension M faite **avant** Zicsr/traps, avec division combinatoire à un cycle | Premier pas de J3 le plus circonscrit (la chaîne de raffinement du pipeline est générique en `AbsExec`, donc seule la dernière marche de preuve change). Un diviseur multi-cycle demande de caler l'étage d'exécution, donc de reprendre les preuves du pipeline : reporté, et la fréquence (5,9 MHz) en est le prix |
| 2026-10-16 | A3 (timer) en **trois paliers** (CSR d'interruption, entrée d'interruption à source logicielle `MSIP`, puis timer externe + fil `MTIP`) ; le timer `mtime`/`mtimecmp` est un **périphérique externe** et son fil est un **oracle** dans la spécification ; le matériel ne prend une interruption qu'**avant une instruction hors accès mémoire** | Riscv-coq ne modélise aucune interruption et n'a pas de CSR `mtimecmp` ; intercepter le comparateur dans le cœur ou prendre l'interruption avant un `lw`/`sw` exigerait un second point d'accroche dans `reqLd`/`reqSt` (invariants mémoire de `ProcThreeStInv.v`). La spécification permissive autorise le retard ; coût : latence bornée par une suite d'accès mémoire, aucune garantie de vivacité (`docs/j3b-zicsr-traps.md` §8) |
| 2026-10-14 | **Option A** (traps matériels dans le pipeline Kami) retenue pour la partie privilégiée, au lieu du repli sans pipeline | Le go/no-go de J1 penchait vers le repli ; les paliers A1 et A2 ont montré que le point d'accroche (`privIs`/`privVal`/`privNpc`/`privNext` dans `AbsExec`) tient sans toucher aux preuves génériques du pipeline. Critères de repli B/C conservés (ADR-0005) |
| 2026-10-14 | **Deux théorèmes** (T-user inchangé, T-priv nouveau) | Garder le théorème de la démo intact ; la plateforme privilégiée (`proofs/priv/`) enveloppe `MinimalMMIO` sans le modifier |
| 2026-10-17 | Interface du fil de timer : **registre `mtip` + règle silencieuse `irqSample` (`Nondet`) + argument de plus aux fonctions `priv*`** (E5), au lieu de `Call irqPoll` (E2) ou méthode d'entrée (E1) du cadrage | Aucun changement de `KamiLabelR`, de `mm` ni de `rv32PrivStr` ; coût très inférieur au critère d'abandon (une puce par lemme d'invariant, un champ d'existence, une instanciation). `docs/j3b-zicsr-traps.md` §8.10 |
| 2026-10-17 | `mip.MTIP` se lit toujours 0 (le fil est un oracle, pas un registre) | Évite un champ `r_mtip` dans la plateforme et un recollement de plus ; écart à l'ISA consigné (`docs/tcb.md`) |
| 2026-10-18 | **riscv-coq patché** (`patches/riscv-coq/0001`) pour connaître les CSR PMP : ses types `CSR`/`CSRField` sont fermés | Seule option conforme à l'ISA (§9.5, option (a) choisie par l'utilisateur) ; la spécification de base n'est plus celle d'amont (écart T2 élargi, `docs/tcb.md`) |
| 2026-10-17 | PMP (A4) proposée **sans vérification d'accès instruction** (chargements et rangements seulement) | Évite de toucher au fetch ; à valider avec l'utilisateur (`docs/j3b-zicsr-traps.md` §9) |
| 2026-10-25 | **C6 ajouté** (correction de la sortie : le port reçoit le message répété), fait avant C1/C2 | Aucun théorème ne disait ce que le système écrit ; travail purement logiciel, avançable sans carte, demandé en recommandation et accepté (« continu d'avancer ») |
| 2026-10-25 | **C7 ajouté** (vivacité de la sortie), fait à la suite de C6 | C6 ne donnait que la sûreté ; l'utilisateur a demandé « Oui, lance C7 » ; la progression du processeur Kami reste hors de portée (sémantique sans équité) |
| 2026-10-27 | **Aizelin Lab, étapes 1 à 4** faites (`lab/`, `verif/lab/tb_lab.v`, `scripts/lab-trace.sh`), avant C1/C2 | Objectif de l'utilisateur « continue à avancer au max » ; la carte manque pour C1/C2 ; le README annonçait le Lab comme brique suivante, faisable sans matériel (mode Laboratoire). Aucune preuve ni aucun fichier du processeur touchés |
| 2026-10-28 | **Spécification exécutable** ajoutée (`proofs/priv/SpecExec.v`, `verif/spec/`, `scripts/spec-check.sh`, [docs/spec-executable.md](docs/spec-executable.md)) : le pas de la spécification privilégiée calculé, prouvé conforme à `sat_step_irq`, extrait en OCaml et rejoué contre les traces d'Aizelin Lab, puis (`spec-random`) contre 100 programmes aléatoires de `gen.py` ; atténue T3 ; puis (`spec-arch`, `spec-priv`) la spécification exécute 44 tests riscv-arch-test avec les mêmes signatures que QEMU, et le matériel prend les mêmes traps que QEMU sur la suite `privilege` ; atténue T2 | Objectif de l'utilisateur « continue à avancer au max » ; QEMU ne convient pas (base de la RAM) et Spike n'est pas installé (téléchargement à valider par l'utilisateur) ; comparer le Verilog simulé à la spécification même des théorèmes est plus fort qu'à un simulateur de référence |
| 2026-10-28 | **`misa` et `fence` modélisés** dans le matériel et la spécification (branche `misa-fence`, [docs/misa-fence-cadrage.md](docs/misa-fence-cadrage.md) §5) : `fence` est un nop **dans riscv-coq** (`patches/riscv-coq/0002`) et non dans la plateforme privilégiée comme le prévoyait le cadrage ; `misa` se lit **`0x40101100`** (I, M **et U**) et non `0x40001100` (I et M) comme demandé | Demandé par l'utilisateur (« modélise misa (MXL=1, Extensions = I et M) et fence (nop) ») ; le nop dans riscv-coq évite la primitive `fence` partout (T-user et T-priv) sans toucher à `SpecExec` ; le bit U : l'ISA le met à 1 quand le mode utilisateur existe, ce qui est le cas de ce cœur (J3b/A3.1) ; la variante du cadrage l'avait oublié. Revenir à `0x40001100` ne change qu'une constante. **Validé par l'utilisateur le 2026-10-28** (« go continue alors », après comparaison des deux options) |
| 2026-10-28 | **Aizelin Lab, vue 3D et programmes nus** (`lab/vue3d.js`, `verif/lab/prog/`, `scripts/lab-prog.sh`) | Demande de l'utilisateur : le Lab « reste trop flou » ; carte FPGA en 3D cliquable, mode où l'on suit chaque information, mode où chaque partie du processeur s'allume selon le programme chargé. Visualisation seulement : aucune preuve ni aucun fichier du processeur ne change |
| 2026-10-28 | **Confrontation au modèle officiel Sail** (branche `spec-sail`, [docs/spec-sail.md](docs/spec-sail.md)) : sail-riscv 0.16 téléchargé (binaire officiel) et configuré comme le cœur ; riscv-arch-test, programmes aléatoires et un catalogue dirigé (`verif/sail/ecarts-isa.S`) exécutés sur Sail, le matériel, QEMU et la spécification | L'utilisateur a choisi « Sail » parmi les outils proposés (Sail, Sail et Spike, rien) ; c'était le premier point faible relevé par l'état de l'art (T2). Résultat : concordance sur le domaine commun, et sept écarts de la spécification à l'ISA jusque-là non listés, consignés sans être corrigés (aucun n'est exercé par le système ; correction possible à la manière de `misa-fence`) |
| 2026-10-28 | **Écarts à l'ISA trouvés par Sail corrigés dans le matériel et la spécification, preuves reprises** (branche `isa-conf`, [docs/spec-sail.md](docs/spec-sail.md) §4) | Demande de l'utilisateur, à la manière de `misa-fence`. Corrigés : champs réservés de `fence`/`fence.i`, `mtval` d'une instruction de 16 bits, CSR inexistantes en trap (carte des 129 CSR de Sail), CSR existantes sans registre lues 0, `mtvec.MODE`, `pmpcfg` W sans R, `mip.MSIP` en lecture seule (choix de l'utilisateur : plus d'interruption logicielle, l'ISA le permet pour un seul cœur). Restent consignés : `mcycle`/`minstret` lus 0 (choix de l'utilisateur ; de vrais compteurs demandent une notion de cycle que la spécification n'a pas), `sfence.vma`, `MPRV`/`TW`, le fil du timer ; et deux choix que l'ISA laisse : `mtval` à 0 sur un trap d'accès CSR, `menvcfg.FIOM` figé |
| 2026-10-30 | **isa-conf 2 : écarts volontaires restants** (branche `isa-conf2`, [docs/isa-conf2-cadrage.md](docs/isa-conf2-cadrage.md)), en trois lots fusionnés à part : A (`sfence.vma`, `uret`, `sret` illégales), B (`mstatus.TW` écrivable, le champ `MPRV` ajouté à l'état), C (`MPRV` effectif) | Proposé à la suite d'`isa-conf`, annoncé, puis accepté par l'utilisateur (« Oui, isa-conf 2 »). Le catalogue étendu à l'espace SYSTEM a mis au jour deux cas de plus : `uret` sans effet, et `sret` en mode M que la spécification ne définissait pas (riscv-coq lisait `SPP`, champ absent). `mtval` reste 0 sur ces traps, comme sur ceux d'accès CSR (Sail y met le mot) |

## Jalons

### J0 — Environnement
- [x] WSL2 + Ubuntu 24.04 sur C: ([docs/setup-wsl.md](docs/setup-wsl.md)), `.wslconfig` — fait le 2026-10-10 ; paquets système installés (Yosys 0.33, nextpnr-ecp5, Verilator 5.020, gcc RISC-V 13.2)
- [x] Switch opam OCaml 4.14.2 + Rocq 9.2.0 (`env/setup-ubuntu.sh opam`) — fait le 2026-10-10
- [x] Lire la CI de bedrock2 ; épingler OCaml/Rocq dans `env/versions.env` (Rocq 9.2.0, OCaml 4.14.2, le 2026-10-09)
- [x] Ajouter en sous-modules (commits épinglés) : bedrock2 (récursif) et CompCert v3.18 — riscv-formal, sail-riscv, riscv-arch-test reportés (voir « Écarts »)
- [x] `make` de bedrock2 vert : 615 `.vo`, aucune erreur, 1796 s sur 6 cœurs (2026-10-10, `make proofs`)
- [x] `Print Assumptions end2end_lightbulb` archivé dans [docs/tcb.md](docs/tcb.md) et [docs/axioms/](docs/axioms/) — **résultat : le théorème publié n'est pas propre** (axiome `cheat` + 4 lemmes admis, T11/T12)
- [x] Expérience : réactiver les 19 preuves Kami désactivées (`skip_proof.sh -r`) et relire les axiomes — fait le 2026-10-10 : 2 fichiers cassés par le changement de numérotation des hypothèses de Rocq, réparés (patch de 15 lignes), `cheat` disparu

**Sortie** : le socle compile chez nous et on connaît ses axiomes. Atteinte, avec un constat qui change le plan : voir « J1b ».

### J1b — Fermer les écarts de preuve du socle *(ajouté le 2026-10-10)*
- [x] T11 : les preuves Kami désactivées compilent sous Rocq 9.2 après réparation de `ProcDecSC.v` et `ProcThreeStInv.v` ; `p4mm_correct` n'a plus que 2 axiomes standard (`patches/kami/`, appliqué par `scripts/j0-build.sh`)
- [x] T12 : les 4 lemmes admis sont démontrés (`execLd`, `execLdZ`, `Consistency.fetch_ok`, `execSt`), patch `patches/bedrock2/` appliqué par `scripts/j0-build.sh`
- [x] `Print Assumptions end2end_lightbulb` ne contient plus que les 3 axiomes standard (relevé le 2026-10-10, [docs/axioms/](docs/axioms/))

**Sortie** : une base réellement vérifiée sur laquelle étendre (J3+), au lieu d'une base dont on croit seulement qu'elle l'est. **Atteinte le 2026-10-10.**

### J1 — Reproduction et audit
- [x] Rejouer la démo ampoule : Kami → Bluespec → `bsc` → Verilog → simulation — **fait le 2026-10-12** ([docs/j1-demo-ampoule.md](docs/j1-demo-ampoule.md)) : chaîne régénérée (`scripts/regen-verilog.sh`, `bsc` 2026.07.1) et comparée au Verilog livré de 2020, 5 650 requêtes identiques instant par instant ; Verilator reste à essayer en J2
- [x] Lire et paraphraser l'énoncé du théorème de bout en bout (fait par lecture le 2026-10-09, dans [docs/gap-analysis.md](docs/gap-analysis.md))
- [x] Remplir la matrice de [docs/gap-analysis.md](docs/gap-analysis.md) (M, Zicsr, traps, privilèges, PMP…) — **par lecture seule, sans build** ; zones non lues listées en fin de document
- [x] **Go/no-go J3** : traps précis dans le pipeline Kami — **go** (option A retenue le 2026-10-14, confirmée par A1 à A3.2 : traps, interruptions et timer sont dans le pipeline, preuves faites)

**Sortie** : `docs/gap-analysis.md` complet.

### J2 — Du RTL aux portes
- [x] Synthèse Yosys vers ECP5, netlist de portes — fait le 2026-10-12 (`scripts/synth-ecp5.sh` : 41 121 LUT4, 2 493 bascules, tient dans un ECP5 85k) ; **refaite le 2026-10-17 avec M, traps, interruptions et timer : 50 096 LUT4, 2 692 bascules, 10 MULT18X18D (≈ 60 %), placement-routage du système 5,83 MHz**
- [~] **Équivalence formelle RTL ↔ netlist** — **partielle** : contrôle borné à 12 cycles sur `mkTop` (`scripts/bmc-equiv.sh`, toutes entrées) ; la preuve non bornée par induction n'a pas abouti avec le flux natif de Yosys ; **avec M (C3, 2026-10-23)** : `eqy` sans équivalence de `mkTop`, contrôle borné à 140 cycles depuis le reset sans écart (ABC bmc3), PDR, interpolation et rIC3 sans verdict, voir [docs/j2-synthese-ecp5.md](docs/j2-synthese-ecp5.md) §2 ter ; T4 reste ouvert
- [x] Simulation gate-level — fait le 2026-10-13 (`scripts/gate-sim.sh`, Verilator) : 5 650 requêtes identiques au RTL ; **refaite avec M** : netlist du système complet identique au RTL (2026-10-25, `scripts/system-gate-sim.sh`), processeur aux portes sur les cinq programmes nus d'Aizelin Lab (2026-10-28, `scripts/prog-gate-sim.sh`) et sur les programmes aléatoires de `gen.py` en six variantes, interruptions, mode U et PMP compris (2026-10-29, `scripts/random-gate-sim.sh`), identiques au RTL
- [~] Harnais **riscv-formal** (port RVFI) et riscv-arch-test sur le Verilog généré — **riscv-arch-test 3.9.1 fait le 2026-10-14** (45 tests RV32I + RV32M identiques à QEMU), **refait le 2026-10-17 sur le Verilog avec traps et timer : 38 identiques, 0 échec, 9 ignorés** (`scripts/arch-test.sh`, [docs/j2-synthese-ecp5.md](docs/j2-synthese-ecp5.md) §3 quater) ; **RVFI / riscv-formal : à faire** (moniteur RVFI en simulation fait le 2026-10-29 : `scripts/rvfi-sim.sh`, 307 exécutions sans écart, `docs/c3-eqy/rvfi-evaluation.md`)
  - *Fait en remplacement partiel (2026-10-13)* : test différentiel aléatoire RV32I contre un interpréteur indépendant (`scripts/rv32i-random.sh`, 2 000 / 2 000 graines) ; il a révélé l'écart T13 (RAM de `system.v`), corrigé à la source le 2026-10-25 (`patches/bedrock2/0008`). Ne remplace ni RVFI ni riscv-arch-test.
- [ ] UART « hello » sur ULX3S (ou simulation)

**Sortie** : logs d'équivalence verts ; bitstream qui tourne ou simulation équivalente.

### J3 — Extensions du CPU (le plus risqué)
Dans l'ordre, chacune avec sa preuve de raffinement :
- [x] Extension M — fait le 2026-10-14 ([docs/j3a-extension-m.md](docs/j3a-extension-m.md)) : preuve de raffinement contre `run1 RV32IM`, `end2end_lightbulb` toujours à 3 axiomes standard, RTL testé (4 000 programmes aléatoires). **Coût : fréquence maximale 5,9 MHz** (division combinatoire en un cycle), 45 % des LUT
- [x] **Zicsr + traps précis** (paliers A0 à A2.3, 2026-10-14 à 2026-10-16, [docs/j3b-zicsr-traps.md](docs/j3b-zicsr-traps.md)) : plateforme privilégiée (A0) ; point d'accroche privilégié dans `AbsExec` et Zicsr sur cinq CSR (A1) ; `ecall`, `ebreak`, `mret`, mot nul, permission CSR (A2.1) ; sauts et branches à cible désalignée (A2.2) ; instruction illégale générale, avec `dec_inv_iff` (A2.3). T-user inchangé, T-priv démontré, 3 axiomes standard
- [x] **Timer et interruptions** (A3, 2026-10-16 à 2026-10-17, [§8](docs/j3b-zicsr-traps.md)) : A3.0 CSR `mstatus`/`mie`/`mip` (champs WARL, `wfi` et `sfence.vma` sans effet) ; A3.1 entrée d'interruption à source `MSIP`, mode U, invariant `priv_quiet` de T-user (patch `bedrock2/0004`) ; **A3.2 interruption de timer** : registre `mtip` + règle `irqSample`, argument `mtip` des fonctions `priv*`, cause MSI/MTI, hypothèse `∀ b` dans T-priv, CLINT (`hw/rtl/clint.v`), extraction `irqIn` (patchs `kami/0008`, `0009`, `bedrock2/0005`). Vérifié depuis un clone neuf, y compris une reproduction entièrement vierge (3 axiomes standard) ; tests `GEN_TIMER` 300/300
- [x] **A4 — Mode U complet + PMP** : cadrage écrit le 2026-10-17 ([§9](docs/j3b-zicsr-traps.md)) ; **A4.0 fait le 2026-10-18** (§9.6, CSR PMP, riscv-coq patché) ; **A4.1 fait le 2026-10-18** (§9.7, `PmpSpec.v`, spécification) ; **A4.2 fait le 2026-10-19** (§9.9 : vérification des accès aux données par le matériel, fautes précises de cause 5 et 7, T-priv démontré, `end2end_lightbulb` inchangé à 3 axiomes standard) ; A4.3 (tests `GEN_PMP` 300/300, synthèse 50 196 LUT4 / 5,80 MHz, riscv-arch-test 38/0/9) fait avec A4.2. Le critère de repli (isolation dans la colle mémoire, ADR-0005 option B) n'a pas été déclenché. Piège de la fin de palier : un cycle d'ordonnancement de `bsc` sur `reqStF`, levé par une méthode `sbNop` qui ne change aucun invariant

**Sortie** : théorème de raffinement du cœur étendu, tests d'architecture verts.

### J4 — Modèle d'exécution du noyau (conception : [docs/j4-modele-noyau.md](docs/j4-modele-noyau.md))
- [x] J4.0 conception (2026-10-19) : décisions K1 à K6
- [x] J4.1 `proofs/priv/KernelModel.v` (`runs`, `runs_add`, `runs_step_embed`) et `proofs/priv/KernelCsr.v` (`step_csrrw_mscratch`, forme « élimination ») faits et compilés le 2026-10-19 ; le pas ordinaire reste à faire (voir [docs/j4-modele-noyau.md](docs/j4-modele-noyau.md) §4)
- [x] J4.2 `trap_entry` prouvé au niveau ISA (2026-10-19) : `KernelMem.v` (lemmes de mémoire), `KernelTrip.v` (triplets `Trip`/`St`), `KernelSaves.v` (`Trip_saves`), `KernelEntry.v` (`trap_entry_correct`, 42 instructions, seul axiome `functional_extensionality_dep`), voir [docs/j4-modele-noyau.md](docs/j4-modele-noyau.md) §5-7
- [x] J4.3 `trap_exit` prouvé (2026-10-19) : `KernelLoads.v`, `KernelExit.v` (`trap_exit_correct`, 35 instructions, `mret` compris), voir [docs/j4-modele-noyau.md](docs/j4-modele-noyau.md) §8
- [x] J4.4 composition (2026-10-19) : `KernelRT.v` (`RT`, `RT_embed`, `RT_after_embed`), `Trip` refondu sur `RT`, `KernelRoundtrip.v` (`kernel_then_exit`), seul axiome `functional_extensionality_dep` ; l'instanciation avec `compiler_correct` pour le noyau réel est laissée à J5, voir [docs/j4-modele-noyau.md](docs/j4-modele-noyau.md) §9

**Sortie** : lemme d'entrée/sortie de trap composable avec `compiler.Pipeline.compiler_correct`.

### J5 — Micronoyau
- [x] Spec abstraite et théorème d'isolation (2026-10-20) : `proofs/kernel/AbsKernel.v`, voir [docs/j5-micronoyau.md](docs/j5-micronoyau.md)
- [x] Code bedrock2 : `send`, `recv`, `syscall`, `kernel_trap` (2026-10-20, `proofs/kernel/K*.v`)
- [x] Correction fonctionnelle contre `AbsKernel.step` : `send_ok`, `recv_ok`, `syscall_ok`, `kernel_trap_ok` (0 axiome, [docs/j5-micronoyau.md](docs/j5-micronoyau.md) J5.3d) ; reste `compiler_correct` (J5.4)
- [x] Noyau compilé + sortie (2026-10-20) : `kernel_trap_compiled`, `kernel_roundtrip` (2 axiomes standard, [docs/j5-micronoyau.md](docs/j5-micronoyau.md) J5.4) ; théorème d'isolation concret `KIso.isolation_concrete` (J5.5, 0 axiome) ; restent la liaison machine↔modèle (hypothèse `CUser`, induction sur les exécutions machine) et J6

**Sortie** : noyau prouvé contre la spec abstraite, avec raffinement sur riscv-coq.

### J6 — Programmes utilisateur
- [x] C freestanding compilé par CompCert (2026-10-20, `scripts/setup-compcert.sh`, `scripts/build-user.sh`, [docs/j6-programmes-utilisateur.md](docs/j6-programmes-utilisateur.md)) ; ABI : entiers seulement, contrôle anti-flottants
- [x] Bibliothèque de syscalls (`sw/user/sys.s`, `syscall.h`)
- [x] **Validateur de traduction** (2026-10-20, `proofs/user/Validate.v`, `scripts/validate-user.sh`) : décodeur Coq de riscv-coq qui vérifie le binaire final contre le `.s` de CompCert
- [x] Démo (2026-10-20, `scripts/demo.sh`, [docs/j6-programmes-utilisateur.md](docs/j6-programmes-utilisateur.md)) : 2 processus CompCert qui communiquent par IPC via le noyau bedrock2 sur le RTL (Verilator), sortie sur le port de sortie (registre LED) ; limites listées dans le doc
- [x] Cycle d'une trap prouvé de bout en bout côté noyau (2026-10-20) : `trap_cycle` (vecteur → noyau → sortie) et `user_trap_cycle` (depuis l'`ecall` en mode U, `KernelUser.v`, `KChain3.v`), voir [docs/j6-programmes-utilisateur.md](docs/j6-programmes-utilisateur.md) 
- [x] Confinement du mode utilisateur (2026-10-20) : `KChain4.user_phase_cycle` (toute exécution RV32IM en mode U ne touche pas au noyau, grâce à la PMP, puis le cycle du noyau s'applique) ; ferme l'hypothèse `CUser` ; restent le bouclage des phases (J8), les instructions CSR utilisateur sans trap, la sûreté globale, le plan mémoire vérifié sur l'image
- [x] `boot.s` prouvé (2026-10-20) : `KernelBoot.boot_correct` (les 22 instructions `addi`/`lui`/`csrrw` puis `mret` installent `mtvec = 0x100`, `mscratch = 0x840`, `mepc = 0x2000`, la PMP de la démo, `mstatus = 0`, et arrivent en mode U à `0x2000`), mots machine contrôlés contre l'assembleur (`scripts/check-boot.sh`) ; `KChain5.boot_phase_cycle` branche cet état sur `user_phase_cycle` (les hypothèses sur les CSR disparaissent) ; restent la disposition de l'image (entrée à `0x100`, contexte 0 à `0x840`, noyau sous `0x2000`) et les points ci-dessus
- [x] Bouclage des phases (2026-10-21, J8 partiel) : `KChain6.loop_step` (après une phase utilisateur et le cycle du noyau, l'état utilisateur de sortie satisfait de nouveau les hypothèses de `user_phase_cycle`), `Live`/`live_all`, `KChain7.boot_live` (depuis le démarrage, autant de cycles complets qu'on veut sous les hypothèses de disposition `Stat`/`DynBoot` et la sûreté `UT` des états bons) ; pour cela : spécification du noyau renforcée (`ctxs_rel` : les mots `ksp` survivent), code d'entrée dans `Rexec`, registres définis après `trap_exit` ; restent `UT` (J7), `Ph_other`, la disposition vérifiée sur l'image
- [x] `Ph_other` fermé (2026-10-21) : une instruction CSR de niveau utilisateur sans trap est un pas ordinaire de la phase (`Ph_oth`, `PC_OtherNext`) ; aucun CSR du cœur (PMP, vecteur de trap) n'est accessible en mode U (`cfive_machine`) ; restent `UT` (J7) et la disposition de l'image

**Sortie** : démo sur FPGA ou simulation, noyau compilé par bedrock2, utilisateurs par CompCert.

### J7 — Pont CompCert ↔ riscv-coq *(étendu, recherche)*
- [ ] Théorème de simulation `Asm` CompCert → riscv-coq, ou validateur par programme si la preuve générale est trop chère
- [x] Étape 1 (2026-10-21, périmètre « binaire des deux programmes ») : règles d'introduction `UT_*` (`KernelUT.v`), code machine des programmes (`KernelProgs.v`), phases du producteur (`KernelUProd.v`) et du consommateur (`KernelUCons.v`) jusqu'à chaque `ecall` ; PMP à code non inscriptible (`pmpcfg0 = 0x0B0B0D08`, `lo = 0x4000`, piles dans la RAM 0x4000–0x8000)
- [x] Étape 2 (2026-10-21) : invariant système (`Good2`, `CtxAll`), `user_UT`, `loop_step2`, `live_all2`, `boot_live2` ; reste la sûreté du noyau `KSafe` (hypothèse) et la vérification depuis un clone neuf

**Sortie** : écart retiré de [docs/tcb.md](docs/tcb.md).

### J8 — Théorème de bout en bout
- [ ] Composition : isolation du noyau + CompCert + raffinement du CPU
- [ ] `Print Assumptions` sans axiome inattendu

**Sortie** : `proofs/system/` compile.

### J9 — ASIC *(étendu)*
- [ ] OpenLane 2, sky130 ou gf180
- [ ] Simulation gate-level

**Sortie** : GDS qui passe DRC/LVS.

## Bilan au 2026-10-21

| Palier | Date | Résultat |
|---|---|---|
| J0–J2 | 10-10 à 10-13 | Environnement, socle réellement vérifié (3 axiomes standard), Verilog régénéré, synthèse ECP5, simulation aux portes |
| J3 | 10-14 à 10-19 | Extension M, Zicsr, traps, interruptions, timer, PMP ; T-user inchangé, T-priv démontré |
| J4 | 10-19 | `trap_entry`, `trap_exit` prouvés au niveau ISA |
| J5 | 10-20 | Micronoyau bedrock2 prouvé et compilé, isolation |
| J6 | 10-20 à 10-21 | Programmes CompCert, validateur, démo RTL, `trap_cycle`, confinement par la PMP, `boot.s` prouvé, bouclage des phases, `Ph_other` |
| J7 | 10-21 | `UT` prouvé sur le code machine des deux programmes (`KernelUT/UProd/UCons/USys`), invariant `Good2`, `loop_step2`, `live_all2`, `boot_live2` |

**Décisions de la période (2026-10-21).** (1) Périmètre de J7 = binaire des deux programmes, pas de théorème de simulation général. (2) PMP à code non inscriptible (`pmpcfg0 = 0x0B0B0D08`, `lo = 0x4000`, piles dans la RAM) pour que le code utilisateur entre dans `Rexec` et reste exécutable après le noyau ; prix consigné dans `docs/tcb.md` (plage `[0x4000, 0x10012000)` inscriptible). (3) Le noyau garantit `pc` sauvé + 4 (`ctxs_trap`). (4) La sûreté du noyau reste une hypothèse explicite (`KSafe`).

## Plan de fin de projet (2026-10-21)

Chaque ligne : ce qu'il faut, difficulté, dépendance. « Fait » = commité et vérifié depuis un clone neuf.

**A. Fermer les hypothèses du théorème de bouclage (logiciel, faisable ici)**
1. **A1 — Disposition de l'image par calcul** : instancier `Params` avec les adresses réelles de `scripts/mk-image.py` (entrée 0x100, noyau 0x280, contextes 0x840, piles 0x1000–0x1800, code utilisateur 0x2000–0x3080) et démontrer les conditions arithmétiques de `Stat` ; `Hklt` (l'empreinte du noyau est sous `lo`) par calcul d'empreintes. Difficulté moyenne (≈ 300–500 lignes Coq). Dépend de rien.
2. **A2 — État d'amorçage (fait le 2026-10-24 : `KImageHex2.dynboot_hex` démontre `DynBoot`/`UHi` pour la RAM remplie avec les octets réels de `program0..3.hex`, transcrits en Coq par `scripts/hex-to-coq.py` dans `KImageWords.v` ; `check-image.py` n'est plus qu'un contrôle indépendant)** : démontrer `DynBoot`, `UHi` et `CtxAll` initial pour l'image de `mk-image.py` (contenu des contextes, files vides, RAM présente). Difficulté moyenne. Dépend de A1.
3. **A3 — Énoncé final J8 (fait : `KFinal.system_runs`, puis `system_runs_hex` sur l'image réelle et `KReset.system_from_reset` depuis l'état de reset le 2026-10-24, `Hled` démontrée, `boot.s` en forme introduction `KernelBootRT.boot_RT` ; restent `hw_ok` au reset et registres définis)** : un théorème unique `system_runs` (de l'état de reset, autant de cycles qu'on veut) avec sa liste d'axiomes et les seules hypothèses `KSafe`, `Hled`, reset. Difficulté faible. Dépend de A1, A2.
4. **A4 — Lien avec l'isolation abstraite (fait : `LiveA`, `system_runs_abs`, `abs_isolation` ; version reliée à chaque phase et composée avec le processeur le 2026-10-25 : `KChain10.good2L_step`, `KHwL.hw_system_abs` ; reste l'hypothèse de modèle `CUser`)** : chaque cycle du système raffine un pas de `AbsKernel.step` (déjà dans `KPostM`) ; énoncer que la suite des états abstraits est une `CRun`, ce qui applique `isolation_concrete` aux exécutions réelles. Difficulté moyenne à élevée (renforcer `Live`). Dépend de A3.
4bis. **A5 — Lien entre le processeur Kami et la machine de reset (ajouté le 2026-10-24 ; **fait le 2026-10-25 : `KHw.hw_system`**, 3 axiomes standard ; étapes : `proofs/priv/KamiPrivEnd.v`, `prelated_init`, `p4mm_priv_sound`)** : T-priv sur toute exécution du processeur pipeliné depuis la mise sous tension, pour tout invariant de pas de la plateforme privilégiée ; `hw_ok` et les registres définis démontrés de l'état initial de Kami. Constat en chemin : `Live` ne relie à l'exécution que la première phase (`Next` quantifie existentiellement l'entrée du noyau et l'état suivant) ; **A5.1 fait le 2026-10-24** : `KChain9.good2_step`, `LiveC`, `KFinalC.system_from_reset_C` (phases reliées). Reste ensuite à composer `system_from_reset_C` avec `p4mm_priv_sound` : invariant de pas tiré de `RT`, exclusion des interruptions (aucune écriture de `mie`/`mip`), égalité `riscvMemInit` = `img_mem`, simulation `kamiXAddrs` ⊇ `xs_img2`, instanciation des cartes. Difficulté élevée (plusieurs jours). Dépend de A3.

**B. Sûreté du noyau `KSafe` (le gros chantier)**
5. **B1 — Règles d'introduction du mode M (fait : `KernelMT.v`, `KernelMT2.v` ; stubs `tramp_RT`, `trap_exit_RT`, `trap_entry_RT`)** pour les ≈ 90 instructions des stubs (`csrrw`, `csrrs`, `lw`, `sw`, `addi`, `jal`, `mret`…), sur le modèle de `KernelUT.v`. Difficulté moyenne (long, répétitif).
6. **B2 — Accès du noyau compilé (fait : `RT_embed_S`, `RT_frame`, `gate_img`, `RT_embed_restricted` ; appliqué à `compiler_correct_wp`)** (obstacle de `docs/tcb.md`) : soit prouver que tout accès du code généré est aligné, soit retirer l'exigence en rendant le mode M insensible aux frontières PMP (touche T-priv). Difficulté élevée : décision d'architecture. **Bloquant pour `KSafe`.**
7. **B3 — fait le 2026-10-22 (`ksafe_img`, `KRTEmbed.v`, `KSafeImg.v`)** : terminaison du cycle du noyau (déjà fournie par `compiler_correct_wp`), assemblage de `RT t PostU`. Dépend de B1, B2.

**C. Matériel et chaîne de synthèse (demande une carte ou des outils)**
8. **C1 — Essai sur carte** : brochage de la carte achetée (`UART_PIN`), vérifier fréquence, afficher le message. Dépend de l'achat.
9. **C2 — Modèle `DP16KD`** confronté au composant réel (par le comportement sur carte). Dépend de C1.
10. **C3 — Équivalence RTL↔netlist non bornée (`eqy`)**, RVFI + riscv-formal. **Tenté les 2026-10-23/24, non abouti** : eqy (111 partitions sur 261, contre-exemples d'origine indéterminée), PDR/interpolation d'ABC, rIC3 (IC3 et k-induction) sans verdict ; seul résultat positif, aucun écart sur 140 cycles depuis le reset avec M (BMC d'ABC). RVFI évalué, non réalisé (mise à jour du 2026-10-29 : le banc d'Aizelin Lab fournit presque tout le port ; obstacle, le chargement du programme au reset, à contourner par une greffe). Suite possible : invariants de pipeline écrits à la main (long, incertain). Détail `docs/j2-synthese-ecp5.md` §2 ter.
11. **C4 — Isolation mémoire entre les deux processus et vérification du fetch** : **fait** (théorème dans l'exécution le 2026-10-25 : `KIsoMem.good2L_iso_step`, `KHwIso.hw_system_iso` ; C4a le 2026-10-23 : PMP par processus écrite par le stub de sortie, `user_store_confined` ; C4b le 2026-10-24 : faute de fetch de cause 1 dans le cœur, T-priv étendu, tests `GEN_PMP` ; C4c le 2026-10-25 : PMP par processus adresses comprises, routines de réglage appelées par le stub de sortie, le code de chaque processus n'est plus lisible ni exécutable par l'autre, `user_load_confined`/`user_fetch_confined`). Détail `docs/c4-isolation-memoire.md`.
12. **C5 — ASIC (J9)** : hors de portée sans accès à une fonderie ; seulement des études (Yosys/OpenROAD).
13. **C6 — Correction de la sortie** (ajouté et fait le 2026-10-25, [docs/c6-sortie.md](docs/c6-sortie.md)) : `KHwOut.hw_output` — toute trace de `p4mm` depuis la mise sous tension est reliée au journal `outlog j` : les écritures sur le port 0x1001200c de `msg[0] << 16`, `msg[1] << 16`, …, dans l'ordre, et rien d'autre (sûreté ; 3 axiomes standard). Le journal des entrées-sorties est maintenant suivi par toutes les preuves (programmes, stubs, noyau compilé) ; automate des valeurs `KOut.Auto`.
14. **C7 — Vivacité de la sortie** (ajouté et fait le 2026-10-25, [docs/c7-vivacite.md](docs/c7-vivacite.md)) : `KLive.system_output_live` — depuis le reset, pour tout `n`, toute exécution de la machine de spécification atteint un état de journal `outlog n` (mesure `KOut.mu` : au plus quatre phases par caractère) ; 2 axiomes standard. Complément `KHwLive.hw_output_live` (même jour, branche `c7-hw`) : pour toute trace du processeur, la machine reliée a pour journal `outlog j` et, pour tout `n`, toute exécution de la spécification depuis elle écrit au moins `n` caractères (3 axiomes standard). Pas de progression démontrée du processeur Kami lui-même (sémantique sans équité ; écart T14 de `docs/tcb.md`).
15. **T14 — Progrès du pipeline Kami** (cadré et mesuré le 2026-10-25, [docs/t14-progres-pipeline.md](docs/t14-progres-pipeline.md), **fait le 2026-10-27**) : énoncé visé `p4mm_output_progress` (toute trace de `p4mm` se prolonge en une trace qui écrit `n` caractères) ; cinq paliers, 6 à 10 semaines, risque élevé (relation d'états `p4mm` ↔ `proc` à exporter des preuves de Kami, construction de `Step` dans un état symbolique) ; mesure : sur la démo, jamais plus de 8 cycles sans retrait d'instruction sur 10 000 000 cycles (`verif/demo/tb_retire.v`). **T14.2 fait le 2026-10-25** (« Oui, lance T14.2 ») : `KamiProgress.proc_progress` — de tout état atteignable de la spécification `proc` relié à une machine de la plateforme privilégiée, une suite finie de pas mène à un état relié à une issue du pas `run1` (pas de Kami construits explicitement, chargement du programme compris ; axiomes de T-priv). **T14.3 fait le 2026-10-26** (sur décision explicite) : `KamiPipeRelD.p4mm_proc_stepSim`, `p4mm_step_rel`, `PipeRS_table` — la relation d'états entre le pipeline `p4mm` et `proc` est exportée des preuves de Kami (simulations règle par règle rejouées, composées par une simulation par pas ; aucun fichier de Kami modifié ; mêmes axiomes) : tout pas de `p4mm` est un pas, éventuellement vide, de `proc`, et la règle de `proc` se lit dans le nom de la règle de `p4mm` ([docs/t14-progres-pipeline.md](docs/t14-progres-pipeline.md) §7 ; estimation 2 à 4 semaines, réel : 1 jour). **T14.4 fait le 2026-10-26** (« Oui, lance T14.4 ici ») : `KamiPipeProg.p4mm_progress` — depuis tout état atteignable du pipeline `p4mm`, une suite de pas construite (au plus 11 pas de service une fois le programme chargé) retire une instruction, et `p4mm_progress_rel` la lit dans `proc` comme des pas vides puis une règle d'exécution (pas de Kami construits explicitement, invariants de Kami transportés par la relation de T14.3, deux invariants de progrès ajoutés dans le style de Kami, mesure de décroissance ; [docs/t14-progres-pipeline.md](docs/t14-progres-pipeline.md) §8 ; estimation 2 à 4 semaines, réel : 1 jour). **T14.5 fait le 2026-10-27** (objectif de l'utilisateur : « continue à avancer au max sur le projet ») : `KHwProg.p4mm_output_progress` — toute trace du processeur pipeliné depuis la mise sous tension se prolonge, par une suite finie de pas de Kami, en une trace dont les événements MMIO sont exactement les `j ≥ n` premiers caractères du message, pour tout `n` ; `hw_output_progress` y joint la sûreté de C6. Partie matérielle générique `KamiHwProg.p4mm_spec_progress` (T14.4 itéré, lu dans `proc` par T14.3 puis dans la spécification par T-priv, mesure du chargement du programme), partie noyau par `KHwProg.liveI_ev` (la vivacité de C7 avec interruptions, sur la machine ombre) ; [docs/t14-progres-pipeline.md](docs/t14-progres-pipeline.md) §9 ; estimation 2 à 3 jours, réel : une demi-journée. L'énoncé visé de T14 est démontré ; restent hors de portée le temps réel (pas de Kami, pas des cycles) et l'ordonnanceur de `bsc` (T3).

**Ordre d'exécution** : A1 → A2 → A3 → A4, puis B1 (en attendant la décision sur B2), C3 ; C1/C2/C4 quand la carte est disponible. **Bilan au 2026-10-25** : A1–A5, B1–B3, C4, C6, C7 faits (A5 : le système composé avec le processeur Kami, `KHw.hw_system`, et avec le lien abstrait de chaque phase, `KHwL.hw_system_abs`) ; C3 tenté sans verdict ; T14 clos le 2026-10-27 (T14.2 à T14.5 faits : la spécification `proc` progresse, la relation `p4mm` ↔ `proc` est exportée, le pipeline retire toujours une instruction, et la sortie du processeur pipeliné progresse, `KHwProg.p4mm_output_progress`) ; restent C1/C2 (carte) et C5.

## Limites connues

Voir [docs/tcb.md](docs/tcb.md). En résumé : outils non prouvés (Rocq, Bluespec, Yosys, nextpnr, assembleur, CompCert) ; spécifications privilégiées écrites ici ; mémoire externe et son initialisation par les `.hex` modélisées (`img_vec`) ; fil de timer comme oracle ; l'isolation mémoire démontrée dans l'exécution (`hw_system_iso`) porte sur les écritures et passe par les preuves des deux binaires, le confinement des lectures et du fetch est local (`user_load_confined`, `user_fetch_confined`) ; interruptions modélisées mais désactivées par l'image (`IrqOff`, pas de préemption) ; ≈ 6 MHz, aucun essai sur carte.

## Pistes d'amélioration

- **Fréquence et surface** : diviseur multi-cycle ; réduire les LUT avant la PMP.
- **Interruptions** : `mip.MTIP` lisible, `mtvec` vectoriel (A3.3), interruption avant chargement/rangement (partage le second point d'accroche de la PMP), `MEIP`.
- **Preuves** : sélections par structure plutôt que par numéro d'hypothèse ; sessions `rocq repl` persistantes pour les preuves du pont (15 à 35 min par compilation sinon) ; découper `KamiRiscvStep.v`.
- **Vérification** : `eqy`, RVFI + riscv-formal (port et obstacle du chargement au reset relevés le 2026-10-29, `docs/c3-eqy/rvfi-evaluation.md`), carte ULX3S ; spécification exécutable (faite le 2026-10-28, rangements comparés au bus, 1 100 programmes aléatoires, `misa` et `fence` modélisés, comparaison à Sail faite) : traces avec interruptions du timer (comparateur hors de la plateforme FE310) ; `system.v` écrit à la main vérifié formellement (fait le 2026-10-30, `scripts/formal-system.sh` : RAM ≡ mémoire de Kami, CLINT, décodage, émetteur série, files `FIFO2` de `Top.bsv`, protocole du processeur engendré) ; étages du processeur engendré confrontés règle par règle à l'ISA, aux règles de Kami et à la spécification privilégiée, invariant des époques par induction (fait le 2026-10-31, `docs/t3-m-formel.md` : T3 atténué).
- **Outillage** : `j0-build.sh` idempotent ; un seul script qui régénère tous les patchs (pièges rencontrés : fichiers ignorés par `.gitignore`, ordre des patchs) ; intégration continue (**légère, faite le 2026-10-31** : `.github/workflows/verif-legere.yml`, à chaque poussée sur `main`, documentation bilingue, les dix tâches formelles de `system.v` et, depuis le même jour, les tâches de moins d'une minute de `mkTop.v` sur la copie figée `verif/formal/gen/` et l'extension M compilée par le `bsc` publié, avec OSS CAD Suite, deux minutes environ ; les builds Rocq, la synthèse et les simulations restent hors CI).
- **Isolation** : vérification d'accès instruction, régions PMP supplémentaires.

## Risques

| Risque | Parade |
|---|---|
| Dérive des versions Rocq/Coq (Kami est ancien) | Versions épinglées dans `env/versions.env`, jamais `opam upgrade` ; Kami utilisé uniquement via la copie vendorée de bedrock2 |
| Builds longs, 15,7 Go de RAM | `.wslconfig` 11 Go pour WSL, `make -j6` (`JOBS=` réglable) |
| Traps précis dans un pipeline Kami | **Levé** (A1 à A4.2 faits, 2026-10-14 à 2026-10-19) : traps, interruptions, timer et fautes d'accès PMP |
| CompCert suppose RV IMFD + ABI hard-float (ILP32D), le CPU n'a pas F/D | Programmes entiers uniquement ; ABI vérifiée en J6 |
| Disque (C: 155 Go libres, SSD unique) | Distro WSL sur C:, purge régulière des artefacts de build |
| Licence CompCert (non commercial pour la version libre) | Usage recherche/éducatif ; à revoir avant toute diffusion commerciale |
| Surface de la puce (≈ 60 % de l'ECP5-85k) et fréquence (≈ 6 MHz) | Mesurer à chaque palier ; réduire avant la PMP ; diviseur multi-cycle |
| Preuves du pont fragiles (numéros d'hypothèses) et builds longs | Sélections par structure, `quiet_prop` opaque, sessions `rocq repl` ; reproduction depuis un clone neuf avant chaque fusion |
| PMP : second point d'accroche dans les accès mémoire du pipeline (A4.2) | **Levé** le 2026-10-19 (A4.2 fait) ; le critère de repli du cadrage (§9.4) n'a pas servi |
