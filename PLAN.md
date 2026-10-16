# Feuille de route

Plan rédigé le 2026-10-09. Chaque jalon livre quelque chose d'utilisable seul. J0–J2 donnent déjà une chaîne « CPU vérifié → portes logiques ». J3–J8 forment un projet de recherche de longue haleine (le travail PLDI'21 dont on part est celui d'une équipe) : les points d'arrêt sont volontaires.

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
- [ ] **Go/no-go J3** : traps précis dans le pipeline Kami faisables, ou repli sur un cœur sans pipeline pour la partie privilégiée — avis provisoire écrit (penche vers le repli), à confirmer après build

**Sortie** : `docs/gap-analysis.md` complet.

### J2 — Du RTL aux portes
- [x] Synthèse Yosys vers ECP5, netlist de portes — fait le 2026-10-12 (`scripts/synth-ecp5.sh` : 41 121 LUT4, 2 493 bascules, tient dans un ECP5 85k)
- [~] **Équivalence formelle RTL ↔ netlist** — **partielle** : contrôle borné à 12 cycles sur `mkTop` (`scripts/bmc-equiv.sh`, toutes entrées) ; la preuve non bornée par induction n'a pas abouti avec le flux natif de Yosys ; `eqy` (absent d'Ubuntu) à installer pour la suite, voir [docs/j2-synthese-ecp5.md](docs/j2-synthese-ecp5.md)
- [x] Simulation gate-level — fait le 2026-10-13 (`scripts/gate-sim.sh`, Verilator) : 5 650 requêtes identiques au RTL
- [~] Harnais **riscv-formal** (port RVFI) et riscv-arch-test sur le Verilog généré — **riscv-arch-test 3.9.1 fait le 2026-10-14** (45 tests RV32I + RV32M identiques à QEMU, `scripts/arch-test.sh`, [docs/j2-synthese-ecp5.md](docs/j2-synthese-ecp5.md) §3 quater) ; **RVFI / riscv-formal : à faire**
  - *Fait en remplacement partiel (2026-10-13)* : test différentiel aléatoire RV32I contre un interpréteur indépendant (`scripts/rv32i-random.sh`, 2 000 / 2 000 graines) ; il a révélé l'écart T13 (RAM de `system.v`). Ne remplace ni RVFI ni riscv-arch-test.
- [ ] UART « hello » sur ULX3S (ou simulation)

**Sortie** : logs d'équivalence verts ; bitstream qui tourne ou simulation équivalente.

### J3 — Extensions du CPU (le plus risqué)
Dans l'ordre, chacune avec sa preuve de raffinement :
- [x] Extension M — fait le 2026-10-14 ([docs/j3a-extension-m.md](docs/j3a-extension-m.md)) : preuve de raffinement contre `run1 RV32IM`, `end2end_lightbulb` toujours à 3 axiomes standard, RTL testé (4 000 programmes aléatoires). **Coût : fréquence maximale 5,9 MHz** (division combinatoire en un cycle), 45 % des LUT
- [ ] Zicsr + traps précis (vidage du pipeline) — **option A retenue le 2026-10-14**, plan et étapes A0–A4 dans [docs/j3b-zicsr-traps.md](docs/j3b-zicsr-traps.md) (A0 fait : plateforme privilégiée + lemme d'enfouissement, `proofs/priv/`)
- [ ] Timer et interruptions (A3, **cadré le 2026-10-16**, [docs/j3b-zicsr-traps.md](docs/j3b-zicsr-traps.md) §8) : A3.0 CSR `mstatus`/`mie`/`mip`, A3.1 entrée d'interruption (source `MSIP`), A3.2 timer MMIO `mtime`/`mtimecmp` externe + fil `MTIP` (oracle dans la spécification)
- [ ] Mode U + PMP

**Sortie** : théorème de raffinement du cœur étendu, tests d'architecture verts.

### J4 — Modèle d'exécution du noyau
- [ ] Spec « noyau en mode M, interruptions masquées » sur riscv-coq
- [ ] Stubs `trap_entry` / `trap_exit` prouvés au niveau ISA

**Sortie** : lemme d'entrée/sortie de trap composable avec `compiler.Pipeline.compiler_correct`.

### J5 — Micronoyau
- [ ] Spec abstraite : processus, endpoints, ordonnanceur, partitions
- [ ] Code bedrock2 (+ LiveVerif)
- [ ] Correction fonctionnelle de chaque appel système
- [ ] Théorème d'isolation

**Sortie** : noyau prouvé contre la spec abstraite, avec raffinement sur riscv-coq.

### J6 — Programmes utilisateur
- [ ] C freestanding compilé par CompCert (`-nostdlib`, runtime `__compcert_*`, linker script, ABI ILP32D vérifiée)
- [ ] Bibliothèque de syscalls
- [ ] **Validateur de traduction** : décodeur Coq de riscv-coq qui vérifie le binaire final contre le `.s` de CompCert
- [ ] Démo : 2–3 processus qui communiquent par IPC et écrivent sur l'UART

**Sortie** : démo sur FPGA ou simulation, noyau compilé par bedrock2, utilisateurs par CompCert.

### J7 — Pont CompCert ↔ riscv-coq *(étendu, recherche)*
- [ ] Théorème de simulation `Asm` CompCert → riscv-coq, ou validateur par programme si la preuve générale est trop chère

**Sortie** : écart retiré de [docs/tcb.md](docs/tcb.md).

### J8 — Théorème de bout en bout
- [ ] Composition : isolation du noyau + CompCert + raffinement du CPU
- [ ] `Print Assumptions` sans axiome inattendu

**Sortie** : `proofs/system/` compile.

### J9 — ASIC *(étendu)*
- [ ] OpenLane 2, sky130 ou gf180
- [ ] Simulation gate-level

**Sortie** : GDS qui passe DRC/LVS.

## Risques

| Risque | Parade |
|---|---|
| Dérive des versions Rocq/Coq (Kami est ancien) | Versions épinglées dans `env/versions.env`, jamais `opam upgrade` ; Kami utilisé uniquement via la copie vendorée de bedrock2 |
| Builds longs, 15,7 Go de RAM | `.wslconfig` 11 Go pour WSL, `make -j6` (`JOBS=` réglable) |
| Traps précis dans un pipeline Kami | Décision go/no-go après J1 ; repli cœur sans pipeline |
| CompCert suppose RV IMFD + ABI hard-float (ILP32D), le CPU n'a pas F/D | Programmes entiers uniquement ; ABI vérifiée en J6 |
| Disque (C: 155 Go libres, SSD unique) | Distro WSL sur C:, purge régulière des artefacts de build |
| Licence CompCert (non commercial pour la version libre) | Usage recherche/éducatif ; à revoir avant toute diffusion commerciale |
