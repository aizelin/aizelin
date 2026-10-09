# Feuille de route

Plan rédigé le 2026-10-09. Chaque jalon livre quelque chose d'utilisable seul. J0–J2 donnent déjà une chaîne « CPU vérifié → portes logiques ». J3–J8 forment un projet de recherche de longue haleine (le travail PLDI'21 dont on part est celui d'une équipe) : les points d'arrêt sont volontaires.

## Principes d'architecture

1. **Noyau non préemptible** : interruptions masquées en mode M pendant le noyau. Pour l'utilisateur, une entrée dans le noyau est un pas atomique ; le théorème du compilateur bedrock2 s'applique alors sans modification entre deux événements.
2. **Noyau statique** : 2 à 4 processus fixes, partitions mémoire fixes protégées par PMP, pas d'allocation dynamique, ordonnanceur round-robin sur timer.
3. **Appels système minimaux** : `yield`, `send`/`recv` sur endpoints fixes, `uart_write`, `exit`. Chacun a une spec abstraite.
4. **Stubs assembleur** d'entrée/sortie de trap (~50 instructions) prouvés au niveau ISA sur riscv-coq, puis exposés à bedrock2 comme appels externes spécifiés.
5. Côté CompCert, les appels système sont des **fonctions externes** à trace d'événements.
6. **Toute extension du CPU** (M, Zicsr, traps, timer, PMP) est ajoutée **avec** sa preuve de raffinement, jamais après.

## Jalons

### J0 — Environnement
- [ ] WSL2 + Ubuntu 24.04 sur D: ([docs/setup-wsl.md](docs/setup-wsl.md)), `.wslconfig`
- [ ] Lire la CI de bedrock2 ; épingler OCaml/Rocq/dune dans `env/versions.env`
- [ ] Ajouter en sous-modules (commits épinglés) : bedrock2 (récursif), CompCert, riscv-formal, sail-riscv, riscv-arch-test
- [ ] `make` de bedrock2 vert
- [ ] `Print Assumptions end2end_lightbulb` archivé dans `docs/tcb.md`

**Sortie** : le socle compile chez nous et on connaît ses axiomes.

### J1 — Reproduction et audit
- [ ] Rejouer la démo ampoule : Kami → Bluespec → `bsc` → Verilog → Verilator
- [ ] Lire et paraphraser l'énoncé du théorème de bout en bout
- [ ] Remplir la matrice de [docs/gap-analysis.md](docs/gap-analysis.md) (M, Zicsr, traps, privilèges, PMP…)
- [ ] **Go/no-go J3** : traps précis dans le pipeline Kami faisables, ou repli sur un cœur sans pipeline pour la partie privilégiée

**Sortie** : `docs/gap-analysis.md` complet.

### J2 — Du RTL aux portes
- [ ] Synthèse Yosys vers ECP5, netlist de portes
- [ ] **Équivalence formelle RTL ↔ netlist** (`eqy` / SymbiYosys)
- [ ] Simulation gate-level
- [ ] Harnais **riscv-formal** (port RVFI) et riscv-arch-test sur le Verilog généré
- [ ] UART « hello » sur ULX3S (ou simulation)

**Sortie** : logs d'équivalence verts ; bitstream qui tourne ou simulation équivalente.

### J3 — Extensions du CPU (le plus risqué)
Dans l'ordre, chacune avec sa preuve de raffinement :
- [ ] Extension M (si absente)
- [ ] Zicsr + traps précis (vidage du pipeline)
- [ ] Timer MMIO (mtime / mtimecmp)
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
| Builds longs, 15,6 Go de RAM | `.wslconfig` ≈ 11–12 Go pour WSL, `make -j` limité |
| Traps précis dans un pipeline Kami | Décision go/no-go après J1 ; repli cœur sans pipeline |
| CompCert suppose RV IMFD + ABI hard-float (ILP32D), le CPU n'a pas F/D | Programmes entiers uniquement ; ABI vérifiée en J6 |
| Disque (C: 38 Go, D: 29 Go libres au départ) | Distro WSL sur D:, purge régulière des artefacts de build |
| Licence CompCert (non commercial pour la version libre) | Usage recherche/éducatif ; à revoir avant toute diffusion commerciale |
