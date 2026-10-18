# Pile vérifiée RISC-V, du silicium au logiciel

Un processeur RISC-V décrit en Coq/Rocq (Kami), **prouvé équivalent à la spécification du jeu d'instructions** (riscv-coq), synthétisé en portes logiques pour un FPGA, et destiné à exécuter un micronoyau et des programmes compilés par des compilateurs eux aussi prouvés (bedrock2 pour le noyau, CompCert pour les programmes utilisateur).

```
Programmes C ──CompCert──┐
Micronoyau ──bedrock2────┴─► binaire RV32 ──(riscv-coq : spec ISA)──◄── processeur Kami (preuve de raffinement)
                                                                          │ extraction
                                                                          ▼
                                                           Bluespec → Verilog (RTL) ──Yosys──► netlist de portes ──nextpnr──► FPGA ECP5 (ASIC en étendu)
```

Chaque flèche est soit un théorème Rocq, soit un écart explicitement listé dans [docs/tcb.md](docs/tcb.md). Ce document est la mesure de l'honnêteté du projet : **tant qu'un écart n'est pas fermé, il y figure**. On n'écrit jamais « vérifié de bout en bout » sans citer la liste d'axiomes de `docs/tcb.md`.

> **En deux mots (pour qui ne connaît pas la technique).** On construit un petit ordinateur dont le processeur n'est pas seulement *testé* : on a *démontré par ordinateur* qu'il fait exactement ce que sa description officielle dit. Le travail consiste à lui ajouter, une par une, les capacités qu'il faut pour faire tourner un vrai système (multiplication, gestion des accidents, interruptions, horloge, puis protection de la mémoire), en refaisant la démonstration à chaque ajout.

## État au 2026-10-17

| Jalon | Sujet | État |
|---|---|---|
| J0 | Environnement (WSL2, opam, bedrock2 qui compile) | **fait** (2026-10-10) |
| J1b | Fermer les écarts de preuve du socle (preuves désactivées, lemmes admis) | **fait** (2026-10-10) : plus aucun axiome non standard |
| J1 | Reproduction de la démo ampoule + audit d'écarts | **fait** (2026-10-12) ; reste la confirmation du go/no-go (résolu en pratique par J3) |
| J2 | RTL → portes, équivalence, FPGA | **en grande partie** : synthèse, placement-routage, simulation aux portes, tests d'architecture ; restent l'équivalence non bornée, RVFI/riscv-formal, un essai sur carte |
| J3 | Extensions du CPU | **presque fait** : M, Zicsr, traps précis, interruptions (logicielles et timer) ; **reste la PMP (A4)** : A4.0 (registres PMP lisibles et écrivables, sans vérification d'accès) fait le 2026-10-18 ; A4.1 (spécification de la vérification, hors théorèmes) fait le même jour ; A4.2 et A4.3 restent |
| J4 | Modèle d'exécution du noyau | à faire |
| J5 | Micronoyau prouvé | à faire |
| J6 | Programmes utilisateur CompCert | à faire |
| J7 | Pont CompCert ↔ riscv-coq (étendu) | à faire |
| J8 | Théorème de bout en bout | à faire |
| J9 | ASIC (étendu) | à faire |

Détail, dates et critères de sortie : [PLAN.md](PLAN.md). Journal technique du palier J3 : [docs/j3b-zicsr-traps.md](docs/j3b-zicsr-traps.md).

### Ce qui est fait (résumé)

- **Socle réellement vérifié.** Le théorème de la démo bedrock2 (`end2end_lightbulb`) publié par l'amont dépendait d'un axiome « tricheur » et de 4 lemmes admis. On a réactivé 19 preuves désactivées, réparé 2 fichiers, démontré les 4 lemmes. Résultat : **3 axiomes standard de logique classique** (extensionnalité propositionnelle, extensionnalité fonctionnelle, `eq_rect_eq`), rien d'autre.
- **Chaîne matérielle.** Kami → Bluespec → Verilog régénérés (identiques en simulation au Verilog livré de 2020), synthèse Yosys, placement-routage nextpnr (ECP5-85k), simulation aux portes, équivalence RTL↔netlist bornée à 12 cycles.
- **Extension M** (multiplication, division) : le processeur raffine `run1 RV32IM`.
- **Zicsr, traps précis, interruptions, timer** (paliers A0 à A3.2) : registres de contrôle (`mscratch`, `mtvec`, `mepc`, `mcause`, `mtval`, `mstatus`, `mie`, `mip`), instructions `csr*`, `ecall`, `ebreak`, `mret`, instruction illégale, saut désaligné, mode U atteignable, interruption logicielle (`MSIP`) et interruption de timer (`MTIP`, cause 7) avec un petit circuit d'horloge (CLINT). Deux théorèmes coexistent :
  - **T-user** : le théorème de la démo (`end2end_lightbulb`) est conservé tel quel ;
  - **T-priv** : un pas du processeur correspond à un pas de la spécification *privilégiée* (celle dont le futur noyau aura besoin), sans axiome en plus (`functional_extensionality_dep`, `eq_rect_eq`).
- **Tests différentiels.** Des programmes aléatoires sont exécutés sur le Verilog et sur un interpréteur écrit indépendamment, puis comparés : base 40/40, CSR 60/60, traps 300/300 (800/800 au palier A3.1), interruptions 200/200, **timer 300/300** (les interruptions de timer prises par le matériel sont rejouées et vérifiées légales par la référence). riscv-arch-test 3.9.1 : 38 tests identiques à QEMU, 0 échec, 9 ignorés.
- **Matériel mesuré** (Verilog avec timer) : 50 096 LUT4 (≈ 60 % d'un ECP5-85k), 5,83 MHz maximum.

### Ce qui reste

1. **A4 — protection mémoire (PMP)**, dernier palier de J3 : [cadrage écrit](docs/j3b-zicsr-traps.md) (§9) ; **A4.0 fait le 2026-10-18** (§9.6 : `pmpcfg0`, `pmpaddr0..3` dans riscv-coq patché, le matériel et les preuves ; aucun accès encore refusé) et **A4.1 fait** (§9.7 : `proofs/priv/PmpSpec.v`, fonction `pmp_ok`, `translate` vérifiant, lemmes « mode M non contraint » et « isolation en mode U » ; pas encore branché sur les théorèmes). Reste A4.2 (matériel + preuve, le palier risqué) et A4.3 (tests). C'est le palier le plus risqué (second point d'accroche dans les accès mémoire du pipeline) ; un critère de repli est fixé.
2. **J2 restant** : équivalence RTL↔netlist non bornée (`eqy` à installer), port RVFI + riscv-formal, UART « hello » (simulation ou carte).
3. **J4 à J8** : modèle d'exécution du noyau, micronoyau prouvé (isolation), programmes CompCert, pont CompCert↔riscv-coq, théorème de bout en bout.
4. **J9** (étendu) : ASIC.
5. **Fusion** de la branche `a3.2-wip` dans `main` (la reproduction intégrale depuis un clone neuf est faite : 52 min, 3 axiomes standard).

## Choix structurants (et pourquoi)

- **Socle** : [mit-plv/bedrock2](https://github.com/mit-plv/bedrock2) (CPU Kami à 4 étages prouvé équivalent à riscv-coq, compilateur bedrock2 → RISC-V prouvé, théorème de bout en bout de la démo « ampoule »). On le reproduit puis on l'étend, plutôt que de repartir de zéro. → [ADR-0001](docs/decisions/ADR-0001-socle-bedrock2.md)
- **Silicium** : FPGA ECP5 d'abord (Yosys + nextpnr, chaîne libre), ASIC ensuite. → [ADR-0002](docs/decisions/ADR-0002-cible-fpga-ecp5.md)
- **Compilateurs** : bedrock2 pour le noyau, CompCert pour le reste. → [ADR-0003](docs/decisions/ADR-0003-compilateurs.md)
- **Environnement** : WSL2 + Ubuntu 24.04, versions épinglées (Rocq 9.2.0, OCaml 4.14.2, bedrock2 `f3d6551`, CompCert 3.18). → [ADR-0004](docs/decisions/ADR-0004-environnement-wsl2.md)
- **Isolation par traps matériels** (option A de l'[ADR-0005](docs/decisions/ADR-0005-isolation-apres-j3a.md)) plutôt qu'un noyau coopératif : plus ambitieux, repli B/C prévu si les critères de coût sont dépassés.
- **Division combinatoire à un cycle** pour l'extension M : le changement le plus simple à prouver ; le prix est la fréquence (≈ 6 MHz).
- **Deux théorèmes plutôt qu'un** : on garde le théorème de la démo intact (T-user) et on bâtit à côté la spécification privilégiée (T-priv), pour ne jamais casser ce qui est déjà prouvé.
- **Spécification permissive des interruptions** : le matériel *a le droit* de retarder une interruption (jusqu'à la prochaine instruction qui n'est ni un chargement ni un rangement) ; la spécification ne promet donc aucune latence. Cela évite un second point d'accroche dans les accès mémoire.
- **Le fil d'interruption de timer est un oracle** : les théorèmes valent *quoi que fasse le timer*. Le timer lui-même (compteur et comparateur) est un circuit écrit à la main, hors des preuves.
- **Mode `mtvec` direct seulement** (pas de table de vecteurs) ; **une seule source d'interruption de timer** ; pas de mode S.
- **Un écart n'est jamais caché** : tout ce qui est supposé sans preuve est dans `docs/tcb.md`, et un commit qui ouvre ou ferme un écart modifie ce fichier.

## Limites connues (ce que la preuve ne couvre pas)

Liste détaillée et à jour : [docs/tcb.md](docs/tcb.md). Les principales :

- **Outils non prouvés** : le noyau de Rocq, l'extraction Kami → Bluespec, `bsc`, Yosys, nextpnr, le FPGA (T1, T3, T4, T5). Contrôles : test différentiel, simulation aux portes, équivalence bornée.
- **La spécification de référence est écrite à la main** (riscv-coq) ; pour les interruptions et les traps privilégiés elle n'existait pas et a été écrite ici (T2). Contrôle : tests contre une référence indépendante et contre QEMU.
- **Le timer et ses fils** : le CLINT (`hw/rtl/clint.v`) est du Verilog écrit à la main ; aucun théorème ne relie `mtime`, `mtimecmp` et le fil `mtip` (T6) ; le fil est la seule entrée du cœur hors mémoire (T3).
- **Écarts à la spécification officielle RISC-V** (volontaires, listés) : `mip.MTIP` se lit toujours 0 ; `MSIP` s'écrit par `csrw mip` ; `MPRV` et `TW` figés à 0 ; `wfi` et `sfence.vma` sans effet ; `mtvec` en mode vectoriel = échec de plateforme ; encodages réservés d'opcode LOAD/STORE/BRANCH exclus.
- **Aucune garantie de latence ni de vivacité** pour les interruptions.
- **Programmes de mode U** : ils ne peuvent pas activer d'interruption (leurs accès aux CSR échouent sur la plateforme de base).
- **Pas de PMP encore** : un programme en mode U peut aujourd'hui lire et écrire toute la mémoire.
- **Fréquence faible** (≈ 6 MHz) et **60 % de la puce** utilisés ; aucun essai sur une vraie carte (pas de matériel disponible).
- **CompCert** : sa sémantique n'est pas reliée à riscv-coq (T8), il suppose une ABI avec flottants que ce CPU n'a pas (T9, programmes entiers uniquement), et sa licence libre exclut l'usage commercial.
- **Reproductibilité** : un build complet dure environ 90 minutes ; `scripts/j0-build.sh` n'est pas idempotent sur un arbre déjà patché (il faut repartir d'un clone neuf).

## Pistes d'amélioration

- **Fréquence** : remplacer la division combinatoire par un diviseur multi-cycle (demande de caler l'étage d'exécution, donc de reprendre des preuves du pipeline), ou découper le chemin critique.
- **Surface** : réduire le nombre de LUT (division, tampons, registres privilégiés) avant d'ajouter la PMP, la puce étant déjà à ≈ 60 %.
- **Interruptions** : `mip.MTIP` lisible (registre au lieu de l'oracle seul), `mtvec` vectoriel (A3.3), interruption avant un chargement/rangement (exige le second point d'accroche de la PMP), sources externes (`MEIP`).
- **Preuves** : remplacer les sélections par numéro d'hypothèse (fragiles à chaque ajout d'un registre) par des sélections par structure ; accélérer les builds (le fichier `KamiRiscvStep.v` seul prend ≈ 15 à 35 minutes).
- **Vérification** : équivalence non bornée RTL↔netlist (`eqy`), RVFI + riscv-formal, comparaison avec un modèle Sail, essai sur carte ULX3S.
- **Outillage** : rendre `j0-build.sh` idempotent, générer les patchs depuis un seul script reproductible, intégration continue qui rejoue le build propre.
- **Isolation** : vérifier aussi l'accès aux instructions (la PMP proposée ne protège que les chargements et rangements), et prévoir plus de quatre régions si le noyau l'exige.

## Organisation du dossier

```
PLAN.md        feuille de route (jalons J0–J9), écarts au plan, bilan
docs/          architecture, base de confiance (tcb.md), audit d'écarts, journaux de palier, ADR
env/           installation reproductible (setup-ubuntu.sh, versions épinglées, .wslconfig)
deps/          dépendances en sous-modules git (bedrock2, CompCert ; récupérées sous WSL)
patches/       modifications versionnées de Kami (patches/kami/) et de bedrock2 (patches/bedrock2/)
proofs/priv/   plateforme privilégiée et théorèmes T-priv / invariant de T-user (insérés par scripts/mk-priv-bridge.sh)
hw/rtl/        sources Verilog écrites à la main (clint.v) ; le Verilog généré n'est pas versionné
verif/         tests : générateur de programmes aléatoires (rv32i-random), tests d'architecture
scripts/       build (j0-build.sh), régénération du Verilog, synthèse, placement-routage, tests
sw/            kernel/ (bedrock2 + stubs asm), user/ (C pour CompCert), boot/  (à venir)
```

## Démarrer

1. Installer WSL2 et Ubuntu 24.04 : [docs/setup-wsl.md](docs/setup-wsl.md) (droits administrateur + redémarrage).
2. Dans WSL : `bash env/setup-ubuntu.sh` (versions dans `env/versions.env`).
3. Cloner le dépôt **sous l'ext4 de WSL** (pas sous `/mnt/c`, trop lent), puis `bash scripts/j0-build.sh` (≈ 90 minutes, 6 cœurs) : applique les patchs, compile tout, affiche la liste des axiomes de `end2end_lightbulb`.
4. `bash scripts/regen-verilog.sh` pour régénérer le Verilog, puis `bash scripts/rv32i-random.sh 40` (et les variantes `GEN_CSR=1`, `GEN_TRAP=1`, `GEN_IRQ=1`, `GEN_TIMER=1`) pour les tests différentiels.
