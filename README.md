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

## État au 2026-10-24

| Jalon | Sujet | État |
|---|---|---|
| J0 | Environnement (WSL2, opam, bedrock2 qui compile) | **fait** (2026-10-10) |
| J1b | Fermer les écarts de preuve du socle (preuves désactivées, lemmes admis) | **fait** (2026-10-10) : plus aucun axiome non standard |
| J1 | Reproduction de la démo ampoule + audit d'écarts | **fait** (2026-10-12) |
| J2 | RTL → portes, équivalence, FPGA | **en grande partie** : synthèse, placement-routage, simulation aux portes, tests d'architecture ; l'équivalence non bornée RTL↔netlist n'a pas abouti (C3 : eqy, ABC, rIC3 sans verdict ; contrôle borné à 140 cycles depuis le reset avec M) ; restent RVFI/riscv-formal et un essai sur carte |
| J3 | Extensions du CPU | **fait** : M, Zicsr, traps précis, interruptions (logicielles et timer), protection mémoire PMP sur les données et sur le fetch (C4b), reconfigurée par processus (C4a) ; T-priv démontré |
| J4 | Modèle d'exécution du noyau | **fait** : `trap_entry`, `trap_exit`, tremplin prouvés au niveau ISA |
| J5 | Micronoyau prouvé | **fait** : noyau bedrock2 prouvé contre une spécification abstraite, compilé, théorème d'isolation |
| J6 | Programmes utilisateur CompCert | **fait** : deux processus qui échangent un message à travers le noyau, démo sur le RTL (Verilator), validateur de traduction, `boot.s` prouvé, confinement du mode U |
| J7 | Pont CompCert ↔ riscv-coq | **fait pour le périmètre « binaire des deux programmes »** : `UT` prouvé sur le code machine, relié au bouclage des phases ; sûreté du noyau `KSafe imgP` démontrée (J8 B3) |
| J8 | Théorème de bout en bout | **assemblé pour l'image réelle, depuis le reset** : `KFinalC.system_from_reset_C` (2026-10-24) : depuis tout état de reset (pc 0, mode M, CSR valides, registres définis) dont la RAM est égale aux octets de `program0..3.hex` transcrits en Coq, toute exécution traverse `boot.s`, atteint un bon état, et toute exécution depuis cet état enchaîne autant de phases complètes qu'on veut (`LiveC` : les phases sont celles de l'exécution ; l'ancien `system_from_reset`/`Live` ne reliait que la première, constat et correction du 2026-10-24 dans `docs/tcb.md`) ; l'état initial du processeur Kami est relié à cette machine de reset (`KamiPrivEnd.prelated_init`, `p4mm_priv_sound` : T-priv sur toute exécution depuis la mise sous tension) ; la composition des deux n'est pas faite |
| J9 | ASIC (étendu) | à faire |

Détail, dates et critères de sortie : [PLAN.md](PLAN.md). Journaux techniques : [docs/j3b-zicsr-traps.md](docs/j3b-zicsr-traps.md), [docs/j4-modele-noyau.md](docs/j4-modele-noyau.md), [docs/j5-micronoyau.md](docs/j5-micronoyau.md), [docs/j6-programmes-utilisateur.md](docs/j6-programmes-utilisateur.md), [docs/j8-theoreme-final.md](docs/j8-theoreme-final.md) (le théorème final : chaîne, invariants, hypothèses, reproduction).

### Ce qui est fait (résumé)

- **Socle réellement vérifié.** Le théorème de la démo bedrock2 (`end2end_lightbulb`) publié par l'amont dépendait d'un axiome « tricheur » et de 4 lemmes admis. On a réactivé 19 preuves désactivées, réparé 2 fichiers, démontré les 4 lemmes. Résultat : **3 axiomes standard de logique classique**, rien d'autre.
- **Chaîne matérielle.** Kami → Bluespec → Verilog (identique en simulation au Verilog livré de 2020), synthèse Yosys, placement-routage nextpnr (ECP5-85k), simulation aux portes, équivalence RTL↔netlist bornée à 12 cycles. Environ 50 000 LUT4, 5,8 MHz.
- **Processeur privilégié.** Extension M, Zicsr, traps précis, interruptions logicielles et de timer, PMP à quatre entrées. Deux théorèmes coexistent : **T-user** (la démo, inchangée) et **T-priv** (un pas du matériel correspond à un pas de la spécification privilégiée). Tests différentiels aléatoires contre une référence indépendante, riscv-arch-test 38/38.
- **Noyau.** Un micronoyau (processus, files de messages, ordonnanceur en tourniquet) écrit en bedrock2, prouvé contre une spécification abstraite, compilé par `compiler_correct`, avec les stubs d'entrée/sortie de trap et `boot.s` prouvés au niveau ISA. La conformité du code compilé, du cycle d'une trap (`trap_cycle`) et du confinement du mode utilisateur par la PMP (`user_phase_cycle`) est démontrée, avec 2 axiomes standard.
- **Programmes utilisateur.** Un producteur et un consommateur écrits en C, compilés par CompCert, tournent en mode U sous PMP et échangent « Hello from CompCert » caractère par caractère ; la démo s'exécute sur le RTL. Un **validateur de traduction** (décodeur de riscv-coq) vérifie que les binaires contiennent exactement les instructions des `.s`.
- **Sûreté des programmes (J7).** Pour ces deux binaires, toute exécution en mode U se termine par un trap pris à l'un des quatre `ecall`, avec les registres et la mémoire attendus (`user_UT`). Cette preuve est branchée sur le bouclage : à partir de `boot.s`, toute exécution enchaîne autant de phases complètes (programme utilisateur, cycle du noyau) qu'on veut, et ce sont les phases de l'exécution (`KChain9.liveC_all`, `KFinalC.system_from_reset_C` ; l'ancien `boot_live2`/`Live` ne reliait que la première, voir `docs/tcb.md`).

### Ce qui reste

1. ~~`KSafe`~~ **fait (2026-10-22, `KSafeImg.ksafe_img`)** ; ~~lien aux octets du `.hex`~~ **fait (2026-10-24, `KImageHex2.dynboot_hex` sur les octets transcrits ; `scripts/check-image.py` reste un contrôle indépendant)**.
2. **J8** : `KFinalC.system_from_reset_C` (phases reliées à l'exécution) part de l'état de reset avec la mémoire réelle (`KImageHex.img_mem`, octets de l'image transcrits par `scripts/hex-to-coq.py`) et traverse `boot.s` (`KernelBootRT.boot_RT`) ; `Hled` est démontrée. `hw_ok h` et des registres définis sont démontrés de l'état initial de Kami (`KamiPrivEnd.s_reset_facts`), mais `p4mm_priv_sound` n'est pas encore composé avec `system_from_reset` (invariant de pas, interruptions, mémoire, adresses exécutables : `docs/j8-theoreme-final.md` § 6) ; reste aussi la transcription `.hex` → Coq, contrôlée par `hex-to-coq.py --check`.
3. **J2 restant** : équivalence non bornée, RVFI + riscv-formal, UART, essai sur carte.
4. **J9** (étendu) : ASIC.

## Choix structurants (et pourquoi)

- **Socle** : [mit-plv/bedrock2](https://github.com/mit-plv/bedrock2) (CPU Kami à 4 étages prouvé équivalent à riscv-coq, compilateur bedrock2 → RISC-V prouvé, théorème de la démo « ampoule »). On le reproduit puis on l'étend. → [ADR-0001](docs/decisions/ADR-0001-socle-bedrock2.md)
- **Silicium** : FPGA ECP5 d'abord (chaîne libre), ASIC ensuite. → [ADR-0002](docs/decisions/ADR-0002-cible-fpga-ecp5.md)
- **Compilateurs** : bedrock2 pour le noyau, CompCert pour les programmes utilisateur. → [ADR-0003](docs/decisions/ADR-0003-compilateurs.md)
- **Environnement** : WSL2 + Ubuntu 24.04, versions épinglées (Rocq 9.2.0, OCaml 4.14.2, bedrock2 `f3d6551`, CompCert 3.18). → [ADR-0004](docs/decisions/ADR-0004-environnement-wsl2.md)
- **Isolation par traps matériels** (option A de l'[ADR-0005](docs/decisions/ADR-0005-isolation-apres-j3a.md)) plutôt qu'un noyau coopératif.
- **Deux théorèmes plutôt qu'un** : T-user garde le théorème de la démo intact, T-priv porte la spécification privilégiée ; on ne casse jamais ce qui est déjà prouvé.
- **Division combinatoire à un cycle** pour l'extension M : le plus simple à prouver ; prix : fréquence ≈ 6 MHz.
- **Spécification permissive des interruptions** : le matériel *peut* retarder une interruption ; aucune garantie de latence. Le fil de timer est un **oracle** : les théorèmes valent quoi que fasse le timer.
- **PMP à code non inscriptible (2026-10-21).** Le noyau compilé ne garde exécutables que les adresses de son `Rexec` ; pour que le code utilisateur le reste d'un cycle à l'autre, il y entre, donc dans l'empreinte du noyau, donc il doit être hors de portée des écritures du mode U. `boot.s` configure `[0x2000, 0x4000)` en lecture-exécution (code et rodata des deux programmes), `[0x4000, 0x10012000)` en lecture-écriture (RAM utilisateur : piles à 0x6000 et 0x8000), et le port de sortie en lecture-écriture. Prix : avec quatre entrées TOR, toute la plage `[0x4000, 0x10012000)` est inscriptible, y compris des adresses hors RAM.
- **Périmètre de J7 : le binaire des deux programmes.** On prouve `UT` directement sur les instructions décodées du code machine (vérifié contre le binaire par `scripts/check-progs.sh` et le validateur), sans sémantique CompCert : le lien « CompCert Asm ↔ binaire » reste celui du validateur. Choisi plutôt qu'un théorème de simulation général, beaucoup plus coûteux, dont ces deux programmes n'ont pas besoin.
- **Le noyau avance le `pc` sauvé de 4** (`ctxs_trap`) et `syscall` ne modifie que `a1` : c'est ce qui permet de connaître le point de reprise de chaque processus.
- **Un écart n'est jamais caché** : tout ce qui est supposé sans preuve est dans `docs/tcb.md`, et un commit qui ouvre ou ferme un écart modifie ce fichier. On n'écrit jamais « vérifié de bout en bout » sans citer la liste d'axiomes.

## Limites connues (ce que la preuve ne couvre pas)

Liste détaillée et à jour : [docs/tcb.md](docs/tcb.md). Les principales :

- **Outils non prouvés** : le noyau de Rocq, l'extraction Kami → Bluespec, `bsc`, Yosys, nextpnr, le FPGA, l'assembleur GNU (mots de `boot.s`), CompCert (sa sémantique n'est pas reliée à riscv-coq ; ABI avec flottants que ce CPU n'a pas, programmes entiers uniquement ; licence non commerciale).
- **Spécification écrite à la main** pour les traps privilégiés, les interruptions et la PMP (riscv-coq n'en a pas) : contrôlée par tests différentiels et QEMU, pas par une preuve de fidélité. riscv-coq est patché pour les CSR PMP.
- Sûreté du noyau `KSafe imgP` démontrée (J8 B3) ; disposition de l'image et état d'amorçage démontrés sur les octets réels de l'image (`KImageHex2.dynboot_hex`, 2026-10-24). `hw_ok` à la mise sous tension et registres définis : vrais de l'état initial de Kami (`KamiPrivEnd.prelated_init`), composition avec `KFinalC.system_from_reset_C` non faite ; la transcription `.hex` → Coq est contrôlée par `scripts/hex-to-coq.py --check`, pas prouvée.
- **Isolation entre les deux processus** (C4a, C4b) : la PMP est reconfigurée à chaque changement de processus et vérifie données et fetch, donc un processus n'écrit que sa pile (ou le port, pour le consommateur) ; mais, avec quatre entrées TOR, le code et les données en lecture seule de l'autre processus restent lisibles et exécutables, et le consommateur peut écrire toute la plage `[0x6000, 0x10013000)`.
- **Interruptions asynchrones non modélisées** dans la sûreté du mode U (masquées en pratique) ; aucune garantie de latence ni de vivacité.
- **Écarts à l'ISA** (volontaires, listés) : `mip.MTIP` lu à 0, `MPRV`/`TW` figés, `wfi`/`sfence.vma` sans effet, `mtvec` direct seulement, pas de mode S.
- **Fréquence faible** (≈ 6 MHz), ≈ 60 % de la puce, aucun essai sur une vraie carte.
- **Reproductibilité** : build complet ≈ 90 minutes ; `scripts/j0-build.sh` non idempotent sur un arbre déjà patché ; vérifié depuis un clone neuf à chaque étape (voir `docs/tcb.md`).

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
