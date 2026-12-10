# Documentation d'Aizelin

**Français** · [English](README.en.md)

Chaque document existe en français, qui fait référence, et en anglais. Retour au [README du projet](../README.md).

## Commencer ici

| Document | Contenu |
|---|---|
| [rapport-aizelin.md](rapport-aizelin.md) | rapport technique pour un lecteur extérieur : problème, architecture, ce qui est prouvé, ce qui ne l'est pas |
| [tcb.md](tcb.md) | la base de confiance : chaque écart non prouvé de la chaîne et son état, en une page ; détail daté dans [tcb-journal.md](tcb-journal.md) |
| [chaine-de-confiance.md](chaine-de-confiance.md) | la chaîne du programme au silicium, maillon par maillon : prouvé, testé, admis |
| [j8-theoreme-final.md](j8-theoreme-final.md) | le théorème final : chaîne, invariants, hypothèses, reproduction |
| [silicium-logiciel.md](silicium-logiciel.md) | ce qui manque pour une chaîne vérifiée du silicium au logiciel, couche par couche |
| [architecture.md](architecture.md) | les couches de la pile et leurs interfaces |
| [etat-de-l-art.md](etat-de-l-art.md) | où se situe Aizelin par rapport aux travaux existants |

## Journaux des jalons

| Jalon | Document |
|---|---|
| J1 | [j1-demo-ampoule.md](j1-demo-ampoule.md) — reproduction de la démo de bedrock2 et du Verilog livré |
| J1 | [gap-analysis.md](gap-analysis.md) — audit d'écarts par lecture du code |
| J2 | [j2-synthese-ecp5.md](j2-synthese-ecp5.md) — du RTL aux portes sur ECP5 |
| J2 bis | [fpga-postpnr-sim.md](fpga-postpnr-sim.md) — simulation de la netlist placée-routée du sommet de carte |
| J3 | [j3a-extension-m.md](j3a-extension-m.md) — extension M · [j3b-zicsr-traps.md](j3b-zicsr-traps.md) — Zicsr, traps, timer, mode U, PMP |
| J4 | [j4-modele-noyau.md](j4-modele-noyau.md) — modèle d'exécution du noyau |
| J5 | [j5-micronoyau.md](j5-micronoyau.md) — micronoyau bedrock2 |
| J6 | [j6-programmes-utilisateur.md](j6-programmes-utilisateur.md) — programmes CompCert · [t9-abi.md](t9-abi.md) — convention d'appel entre CompCert et le noyau (T9) |
| J8 | [j8-theoreme-final.md](j8-theoreme-final.md) — théorème de bout en bout |
| J9 | [j9-asic.md](j9-asic.md) — étude ASIC sky130 |

## Chantiers de vérification

| Thème | Documents |
|---|---|
| Isolation et sortie | [c4-isolation-memoire.md](c4-isolation-memoire.md) · [c6-sortie.md](c6-sortie.md) · [c7-vivacite.md](c7-vivacite.md) |
| Progression du pipeline | [t14-progres-pipeline.md](t14-progres-pipeline.md) |
| Borne en cycles sur la sortie (T14) | [t14-borne-cycles.md](t14-borne-cycles.md) |
| Verilog engendré (T3) | [t3-m-formel.md](t3-m-formel.md) — étages contre l'ISA · [t3-ordonnanceur.md](t3-ordonnanceur.md) — ordonnanceur de `bsc` · [t3-fidelite-cadrage.md](t3-fidelite-cadrage.md) — fidélité des 24 règles, preuve Rocq |
| Périphériques (T6) | [t6-system-formel.md](t6-system-formel.md) · [t6-lien-systemv.md](t6-lien-systemv.md) — lien avec le modèle Kami |
| Spécification | [spec-executable.md](spec-executable.md) — spécification extraite et rejouée · [spec-sail.md](spec-sail.md) — confrontation à Sail · [misa-fence-cadrage.md](misa-fence-cadrage.md) · [isa-conf2-cadrage.md](isa-conf2-cadrage.md) |
| Équivalence RTL ↔ netlist (T4) | [c3-eqy/references.md](c3-eqy/references.md) · [c3-eqy/rvfi-evaluation.md](c3-eqy/rvfi-evaluation.md) |
| Couverture des simulations RTL | [couverture.md](couverture.md) — couverture Verilator (lignes, bascules) des programmes aléatoires |
| Réduire ce qui est admis | [reduire-la-confiance.md](reduire-la-confiance.md) — verdict par outil · [second-noyau.md](second-noyau.md) — second noyau de preuve (T1) · [pdk-temps.md](pdk-temps.md) — temps des cellules sky130 contre SPICE |

## Décisions

[ADR-0001](decisions/ADR-0001-socle-bedrock2.md) socle bedrock2 · [ADR-0002](decisions/ADR-0002-cible-fpga-ecp5.md) FPGA ECP5 puis ASIC · [ADR-0003](decisions/ADR-0003-compilateurs.md) bedrock2 et CompCert · [ADR-0004](decisions/ADR-0004-environnement-wsl2.md) WSL2 et Ubuntu 24.04 · [ADR-0005](decisions/ADR-0005-isolation-apres-j3a.md) isolation par traps matériels

## Environnement et références

[setup-wsl.md](setup-wsl.md) — installation · [migration-nouveau-pc.md](migration-nouveau-pc.md) — changer de machine · [references.md](references.md) — références · [axioms/](axioms/) — listes d'axiomes relevées
