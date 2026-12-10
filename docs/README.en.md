# Aizelin documentation

[Français](README.md) · **English**

Every document exists in French, which is the reference, and in English. Back to the [project README](../README.en.md).

## Start here

| Document | Contents |
|---|---|
| [rapport-aizelin.en.md](rapport-aizelin.en.md) | technical report for an outside reader: problem, architecture, what is proven, what is not |
| [tcb.en.md](tcb.en.md) | the trusted base: every unproven gap in the chain and its status, on one page; dated detail in [tcb-journal.en.md](tcb-journal.en.md) |
| [chaine-de-confiance.en.md](chaine-de-confiance.en.md) | the chain from program to silicon, link by link: proved, tested, assumed |
| [j8-theoreme-final.en.md](j8-theoreme-final.en.md) | the final theorem: chain, invariants, assumptions, reproduction |
| [silicium-logiciel.en.md](silicium-logiciel.en.md) | what is missing for a chain verified from silicon to software, layer by layer |
| [architecture.en.md](architecture.en.md) | the layers of the stack and their interfaces |
| [etat-de-l-art.en.md](etat-de-l-art.en.md) | where Aizelin stands relative to existing work |

## Milestone logs

| Milestone | Document |
|---|---|
| J1 | [j1-demo-ampoule.en.md](j1-demo-ampoule.en.md) — reproducing the bedrock2 demo and the shipped Verilog |
| J1 | [gap-analysis.en.md](gap-analysis.en.md) — gap audit by reading the code |
| J2 | [j2-synthese-ecp5.en.md](j2-synthese-ecp5.en.md) — from RTL to gates on ECP5 |
| J2 bis | [fpga-postpnr-sim.en.md](fpga-postpnr-sim.en.md) — simulation of the placed-and-routed board netlist |
| J3 | [j3a-extension-m.en.md](j3a-extension-m.en.md) — M extension · [j3b-zicsr-traps.en.md](j3b-zicsr-traps.en.md) — Zicsr, traps, timer, U mode, PMP |
| J4 | [j4-modele-noyau.en.md](j4-modele-noyau.en.md) — kernel execution model |
| J5 | [j5-micronoyau.en.md](j5-micronoyau.en.md) — bedrock2 microkernel |
| J6 | [j6-programmes-utilisateur.en.md](j6-programmes-utilisateur.en.md) — CompCert programs · [t9-abi.en.md](t9-abi.en.md) — calling convention between CompCert and the kernel (T9) |
| J8 | [j8-theoreme-final.en.md](j8-theoreme-final.en.md) — end-to-end theorem |
| J9 | [j9-asic.en.md](j9-asic.en.md) — sky130 ASIC study |

## Verification work

| Topic | Documents |
|---|---|
| Isolation and output | [c4-isolation-memoire.en.md](c4-isolation-memoire.en.md) · [c6-sortie.en.md](c6-sortie.en.md) · [c7-vivacite.en.md](c7-vivacite.en.md) |
| Pipeline progress | [t14-progres-pipeline.en.md](t14-progres-pipeline.en.md) |
| Cycle bound on the output (T14) | [t14-borne-cycles.en.md](t14-borne-cycles.en.md) |
| Generated Verilog (T3) | [t3-m-formel.en.md](t3-m-formel.en.md) — stages against the ISA · [t3-ordonnanceur.en.md](t3-ordonnanceur.en.md) — `bsc`'s scheduler · [t3-fidelite-cadrage.en.md](t3-fidelite-cadrage.en.md) — fidelity of the 24 rules, Rocq proof |
| Peripherals (T6) | [t6-system-formel.en.md](t6-system-formel.en.md) · [t6-lien-systemv.en.md](t6-lien-systemv.en.md) — link to the Kami model |
| Specification | [spec-executable.en.md](spec-executable.en.md) — extracted specification, replayed · [spec-sail.en.md](spec-sail.en.md) — comparison with Sail · [misa-fence-cadrage.en.md](misa-fence-cadrage.en.md) · [isa-conf2-cadrage.en.md](isa-conf2-cadrage.en.md) |
| RTL ↔ netlist equivalence (T4) | [c3-eqy/references.en.md](c3-eqy/references.en.md) · [c3-eqy/rvfi-evaluation.en.md](c3-eqy/rvfi-evaluation.en.md) |
| RTL simulation coverage | [couverture.en.md](couverture.en.md) — Verilator coverage (lines, toggles) of the random programs |
| Reducing what is assumed | [reduire-la-confiance.en.md](reduire-la-confiance.en.md) — verdict per tool · [second-noyau.en.md](second-noyau.en.md) — second proof kernel (T1) · [pdk-temps.en.md](pdk-temps.en.md) — sky130 cell timing against SPICE |

## Decisions

[ADR-0001](decisions/ADR-0001-socle-bedrock2.en.md) bedrock2 foundation · [ADR-0002](decisions/ADR-0002-cible-fpga-ecp5.en.md) ECP5 FPGA then ASIC · [ADR-0003](decisions/ADR-0003-compilateurs.en.md) bedrock2 and CompCert · [ADR-0004](decisions/ADR-0004-environnement-wsl2.en.md) WSL2 and Ubuntu 24.04 · [ADR-0005](decisions/ADR-0005-isolation-apres-j3a.en.md) isolation through hardware traps

## Environment and references

[setup-wsl.en.md](setup-wsl.en.md) — installation · [migration-nouveau-pc.en.md](migration-nouveau-pc.en.md) — moving to a new machine · [references.en.md](references.en.md) — references · [axioms/](axioms/) — recorded axiom lists
