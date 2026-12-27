# Architecture de la pile

**Français** · [English](architecture.en.md)

Les couches, où elles sont dans le dépôt, et ce qui les relie. Les écarts non prouvés (T1 à T16) sont dans [tcb.md](tcb.md) ; le détail maillon par maillon dans [chaine-de-confiance.md](chaine-de-confiance.md).

## Couches

```
Programmes utilisateur : producteur et consommateur (C), relais (assembleur)
    │  CompCert : relié en partie (T8) ; as, ld : non reliés ; la preuve porte sur le code machine
Micronoyau bedrock2, stubs de trap en assembleur, boot.s
    │  compilateur bedrock2 prouvé ; stubs et boot.s prouvés sur l'ISA
Image RV32IM (program0..3.hex)
    │  transcrite en Rocq, prouvée depuis le reset
Spécification : riscv-coq + spécification privilégiée
    │  raffinement prouvé (p4mm_step_rel, kamiStep_priv_sound)
Processeur Kami p4mm
    │  imprimeur Bluespec, bsc : vérifié règle par règle, pas prouvé de bout en bout
Verilog : mkTop.v (processeur), system.v (RAM, CLINT, UART)
    │  Yosys : synthèse démontrée étape par étape
Netlist ECP5
    │  nextpnr : simulation
FPGA ECP5 (jamais essayé sur carte)          ASIC sky130 : étude avec LibreLane
```

Les théorèmes finaux, `KStepIG.hw_system_Q_iso` et `KOutQD12.hw_system_Q_out_D`, portent sur toute trace de `p4mm` depuis le reset, avec l'image en mémoire. Ils ne relient le processeur à la machine de spécification que par le journal de sortie : sur le processeur, la sortie est un préfixe du message ; l'isolation mémoire est démontrée sur la machine de spécification (`KStepIG.sysinvQI_reset`, `sysinvQI_step`), pas sur le processeur. Partie logicielle : `KFinalC.system_from_reset_C`. La famille sans interruptions `KHw*` (tag `v0.5-t9-abi`) n'est pas reconstruite par défaut. Trois axiomes standard, aucun lemme admis. Énoncé : [j8-theoreme-final.md](j8-theoreme-final.md).

| Couche | Où dans le dépôt | Garantie |
|---|---|---|
| Programmes utilisateur | `sw/user/` (`producer.c`, `consumer-relais.c` (image), `relay.s`, `sys.s`, `crt0.s`) ; `proofs/user/`, `proofs/compcert-bridge/` | prouvé sur le code machine (`KernelUSys.user_UT`) ; la sémantique `Asm` de CompCert n'est reliée à riscv-coq qu'en partie (T8) |
| Micronoyau | `proofs/kernel/Kernel.v`, `AbsKernel.v` ; stubs : `proofs/priv/KernelEntry.v`, `KernelExit.v`, `KernelTramp.v` | prouvé contre `AbsKernel.step`, compilé par `compiler_correct_wp` ; stubs prouvés sur l'ISA |
| Amorçage et image | `sw/boot/` ; `proofs/priv/KernelBoot.v` ; `proofs/kernel/KImage*.v` | prouvé sur les octets de l'image ; la transcription `.hex` → Rocq est contrôlée par script |
| Théorème final | `proofs/kernel/KOutQD12.v` (processeur), `KStepIG.v` (isolation, spécification), `KFinalC.v` | prouvé, trois axiomes standard |
| Spécification | riscv-coq (sous-module de bedrock2) ; `proofs/priv/` (`CsrSpec.v`, `PmpSpec.v`, `SpecExec.v`) | supposée ; recoupée avec Sail et QEMU par tests |
| Processeur Kami | sous-module `deps/bedrock2`, modifié par `patches/` ; preuves dans `proofs/priv/Kami*.v` | raffinement prouvé (`KamiPipeRelD.p4mm_step_rel`, `KamiPrivGlue.kamiStep_priv_sound`) |
| Verilog engendré | produit par `scripts/regen-verilog.sh` ; copie figée `verif/formal/gen/mkTop.v` ; `proofs/fid/`, `verif/formal/` | vérifié formellement, règle par règle et étage par étage ; `bsc` non vérifié |
| Périphériques | `system.v` (bedrock2), `hw/rtl/clint.v`, `hw/rtl/uart_tx.v` ; `verif/formal/` | vérifié par SymbiYosys |
| Netlist, FPGA | `hw/rtl/ecp5_top.v`, `scripts/synth-ecp5.sh`, [hw/fpga/README.fr.md](../hw/fpga/README.fr.md) | simulé ; Yosys et nextpnr non prouvés ; jamais essayé sur carte |
| ASIC | `hw/asic/`, [j9-asic.md](j9-asic.md) | étude du cœur seul, sky130, LibreLane |

## Processeur

Kami `p4mm` : pipeline à 4 étages, RV32IM + Zicsr, modes M et U, PMP à 4 entrées sur les données et le fetch, traps précis, interruption du timer. Kami n'est utilisé que par la copie que bedrock2 épingle.

## Noyau et processus

Noyau statique, trois processus (producteur, consommateur et relais : le message va du producteur au relais, puis au consommateur ; tourniquet 0, 1, 2), pas d'allocation. Trois appels système : `sys_send`, `sys_recv`, `sys_yield`. Pas de préemption périodique : l'image autorise une interruption du minuteur au démarrage, le premier trap désarme le minuteur, ensuite chaque appel système rend la main (le relais n'appelle pas `sys_yield`). À chaque sortie du noyau, le stub de sortie règle la PMP pour le processus qui reprend.

## Interfaces entre couches

- **Appel système.** `ecall` depuis le mode U ; numéro dans `a7`, endpoint dans `a0`, valeur dans `a1` (`sw/user/sys.s`). Convention et ce qui en est établi : [t9-abi.md](t9-abi.md).
- **Plan mémoire.** Amorçage, stubs, noyau et ses données sous `0x1C00` ; code du relais à `0x1C00` (ni pile ni accès mémoire) ; du producteur à `0x2000`, du consommateur à `0x3000` ; piles de sommets `0x6000` (producteur) et `0x8000` (consommateur). Fixé par `sw/boot/boot.s` et les scripts d'édition de liens de `sw/user/`.
- **Sortie.** Le consommateur écrit sur le port MMIO `0x1001200c` ; `KOutQD12.hw_system_Q_out_D` porte sur le journal de ce port.
- **Noyau ↔ spécification abstraite.** `AbsKernel.step` est la référence du noyau ; chaque passage dans le noyau y est relié.
- **Logiciel ↔ matériel.** La spécification (riscv-coq + `proofs/priv/`) est la seule interface : le logiciel est prouvé contre elle, le processeur Kami la raffine.
- **Kami ↔ Verilog.** Les 24 règles de `p4mm` sont comparées une à une à celles de `mkTop.v` ([t3-fidelite-cadrage.md](t3-fidelite-cadrage.md)) ; `mkTop.v` et `system.v` sont vérifiés ensemble ([t6-system-formel.md](t6-system-formel.md)).
