# Architecture de la pile

**Français** · [English](architecture.en.md)

## Couches et théorèmes qui les relient

```
(7) Programmes utilisateur (C freestanding)
        │  CompCert : sémantique C  ⇒  Asm RISC-V            [prouvé par CompCert]
        │  pont Asm CompCert ⇒ binaire riscv-coq              [J6 : validateur ; J7 : théorème]
(6) Micronoyau (bedrock2) + stubs asm de trap
        │  compiler.Pipeline.compiler_correct                 [existant dans bedrock2]
        │  stubs : preuve directe sur riscv-coq               [J4]
(5) Binaire RV32 exécuté sur la machine riscv-coq (spec ISA)
        │  raffinement processeur ⇒ spec ISA                  [existant pour p4mm, à étendre en J3]
(4) Processeur Kami (p4mm : 4 étages, MMIO)
        │  extraction OCaml → Bluespec → bsc                  [NON prouvé ; réduit par riscv-formal en J2]
(3) RTL Verilog
        │  Yosys                                              [NON prouvé ; fermé par équivalence formelle en J2]
(2) Netlist de portes (cellules ECP5, puis sky130/gf180)
        │  nextpnr / OpenLane                                 [NON prouvé]
(1) Silicium : FPGA ECP5 (ECP5-5G Evaluation Board, choisie le 2026-10-30 ; d'abord prévu : ULX3S), puis ASIC
```

Les noms de théorèmes marqués « existant » viennent du dépôt bedrock2 :
`compiler.Pipeline.compiler_correct` (compilateur), `end2end_lightbulb` dans `end2end/src/end2end/End2EndLightbulb.v` (démo ampoule, processeur `p4mm`), `processor/` (équivalence Kami ↔ riscv-coq). Les noms des théorèmes à écrire sont à fixer au fil des jalons.

## Ce que le socle prouve déjà, et ce qu'il ne prouve pas

Prouvé (bedrock2, démo ampoule) : un programme bedrock2 unique, compilé vers du RISC-V position-indépendant, exécuté sur le processeur Kami, ne produit que des traces d'E/S autorisées par la spec.

Pas couvert, donc à construire pour un micronoyau :
- interruptions, exceptions, CSR, `mret` ;
- mode utilisateur et isolation mémoire (PMP) ;
- plusieurs programmes qui coexistent, dont certains produits par un autre compilateur (CompCert).

## Décisions de conception

1. **Noyau non préemptible.** Les interruptions sont masquées pendant le noyau. Une entrée dans le noyau est atomique du point de vue de l'utilisateur, donc le théorème du compilateur bedrock2 s'applique tel quel entre deux événements.
2. **Noyau statique.** 2 à 4 processus, partitions mémoire fixes (PMP), pas d'allocation dynamique, ordonnanceur round-robin sur timer.
3. **Appels système.** `yield`, `send`/`recv` (endpoints fixes), `uart_write`, `exit`.
4. **Stubs de trap en assembleur** (~50 instructions), prouvés au niveau ISA sur riscv-coq, exposés à bedrock2 comme appels externes spécifiés.
5. **Côté CompCert**, les appels système sont des fonctions externes à trace d'événements.
6. **Une extension du CPU = sa preuve de raffinement**, dans le même jalon.

## Interfaces entre sous-projets

| Interface | Producteur | Consommateur | Où |
|---|---|---|---|
| Spec ISA (états, `run1`) | riscv-coq | preuve du CPU, preuve des stubs, compilateur | `deps/` |
| Spec matérielle (modules Kami) | `hw/kami/` | preuve de raffinement | `proofs/processor/` |
| Spec abstraite du noyau | `proofs/kernel/` | preuve du code, preuve système | `proofs/kernel/` |
| Convention d'appel système | `sw/boot/`, `sw/user/` | noyau, CompCert | `docs/` (à écrire en J5/J6) |
| Plan mémoire (partitions) | `sw/boot/` | noyau, PMP, linker scripts | `sw/boot/` |
