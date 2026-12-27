# Environnement reproductible

**Français** · [English](repro-env.en.md)

- Source de vérité des versions : `env/versions.env` (Rocq 9.2.0 / OCaml 4.14.2, bedrock2 `f3d6551`, CompCert 3.18 `14d6160`, bsc `63665af`, Yosys 0.33, Sail 0.16).
- `env/Containerfile` : Ubuntu 24.04 + `env/setup-ubuntu.sh` + `env/setup-bsc.sh` (mêmes scripts que sur les machines de travail).
- `scripts/repro-env.sh image | shell | check | check-image` : construit l'image (podman ou docker), ouvre un shell, ou lance le contrôle court.
- Contrôle court (~1 min) : versions des outils = `versions.env`, compilation de `proofs/kernel/AbsKernel.v`, `rocqchk`.
- Vérifié le 2026-11-25 sur la machine de calcul secondaire (Ubuntu 24.04, switch `riscv-verified`) : `check` = OK.
- Non testé : la construction de l'image (ni podman, ni docker, ni Nix sur la machine de calcul secondaire).
- Limites : la base `ubuntu:24.04` et les paquets apt (Yosys 0.33, nextpnr, Verilator, Icarus) ne sont pas épinglés par condensat ; les outils formels (eqy, sby, yices, rIC3 de `versions.env`, `scripts/eqy-env.sh`) et le switch opam `sail` ne sont pas dans l'image.
- Le build complet des preuves reste `scripts/j0-build.sh` puis `scripts/kernel-build.sh` (durées : [README](../README.fr.md#installation)).
