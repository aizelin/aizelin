# Reproducible environment

[Français](repro-env.md) · **English**

- Version source of truth: `env/versions.env` (Rocq 9.2.0 / OCaml 4.14.2, bedrock2 `f3d6551`, CompCert 3.18 `14d6160`, bsc `63665af`, Yosys 0.33, Sail 0.16).
- `env/Containerfile`: Ubuntu 24.04 + `env/setup-ubuntu.sh` + `env/setup-bsc.sh` (the same scripts as on the working machines).
- `scripts/repro-env.sh image | shell | check | check-image`: builds the image (podman or docker), opens a shell, or runs the short check.
- Short check (~1 min): tool versions = `versions.env`, compile `proofs/kernel/AbsKernel.v`, `rocqchk`.
- Verified 2026-11-25 on the secondary compute machine (Ubuntu 24.04, switch `riscv-verified`): `check` = OK.
- Not tested: the image build (no podman, docker or Nix on the secondary compute machine).
- Limits: the `ubuntu:24.04` base and apt packages (Yosys 0.33, nextpnr, Verilator, Icarus) are not digest-pinned; the formal tools (eqy, sby, yices, rIC3 from `versions.env`, `scripts/eqy-env.sh`) and the `sail` opam switch are not in the image.
- The full proof build remains `scripts/j0-build.sh` then `scripts/kernel-build.sh` (durations: [README](../README.md#installation)).
