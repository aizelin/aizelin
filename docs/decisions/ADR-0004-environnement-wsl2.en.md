# ADR-0004 — Environment: WSL2 + Ubuntu 24.04

[Français](ADR-0004-environnement-wsl2.md) · **English** — translation; the French document remains the reference.

- Status: accepted
- Date: 2026-10-09

## Context
The machine runs Windows and has neither WSL, nor Rocq/Coq, nor opam, nor make, nor Yosys. bedrock2 relies on Makefiles, git submodules and OCaml/dune; the open-source hardware tooling is mostly developed for Linux.

Resources: Ryzen 5 5600G (6c/12t), 15.6 GB of RAM, virtualisation enabled; C: 38 GB free, D: 29 GB free (two SSDs). Later correction: an F: disk of 233 GB (209 GB free, labelled “hdd”, type not confirmed) also existed and had been missed; it lifts the space constraint, probably at the cost of speed.

## Decision
WSL2 with Ubuntu 24.04. The distribution is moved to D: (`wsl --import`). Builds are done in a clone on WSL's ext4; the repository `D:\PROJECT\RISC-V` remains the reference (`receive.denyCurrentBranch=updateInstead`): initial state, replaced by the update below. See [docs/setup-wsl.en.md](../setup-wsl.en.md).

The versions of OCaml and Rocq are fixed in J0 from bedrock2's CI, in `env/versions.env`, and do not change any more.

## Consequences
- (+) Natively supported tooling, reproducible builds.
- (−) Installing WSL requires administrator rights and a reboot: an action of the project owner.
- (−) The disk (29 GB free on D:) is tight; regular purging needed.
- (−) 15.6 GB of RAM: WSL ceiling ≈ 11 GB (`.wslconfig`), builds with limited parallelism.

## Update of 2026-10-09 (new PC)
The PC changed: Core Ultra 5 226V (8c/8t), 15.7 GB of RAM, **a single C: SSD**, 155 GB free. The lines above describe the old machine and are kept for the record; what changes:
- The distribution **stays on C:**: no more `export`/`import` to D:, the space constraint disappears.
- The reference repository is no longer a Windows folder but **GitHub** (`kovarci/RISC-V`, private at the time, replaced by the public repository `aizelin/aizelin-riscv`); builds are done in a clone `~/risc-v` on WSL's ext4, synchronisation goes through `git push`/`git pull` (end of `receive.denyCurrentBranch=updateInstead`).
- `.wslconfig`: 11 GB, 6 processors, 8 GB of swap on `C:\WSL`.

## Alternatives rejected
- **Native Windows**: Rocq Platform exists for Windows, but the bedrock2/Kami chain is very fragile there.
- **Docker / Nix**: useful to freeze the environment later, but they go through WSL2 on Windows anyway and are not installed.
