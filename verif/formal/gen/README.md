# Frozen copy of the generated Verilog, for the CI

[Français](README.fr.md) · **English**

The processor's Verilog is not versioned: `scripts/regen-verilog.sh` regenerates it into `hw/rtl/generated/` (ignored by git) from Kami's Bluespec output, with `bsc`. The light CI (`.github/workflows/verif-legere.yml`) has neither a compiled Kami nor `bsc`: it verifies the properties of `verif/formal/top.sby` on the frozen copy in this folder, which `scripts/formal-system.sh` also takes by default when `hw/rtl/generated/` or `~/bsc-src` are missing.

- `mkTop.v`, `mkBramInst.v` — output of `scripts/regen-verilog.sh`; `PROVENANCE.txt` gives the date, the `bsc` version, the Kami commit and the SHA-256 digests of the generated files and of their Bluespec sources.
- `FIFO2.v`, `RegFile.v` — Verilog library of `bsc` (Bluespec Compiler 2026.07.1, build 63665af), copyright Bluespec Inc., BSD-3-Clause license: `LICENSE-bsc.txt`.

Refresh after every regeneration of the Verilog (`formal-system.sh` fails as long as the copy differs from the generated Verilog present):

```bash
cp hw/rtl/generated/{mkTop.v,mkBramInst.v,PROVENANCE.txt} verif/formal/gen/
```
