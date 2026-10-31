# Copie figée du Verilog engendré, pour la CI

**Français** · [English](README.en.md)

Le Verilog du processeur n'est pas versionné : `scripts/regen-verilog.sh` le régénère dans `hw/rtl/generated/` (ignoré par git) depuis la sortie Bluespec de Kami, avec `bsc`. La CI légère (`.github/workflows/verif-legere.yml`) n'a ni Kami compilé ni `bsc` : elle vérifie les propriétés de `verif/formal/top.sby` sur la copie figée de ce dossier, que `scripts/formal-system.sh` prend aussi par défaut quand `hw/rtl/generated/` ou `~/bsc-src` manquent.

- `mkTop.v`, `mkBramInst.v` — sortie de `scripts/regen-verilog.sh` ; `PROVENANCE.txt` donne la date, la version de `bsc`, le commit de Kami et les empreintes SHA-256 des fichiers engendrés et de leurs sources Bluespec.
- `FIFO2.v`, `RegFile.v` — bibliothèque Verilog de `bsc` (Bluespec Compiler 2026.07.1, build 63665af), copyright Bluespec Inc., licence BSD-3-Clause : `LICENSE-bsc.txt`.

Rafraîchir après toute régénération du Verilog (`formal-system.sh` échoue tant que la copie diffère du Verilog engendré présent) :

```bash
cp hw/rtl/generated/{mkTop.v,mkBramInst.v,PROVENANCE.txt} verif/formal/gen/
```
