# Cadrage : `misa` et `fence` dans la spécification et le matériel

2026-10-28. Cadrage seulement : aucun fichier de preuve, du matériel ou de la spécification n'est modifié. La
décision de lancer le chantier revient à l'utilisateur, parce qu'il touche le processeur prouvé et les preuves des
CSR et demande plusieurs cycles de reconstruction complète (environ 12 h chacun).

## 1. Le constat

La spécification exécutable ([spec-executable.md](spec-executable.md) §6) a trouvé deux instructions que la
plateforme des théorèmes fait échouer, alors que le matériel les exécute :

| Instruction | Matériel | Spécification | Conséquence |
|---|---|---|---|
| `fence` (pred/succ) | nop (règle `wbNmZ`, pc + 4) | primitive `fence` de riscv-coq, `False` dans `MinimalMMIO` : échec de plateforme | `fence-01` de riscv-arch-test et les `fence` des programmes aléatoires sont hors de la spécification |
| lecture de `misa` (0x301) | `0xFFFFFFFF` (`rv32CsrRead`, branche par défaut : classe « uns ») | `misa` est « libre » dans `CsrSpec.ccls_of` (`Extensions` non modélisé) : échec de plateforme | les dix tests `privilege` qui prennent un trap sont hors de la spécification (leur gestionnaire lit `misa`) |

Les théorèmes ne sont pas faux : un échec de plateforme exclut l'exécution, et aucun programme du système (noyau,
stubs, deux binaires CompCert) n'exécute `fence` ni ne lit `misa`. C'est une limite de couverture, et, pour `misa`,
un écart du matériel à l'ISA : `0xFFFFFFFF` n'est pas une valeur légale (l'ISA demande 0, « non implémenté », ou un
`MXL` et des extensions réels).

## 2. `fence` : un nop dans la plateforme

**Changement.** `PrivPlatform.interpret_priv` : `Fence _ _` → `postF tt s` (comme `sfence.vma`, déjà un nop :
`CsrSpec.sat_sfence_nop`). `MinimalMMIO` et T-user restent inchangés.

**Preuves à reprendre.**
- T-priv (`KamiRiscvStep.v`, 11 263 lignes après recollement de `KamiCsr.v`) : le cas d'exécution d'un `fence`
  passe aujourd'hui par le transfert depuis T-user, où il est contradictoire (le but « fence et CSR » de
  `execNm`, `docs/j3b-zicsr-traps.md` §1). Il faut une vraie preuve : le matériel retire un `fence` valide par
  `wbNmZ` (rd = 0), pc + 4, sans effet sur les registres ni la mémoire. C'est la forme des autres instructions sans
  écriture ; le gabarit existe (`sat_sfence_nop`, cas `nop_word`).
- `SpecExec` : `exec_action` refuse `Fence` ; il faut l'ajouter au niveau `exec_priv` et reprendre
  `exec_priv_sound`/`exec_priv_outcome` (petit).
- Noyau : rien (les preuves n'utilisent `fence` que comme instruction sans effet, `KernelConf2.NAPS`).

**Matériel.** Inchangé.

**Coût estimé.** Un à deux jours, surtout pour le cas T-priv (compilations de `KamiRiscvStep.v` de plusieurs
dizaines de minutes) ; puis vérification complète en clone neuf.

**Gain.** `fence-01` exécutable par la spécification ; `GEN_SPEC` de `gen.py` devient inutile ; une exclusion de
moins dans T-priv.

## 3. `misa` : deux options

**Option A, sans toucher au matériel.** La spécification lit `misa` comme le matériel : `0xFFFFFFFF`, écriture
ignorée. Dans `PrivPlatform.regs_get`, `MXL` = 3 et `Extensions` = 2^26 − 1 donnent bien `(3 << 30) | ext` =
`0xFFFFFFFF` ; `regs_set` les ignore. `ccls_of MISA` passe de « libre » à une classe lisible. À reprendre :
`CsrSpec` (la classe « uns » suppose `getCSR c = Return (-1)` syntaxiquement, `getCSR_ones`, ce qui n'est pas le
cas de `MISA`, lu par champs ; et `MXL` sert aussi à `mstatus`, dont les lemmes supposent `MXL` = 1), puis le cas
CSR de T-priv. **Défaut** : la spécification entérine une valeur illégale pour l'ISA ; QEMU et le matériel
divergent alors sur les tests qui testent les extensions à partir de `misa`.

**Option B, conforme à l'ISA.** `misa` se lit 0 (« non implémenté »), écriture ignorée. Matériel : ajouter
`kcsr_MISA` à la liste qui lit 0 dans `rv32CsrRead` (`patches/kami/0007`), régénérer le Verilog. Spécification :
`MXL` et `Extensions` lus 0 et figés, `ccls_of MISA` dans une classe « lecture 0, écriture ignorée » (la classe
« zéro » actuelle fait trapper l'écriture, comme pour `mhartid`). À reprendre : `CsrSpec`, le cas CSR de T-priv,
et les lemmes de `mstatus` si `MXL` y intervient. **Variante** : lire `0x40001100` (`MXL` = 1, I et M), plus
informatif, même coût.

**Coût estimé.** Deux à quatre jours pour l'une ou l'autre option, dont la régénération du Verilog (option B),
une reconstruction complète du dossier `processor` et du noyau, et la vérification en clone neuf.

**Gain.** Les dix tests `privilege` qui prennent un trap deviennent exécutables par la spécification ; avec
l'option B, le matériel devient conforme à l'ISA sur `misa`.

## 4. Recommandation

Commencer par `fence` (matériel inchangé, preuve locale), puis `misa` dans l'option B. Chaque étape sur sa
branche, vérifiée depuis un clone neuf avant fusion. Si le temps manque, `fence` seul apporte déjà l'essentiel de
la couverture ; `misa` relève surtout de la conformité.
