# Cadrage : `misa` et `fence` dans la spécification et le matériel

**Français** · [English](misa-fence-cadrage.en.md)

2026-10-28. Cadrage écrit avant le chantier (sections 1 à 4, inchangées) ; le propriétaire du projet l'a lancé le même jour,
sur une seule branche, avec la variante « `MXL` = 1, extensions I et M ». Ce qui a été fait, et en quoi cela
s'écarte du cadrage (dont le bit U de `misa`, oublié par la variante `0x40001100`) : section 5.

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

## 5. Réalisation (branche `misa-fence`)

**`fence`, dans riscv-coq plutôt que dans la plateforme privilégiée.** Le cadrage prévoyait un nop dans
`PrivPlatform.interpret_priv`, laissant `MinimalMMIO` et T-user inchangés. La spécification de base est patchée à
la place (`patches/riscv-coq/0002`) : `ExecuteI` traduit `Fence pred succ` par `Return tt`, comme `Fence_i`. La
primitive `fence` n'est donc plus jamais appelée, ni par T-user ni par T-priv, et `SpecExec` n'a rien à changer.
C'est la sémantique de l'ISA pour ce cœur : un seul hart, sans cache ni réordonnancement des accès, où `fence`
n'ordonne rien qui ne le soit déjà. Le prix est un écart de plus à riscv-coq d'amont (T2, déjà patché pour la
PMP par `0001`).

**`misa` = `0x40101100`** (`MXL` = 1, extensions I et M, et bit U ; 1 074 794 752). La variante du cadrage,
`0x40001100`, oubliait le bit U (bit 20) : l'ISA le met à 1 quand le mode utilisateur existe, ce qui est le cas
de ce cœur depuis J3b/A3.1 (`mret` vers U, traps depuis U, PMP en mode U). Le bit S reste à 0 (pas de mode S),
comme les bits des extensions absentes (A, C, F, D, H…).
- Matériel (`patches/kami/0013`) : `kcsr_MISA` (0x301) dans `rv32CsrRead`, valeur `rv32MisaVal` écrite par
  concaténation (`0x401` sur 12 bits, `0x01100` sur 20 bits), pour rester sous les littéraux `nat` que
  l'imprimeur Bluespec sait écrire. L'écriture reste ignorée, comme pour toute adresse que `rv32CsrWrite` ne liste
  pas.
- Spécification : `PrivPlatform.regs_get` lit `Extensions` = `0x101100` (1 052 928) ; `MXL` vaut déjà 1.
  `setCSR MISA` est déjà `Return tt` dans riscv-coq.
- Preuves des CSR : `misa` passe de la classe « libre » à la classe `COnes` de `CsrSpec.ccls_of`, dont la valeur
  lue devient `ones_val c` (`0x40101100` pour `misa`, −1 pour les autres) ; `sat_getCSR_ones` remplace
  `getCSR_ones` (la lecture de `misa` se fait par champs, pas par un `Return` syntaxique) ; dans `KamiCsr`, la
  table `class_ok` vérifie aussi la valeur lue, et `read_model` traite `misa` à part.

**QEMU sans H.** Avec `misa` = `0x40001100` (premier essai), les dix tests `privilege` qui prennent un trap
divergeaient de QEMU : le gestionnaire d'`arch_test.h` lit le bit H (bit 7) de `misa` pour choisir la largeur de
la signature des traps, et QEMU 8.2 active H par défaut. L'ancien `0xFFFFFFFF` concordait donc par accident (H à 1
des deux côtés). `scripts/arch-test.sh` lance maintenant QEMU avec `-cpu rv32,c=false,h=false` : 14 tests
`privilege` sur 15 concordent de nouveau, le quinzième (`misalign-jal-01`) ne différant toujours que par une
adresse absolue.
