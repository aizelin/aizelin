# T3 — L'extension M telle que compilée par `bsc`, vérifiée contre l'ISA (2026-10-31)

**Français** · [English](t3-m-formel.en.md)

**Point de départ.** L'écart **T3** de [tcb.md](tcb.md) — l'extraction Kami → Bluespec → Verilog n'est pas prouvée — porte deux modifications faites ici et couvertes par des tests seulement : l'imprimeur Bluespec étendu pour les instructions M (`patches/kami/0004`) et les diviseurs de `MulDiv.bsv`, bibliothèque de Kami, ramenés de la largeur 2n à la largeur n (`patches/kami/0005`, sans quoi le diviseur de 64 bits ne tenait pas sur l'ECP5) ; le contrôle était le test différentiel aléatoire des huit instructions M contre un interpréteur indépendant (`scripts/rv32i-random.sh`). Ce document décrit la vérification formelle du chemin de données M **tel que `bsc` le compile** : `scripts/formal-m.sh`, fichiers dans `verif/formal/`.

## 1. Ce qui est vérifié

L'enveloppe `verif/formal/MCheck.bsv` reprend la branche `funct7 == 7'h1` de l'expression d'exécution que l'imprimeur de Kami écrit dans `Proc.bsv` (règle `execNm` : la sémantique `rv32DoExec` de Kami pour M, avec les cas particuliers de l'ISA — division par zéro, dépassement −2^31 / −1 — que Kami écrit lui-même), reparenthésée mais aux mêmes sous-expressions, appelant les fonctions de `MulDiv.bsv` patché exactement comme `Proc.bsv`. Elle est compilée par le même `bsc` que `mkTop.v` (`scripts/regen-verilog.sh`) ; le Verilog obtenu montre la même traduction que dans `mkTop.v` : multiplieurs de 128 bits sur les opérandes étendus dont on garde une moitié, division signée réalisée par la division non signée des valeurs absolues puis le rétablissement du signe, `/` et `%` non signés tels quels.

Propriété (`verif/formal/m_props.v`) : pour tout `funct3` et tous opérandes `a`, `b` de 32 bits, le résultat égale la référence écrite d'après le chapitre M du manuel RISC-V : `mul`, produit bas de 32 bits ; `mulh`, `mulhsu`, `mulhu`, moitié haute du produit de 64 bits des opérandes étendus (signés, mixtes, non signés) ; `divu`, `remu` ; `div` et `rem` **tronqués vers zéro, reste du signe du dividende**, écrits par leur définition — quotient des valeurs absolues affecté du produit des signes, reste des valeurs absolues affecté du signe du dividende — ; division par zéro (quotient tout à un, reste égal au dividende) et dépassement (quotient −2^31, reste 0) selon la table de l'ISA. Le module est combinatoire : un contrôle borné de profondeur 1 est exhaustif. **Prouvé** en une seconde (`m_prove`). Contre-épreuve : `remu` remplacé par `divu` est réfuté (`m_mut`).

## 2. La définition de la division signée

La référence écrit la division signée par sa définition plutôt que par les opérateurs signés `/` et `%` de Verilog (sémantique tronquée vers zéro, celle de l'ISA) : avec ces opérateurs, le solveur doit comparer deux diviseurs de 32 bits de structures différentes et n'en sort pas (cinq minutes sans verdict, de même pour un multiplieur de 64 bits partagé comparé à un multiplieur de 32 bits : le produit bas a donc son propre multiplieur dans la référence). La définition ne dépend pas de la largeur : `verif/formal/divdef.v` la confronte aux opérateurs signés de Verilog pour tout diviseur non nul hors dépassement, **exhaustivement à 8 et 12 bits** (`m_divdef8`, moins d'une seconde ; `m_divdef12`, 23 s). Ce n'est pas une preuve à 32 bits de la définition, qui est celle des manuels ; c'est le garde-fou contre une erreur d'écriture.

## 3. Le patch 0005 n'a pas changé la fonction

`verif/formal/MulDivW.bsv`, enveloppe de largeur `N` des quatre fonctions de division et de reste de `MulDiv.bsv`, est compilée avec le `MulDiv.bsv` patché et avec celui d'origine (celui du commit de Kami qu'épingle bedrock2, lu par `git show`), et `verif/formal/muldiv_miter.v` compare les deux Verilog pour tout sélecteur et tout diviseur non nul : **égaux à 8 bits** (`m_patch8`, 7 s) **et à 12 bits** (`m_patch12`, 537 s ; tâche longue, lancée avec `LONG=1`). Raison mathématique, valable à toute largeur : étendre les opérandes à 2n bits, diviser, puis tronquer donne le même résultat que diviser à n bits ; le seul cas où la division à 2n bits diffère de celle à n bits est le dépassement −2^(n−1) / −1, dont le quotient 2^(n−1) se tronque en −2^(n−1), ce que donne aussi la division à n bits — et que Kami traite à part de toute façon. À 32 bits, la comparaison directe du `MulDiv.bsv` d'origine à la référence n'aboutit pas (diviseurs de 64 et 32 bits).

## 4. Ce que cela dit, et ce que cela ne dit pas

Dit : l'expression M que l'imprimeur de Kami écrit (patch 0004) et la bibliothèque `MulDiv.bsv` patchée (0005), compilées par `bsc`, calculent pour tous opérandes la sémantique M de l'ISA — ces deux modifications non prouvées de la chaîne sont désormais couvertes par une preuve sur leur chemin de données, et non plus seulement par le test aléatoire. La chaîne de l'extension M devient : sémantique M de riscv-coq ⇐ preuve Coq (pont, `patches/bedrock2/0002`) ⇒ `rv32DoExec` de Kami ⇐ ce contrôle ⇒ Verilog de `bsc`. Ne dit pas : (1) que la copie de l'expression dans `mkTop.v`, inlinée avec les registres du pipeline, est identique à l'enveloppe — c'est une comparaison par lecture (même texte source, même compilateur, même traduction observée dans les deux Verilog) ; (2) rien sur le reste de l'extraction (fetch, décodage, CSR, pipeline, ordonnanceur de `bsc`) : **T3 reste ouvert**, atténué sur l'extension M ; (3) à 32 bits, la définition de la division signée et l'identité du patch sont des faits mathématiques, contrôlés à largeur réduite seulement.

## 5. Reproduction

```
scripts/formal-m.sh                      # dans un clone construit (hw/rtl/generated/work/bsv/MulDiv.bsv de regen-verilog.sh)
GEN=<dossier de regen-verilog.sh> KAMI=<dépôt Kami épinglé> OUT=<dossier> LONG=1 scripts/formal-m.sh
```

Outils : `bsc` (`~/bsc-src/inst`), SymbiYosys et yices (`~/formal-tools/inst`). Tâches (`verif/formal/m.sby`) : `m_prove`, `m_mut`, `m_divdef8`, `m_divdef12`, `m_patch8` (une minute en tout), `m_patch12` avec `LONG=1` (neuf minutes). Sortie : `OUT/mkMCheck_formal.v` (le Verilog compilé par `bsc`, augmenté des propriétés), `OUT/mkMulDivW_*.v`, `OUT/m_<tâche>/`.

**Vérifié depuis un clone neuf** (`~/t3-fresh`, clone superficiel de `t3-m-formel` au commit `890e492`, `MulDiv.bsv` patché de `~/risc-v-fresh15`, Kami épinglé `9217329`) : les cinq tâches par défaut au résultat attendu — `m_prove`, `m_divdef8`, `m_divdef12`, `m_patch8` `PASS`, `m_mut` `FAIL` — en moins d'une minute ; `m_patch12` (`LONG=1`) passée une fois dans l'arbre de travail, 537 s.
