# J3a : extension M (MUL, MULH, MULHSU, MULHU, DIV, DIVU, REM, REMU)

**Français** · [English](j3a-extension-m.en.md)

Fait le 2026-10-13/14. Premier pas de J3 ; choisi parce que, d'après la lecture du pipeline ([gap-analysis.md](gap-analysis.md)), il ne touche pas aux preuves de raffinement du pipeline (`p4st ⊑ p3st ⊑ pdec ⊑ pinst`, génériques en `AbsExec`), seulement à `rv32DoExec` et à la dernière marche `KamiRiscvStep.v`. Cette hypothèse de lecture est **confirmée par le build** : aucun fichier de `Kami/Ex/Proc*` n'a été modifié.

## Ce qui a changé

| Couche | Fichier (patch) | Changement |
|---|---|---|
| Matériel, spec Kami | `Kami/Ex/IsaRv32.v` (`patches/kami/0003`) | `rv32DoExec` traite `opcode_OP` avec `funct7 = 1` : MUL, MULH, MULHSU, MULHU (produits hauts sur 64 bits après extension), DIV, DIVU, REM, REMU avec les cas limites de `ExecuteM.v` de riscv-coq (division par zéro, MIN / -1) |
| Spec du processeur | `processor/KamiRiscvStep.v` (`patches/bedrock2/0002`) | `iset := RV32IM` au lieu de `RV32I` : le processeur raffine désormais `run1 RV32IM` |
| Théorème de bout en bout | `end2end/End2EndPipeline.v` (`patches/bedrock2/0002`) | instance `bitwidth_iset 32 RV32IM` |
| Imprimeur Bluespec | `PP.ml` (`patches/kami/0004`) | les extensions de signe/zéro sont annotées de leur largeur : `bsc` refusait « Bit vector of unknown size » dans `multiply_unsigned(signExtend(x), …)` |
| Bibliothèque Bluespec | `MulDiv.bsv` (`patches/kami/0005`) | divisions et restes sur `n` bits (la version de Kami étend à `2n` bits avant de diviser : un diviseur de 64 bits, 97 606 LUT, soit 116 % d'un ECP5 85k) |

L'ordre d'application est dans `scripts/j0-build.sh` (0001, 0003 pour Kami ; 0001, 0002 pour bedrock2) et `scripts/regen-verilog.sh` (0002, 0004, 0005).

## La preuve

`kamiStep_sound_case_execNm` et `execNmZ` (`KamiRiscvStep.v`) évaluent par tactiques le décodage de riscv-coq et l'exécution de Kami pour chaque instruction, puis ferment chaque but par un calcul sur les mots. Avec `RV32IM`, le décodeur de riscv-coq évalue aussi `decodeM` : **18 buts de plus** dans `execNm`, plus un but pour un `funct7` indéfini, et un cas de plus dans `execNmZ` (instruction M avec `rd = 0`, que Kami ne décode pas).

- **MUL** : fermé par `reflexivity` (`Zmod.mul` des deux côtés).
- **MULH, MULHSU, MULHU** : trois lemmes (`mulh_ok`, `mulhsu_ok`, `mulhu_ok`) qui ramènent `highBits (x * y)` de riscv-coq (`bitSlice (x*y) 32 64`) au `split2 32 32` du produit modulo 2^64 de Kami. Ingrédients : `bitSlice z 32 64 = (z / 2^32) mod 2^32`, `Z.mul_mod`, et `((P mod 2^64) / 2^32) mod 2^32 = ((P / 2^32) mod 2^32) mod 2^32` (par `lia`).
- **DIV, DIVU, REM, REMU** : Kami et riscv-coq utilisent les mêmes opérations (`Zmod.squot`, `udiv`, `srem`, `umod`) ; il reste à décider les tests de cas limites. Le découpage de Kami (`dest_Zeqb`) laisse dans le contexte des hypothèses `Zmod.unsigned (krf …) = / <> …` ; les tactiques `eqb_true_tac`, `eqb_false_tac`, `mdecide`, `mdivrem` s'en servent pour évaluer les `Zmod.eqb` de riscv-coq. 17 buts (zéro, débordement, général pour chacune).

**Fragilité connue.** La preuve d'origine repose sur des numéros de buts écrits en dur (`42:`, `40,41:`, `2:`) ; ils sont déplacés par l'ajout des buts M (`61:`, `59,60:`, `2:`, et `43:` dans `execNmZ`). Un bloc générique (`all: try (assert_fails …; first [ … ])`) remplace les numéros pour les buts M. Tout changement du décodeur Kami ou de riscv-coq peut redéplacer ces numéros : le message d'erreur sera « Failed to progress » sur `mcomp_step_in`.

## Résultats

- `KamiRiscvStep.vo` et `KamiRiscv.vo` compilent avec `iset := RV32IM` (≈ 8 min de calcul).
- `execLd`, `execLdZ`, `execSt` compilent **sans modification** sous `RV32IM`.
- `make processor end2end` complet vert ; **`Print Assumptions end2end_lightbulb` = les 3 axiomes standard**, inchangés (`PropExtensionality.propositional_extensionality`, `FunctionalExtensionality.functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq`), relevé archivé dans [axioms/end2end_lightbulb-rv32im-2026-10-14.txt](axioms/end2end_lightbulb-rv32im-2026-10-14.txt). Le théorème de bout en bout vaut donc pour le processeur **avec** l'extension M.
- Les patchs, appliqués dans l'ordre à des fichiers pristines, redonnent octet pour octet l'arbre qui a été compilé (vérifié par `cmp`).
- **Reproduction depuis un clone neuf** (2026-10-14) : `git clone` de `kovarci/RISC-V` (dépôt privé de l'époque, devenu `aizelin/aizelin-riscv`) au commit `986983c`, puis `scripts/j0-build.sh` : les quatre patchs s'appliquent, `make` complet vert (58 min de mur sur 6 cœurs, machine chargée par d'autres tâches), `Print Assumptions end2end_lightbulb` = les mêmes 3 axiomes. `scripts/regen-verilog.sh` dans ce clone redonne un `Proc.bsv` identique et un Verilog identique au caractère près, hors les commentaires d'en-tête de `bsc` (date).
- **Tests d'architecture officiels** sur ce matériel : 45 / 45 identiques à QEMU (voir [j2-synthese-ecp5.md](j2-synthese-ecp5.md) §3 quater).

### Matériel (régénéré avec `scripts/regen-verilog.sh`)

Test différentiel aléatoire (`scripts/rv32i-random.sh`, voir [j2-synthese-ecp5.md](j2-synthese-ecp5.md) §3 ter), étendu aux instructions M avec des valeurs initiales choisies pour atteindre 0, 1, -1, MIN, MAX :

- **RTL final avec M : 2 000 / 2 000 graines concordantes** (programmes de 800 instructions, ≈ 65 instructions M chacun) contre l'interpréteur Python indépendant, qui implémente les huit instructions d'après la spécification RISC-V non privilégiée (chap. M) ; la variante intermédiaire (diviseurs de 64 bits, non retenue) : 2 300 / 2 300 ;
- **RTL d'avant (sans M) : 0 / 20** : le test détecte bien l'absence.

Synthèse et placement-routage (ECP5 85k, `scripts/pnr-ecp5.sh`) :

| | sans M | avec M, diviseurs `2n` bits | avec M, diviseurs `n` bits (retenu) |
|---|---|---|---|
| `TRELLIS_COMB` | 26 802 (32 %) | 97 606 (**116 %**, ne tient pas) | 38 122 (45 %) |
| `MULT18X18D` (DSP) | 0 | 10 | 10 |
| Fréquence maximale | 35,88 MHz | – | **5,90 MHz** (échec à 35 MHz) |

**Coût réel de l'extension M telle que faite ici : la fréquence tombe à 5,9 MHz**, parce que la division est combinatoire en un cycle (quatre diviseurs de 32 bits dans l'étage d'exécution). C'est un choix de simplicité : il garde le pipeline et ses preuves intacts. La suite logique, si la fréquence compte, est un diviseur multi-cycle (le module `Divider32` de Kami existe mais n'est branché nulle part) ; cela demande un étage d'exécution qui cale, donc de toucher à la preuve du pipeline. Le programme ampoule n'utilise aucune instruction M.

## Écarts de confiance ajoutés ou modifiés (`tcb.md`)

- **T3 (étendu)** : `MulDiv.bsv` et les deux modifications de l'imprimeur (`PP.ml`) ne sont couverts par aucune preuve. Contrôle de substitution : le test différentiel aléatoire. Le code de division de `MulDiv.bsv` n'est plus celui de Kami d'origine (patch 0005).
- **Spécification** : le processeur raffine maintenant `run1 RV32IM`. Le programme ampoule ne contient que des instructions de base ; l'instance `bitwidth_iset 32 RV32IM` est triviale.
