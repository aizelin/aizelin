# T8 L5 : le port de sortie `0x1001200c`

**Français** · [English](t8-l5-port-de-sortie.en.md)

Préparation de la décision L5 du [plan T8](t8-plan.md) ; **décision du 2026-11-12 (propriétaire du projet) : option A**, l'option B n'est pas retenue. Prototype de l'option B sur la branche `t8-l5` (non fusionnable : `sw/user/consumer.c`, `consumer.ld` et `scripts/build-user.sh` y changent ; `proofs/` seulement s'enrichit de `compcert-bridge/T8Volatile.v`, voir § 3).

## Les deux options

- **A (état actuel).** `consumer.c` écrit `*(volatile unsigned *) 0x1001200c`. L'adresse est un `Vint` pour CompCert : `exec_store` (`Asm.v`) est bloqué, `volatile_store_sem` exige un `Vptr`. L'instruction est hors du périmètre de T8 ; seul le contrôle d'octets (`T8Validate`) la couvre. Écart consigné dans [tcb.md](tcb.md).
- **B.** `extern volatile unsigned out_port;` dans `consumer.c`, `out_port = 0x1001200c;` dans `consumer.ld`.

## 1. Prototype de B

Compilé avec `scripts/build-user.sh` (`CCDIR=~/compcert-ast`).

- CompCert accepte le symbole absolu : l'accès volatile devient `Ploadsymbol x11, out_port` puis `Psw x12, 0(x11)` (AST de `-sdump`). Aucun événement n'apparaît dans l'Asm : l'expansion `Asmexpand.expand_builtin_vstore` (OCaml, hors preuve) l'a déjà remplacé par un `sw` ordinaire.
- Piège : par défaut CompCert est en `-fpie`, un symbole externe est alors imprimé `la` et l'assembleur le lit par la GOT (`auipc` + `lw`, binaire de 184 octets, une GOT dans la région de code, avertissement RWX de `ld`). Il faut `-fno-pie` : l'imprimeur écrit `lla` (`auipc` + `addi`), que T8 sait déjà valider. Le producteur est alors identique octet pour octet ; son `.s` porte `.option nopic` au lieu de `.option pic` (directive ajoutée à la liste ignorée de `t8-asm-to-coq.py`).
- Binaire du consommateur : 168 octets avant et après ; deux mots changent (adresses `0x3038` et `0x303c`) :

| adresse | avant | après |
|---|---|---|
| `3038` | `100125b7` `lui a1,0x10012` | `1000f597` `auipc a1,0x1000f` |
| `303c` | `00c58593` `addi a1,a1,12` | `fd458593` `addi a1,a1,-44` |

  `a1` vaut `0x1001200c` dans les deux cas (`0x3038 + 0x1000f000 − 44`). Même nombre d'instructions, mêmes registres lus et écrits.
- T8 sur le prototype : `t8-asm-to-coq.py` (AST, recoupé avec le `.s`) produit `T8Consumer.v` avec `Ploadsymbol X11 out_port` à la place de `Pluiw` + `Paddiw` ; `Consumer_main_validated` se compile ; décaler `out_port` de 4 dans la table des symboles est refusé. `t8-validate.sh` en entier (B = `final-main3/deps/bedrock2`, L2/L3 comprises) passe sur le prototype : 51 théorèmes, 6 contre-épreuves refusées.

## 2. Ce que B oblige à refaire

Fichiers qui contiennent les mots ou les instructions du consommateur (`git grep`) :

| fichier | changement |
|---|---|
| `proofs/priv/KernelProgs.v` | `cons_prog` (`Lui`+`Addi` → `Auipc`+`Addi`), `cons_words` (2 mots) ; `cons_encodes` |
| `proofs/priv/KernelUCons.v` | `cphase_after_recv` : le calcul de `x11 = 268509196` (lignes 120) passe par `pc + imm` |
| `proofs/priv/KernelAbi.v` | `cons_*` : à rejouer, sans changement attendu (31 instructions, même `Wr`/`Rd`) |
| `proofs/priv/KernelUProd.v`, `KernelUSysR.v` | citent `cons_*` : à rejouer |
| `proofs/kernel/KImageWords.v`, `KImageHex.v`, `KImageHex2.v` | mots de l'image : régénérés par `scripts/hex-to-coq.py` |
| `proofs/kernel/KChain2.v`, `KChain8.v`, `KImageEx.v`, `KImageLayout.v`, `KImageMem.v` | citent `cons_*` : à rejouer |
| tous les `KHw*`, `KFinal*`, `KLive`, `KOut`, `KReset` qui importent `KImageWords`/`KImageHex*` | recompilation |
| `scripts/check-progs.sh`, `check-image.py`, `validate-user.sh`, `demo.sh`, `build-user.sh` | mots attendus ; `-fno-pie` |
| `scripts/lab-securite.sh`, `lab/traces/*` (`lab-refresh.sh`) | traces et images du Lab |
| `docs/j6-programmes-utilisateur`, `c4-isolation-memoire`, `tcb-journal` (FR+EN) | mots cités |

Coût estimé : 1 jour. Modifications à la main de `KernelProgs` et `KernelUCons` : 2 à 3 h. `kernel-build.sh` complet : environ 1 h par essai, 2 à 3 essais. Régénération du Lab, des images et des docs : 2 h.

## 3. Ce que T8 gagne, ce qu'il garde

Sous B :
- l'adresse du port n'est plus un littéral dans `Pluiw`/`Paddiw` mais un symbole, dont T8Link vérifie que `auipc`+`addi` donnent l'adresse de la table des symboles ; le littéral est déjà contrôlé par l'égalité des octets sous A ;
- `Psw` écrit à travers un `Vptr` : `sim_sw` (`T8Mem.v`) s'applique, au lieu d'une adresse `Vint`.

Sous B, inchangé :
- le bloc de `out_port` est volatile, donc de permission `Nonempty` (`perm_globvar`, `Globalenvs.v`) : `Mem.storev` échoue et `exec_store` reste bloqué. La relation de `sim_sw` ne peut pas s'établir sur ce bloc sans lui donner une permission d'écriture que CompCert n'a pas. démontré dans `proofs/compcert-bridge/T8Volatile.v` (`volatile_exec_store_stuck` : tout `exec_store` à travers un pointeur vers une variable volatile de la mémoire initiale est `Stuck` ; contraste `nonvolatile_writable`), sans axiome hors CompCert ;
- l'événement volatile n'existe qu'avant `Asmexpand` ; T8 lit l'Asm après, où le `sw` est ordinaire. Le théorème de CompCert ne se transporte donc pas jusqu'à l'instruction.

Sous A, T8 garde : tout `main` du consommateur sauf cette instruction est couvert comme aujourd'hui ; l'instruction est vérifiée par ses octets.

## 4. Recommandation

**A.** B coûte environ un jour et trois heures de calcul pour ne rien ajouter à la force du théorème (l'adresse est déjà contrôlée, l'écriture reste hors de la sémantique `Asm.v`), et ajoute un drapeau de compilation et une dépendance au choix d'impression de CompCert. Couvrir l'écriture par la sémantique d'événements de CompCert demanderait de lire l'Asm avant `Asmexpand` (le `Pbuiltin EF_vstore`), soit un chantier de plusieurs jours, plutôt qu'un déplacement du port. Décision au propriétaire du projet.
