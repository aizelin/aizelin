# T9 — la convention d'appel entre les programmes CompCert et le noyau (2026-11-08)

**Français** · [English](t9-abi.en.md)

T9 (`docs/tcb.md`) : « équivalence des conventions d'appel (ABI ILP32D de CompCert contre ce que le noyau suppose) ». Ce document dit ce que T9 recouvre exactement, ce qui est établi, par quoi, et ce qui reste. Cadrage fait le 2026-11-08 (lecture du dépôt et de CompCert, sondes rejouables, relecture indépendante des plans) puis réalisé le même jour.

## 1. De quoi parle T9

Les deux programmes utilisateur (`sw/user/producer.c`, `consumer.c`) sont compilés par CompCert, qui suppose une convention d'appel : arguments entiers dans `a0`–`a7` puis sur la pile, résultat dans `a0`, `sp` et les registres `s0`–`s11` conservés par tout appel, y compris un appel externe. Ces programmes n'appellent le noyau que par trois fonctions écrites à la main en assembleur (`sw/user/sys.s` : `sys_send`, `sys_recv`, `sys_yield`) qui font un `ecall` : numéro dans `a7`, endpoint dans `a0`, valeur dans `a1`. Le noyau (compilé par bedrock2, avec sa propre convention) n'est jamais appelé comme une fonction par l'utilisateur : seule la frontière `ecall` est en jeu, et la convention de bedrock2 ne la traverse pas.

**T9 n'est l'hypothèse d'aucun théorème.** `hw_system` repose sur les octets des deux binaires, et `UT` est prouvé sur les mots machine décodés, sans la sémantique de CompCert. T9 ne conditionne que le lien entre le C et le binaire, qui passe par la sémantique de CompCert et n'est donc pas séparable de T8.

| Écart | Ce que c'est | Où |
|---|---|---|
| T7 | la chaîne d'outils non vérifiée entre le théorème de CompCert et les octets : `Asmexpand.ml` (cadres de pile, copies d'agrégats), l'impression de l'assembleur (`TargetPrinter.ml`), GNU `as` et `ld` | contrôlée pour `as` et `ld` seulement (`Validate.v`, `check-progs.sh`, `KImageHex`) ; `TargetPrinter.ml` et `Asmexpand.ml` non vérifiés |
| T8 | la sémantique `Asm` de CompCert n'est pas reliée à riscv-coq : mémoire à blocs contre RAM plate, instance de `external_functions_sem`, événements, registres flottants, écriture MMIO par cast entier vers pointeur | périmètre « binaire des deux programmes » (J7) |
| **T9** | le contrat d'interface à la frontière d'appel externe, côté registres (la pile est celle du processus, voir §3) | ce document |

Règle pratique : un énoncé qui cite `Asm.v`, `external_functions_sem` ou `Mem` est T8 ; un énoncé sur `sys.s`, `crt0.s` ou les mots de `prod_prog`/`cons_prog` est T9 ; un énoncé sur `as`, `ld`, `Asmexpand` ou `TargetPrinter` est T7.

## 2. Ce qui est établi

| Exigence de CompCert | Ce qui l'établit | Nature |
|---|---|---|
| Arguments dans `a0`, `a1`…, résultat dans `a0` | `AbiCompCert.compcert_arguments` : `loc_arguments`/`loc_result` de CompCert pour les trois signatures valent `[a0; a1]`, `[a0]`, `[]` et `a0` ; `result_register_a0` : seul `sys_recv` écrit `a0` | Coq (dépend de `Archi.ptr64`, `Parameter` de CompCert, `false` pour rv32-linux) |
| `sp` et `s0`–`s11` conservés par l'appel | côté code utilisateur : `AbiCompCert.stubs_avoid_preserved` (les trois appels n'écrivent ni `sp` ni aucun registre que `is_callee_save` de CompCert déclare sauvegardé ; la liste est CALCULÉE depuis CompCert, `callee_saved_is_compcert`) ; le modèle d'appel externe de CompCert lui-même est vérifié : `undef_keeps_sp_and_saved` (son `undef_caller_save_regs` garde `sp` et ces registres), `undef_destroys_stub_registers` (il rend indéfinis `x1`, `x3`, `x4`, `x10`, `x11`, `x17`, `x31`), `preg_of_names` (`Rn` est `IR Xn`) ; côté noyau : `trap_entry_correct`, `trap_exit_correct`, `Kernel.ctxs_trap` (le stub sauve et restaure `x1`, `x3..x31` et `sp` ; seuls `a1` et le `pc` rangé changent) | Coq (les énoncés qui nomment `Asm` ou `loc_arguments` dépendent de `Archi.ptr64`, `Parameter` de CompCert) |
| Registres écrits = registres détruits par l'appel | `AbiCompCert.stubs_write_destroyed` : tout ce que les appels écrivent (`a0`, `a1`, `a7`) est dans `destroyed_at_call` | Coq |
| Retour `PC <- RA` | chaque appel se termine par `ret` (`KernelAbi.stubs_end_in_ret`) et n'écrit pas `ra` (`stubs_keep_saved`) | Coq, sans axiome |
| Aucun accès mémoire par les appels | `KernelAbi.stubs_no_mem` ; l'isolation mémoire des processus par le noyau est C4 (`KHwIso`) | Coq, sans axiome |
| Empreinte du code | `KernelAbi.stubs_write_only`, `prod_abi`, `cons_abi`, `abi_contract` : les stubs sont épinglés par leur contenu exact ; ils n'écrivent que `a0`, `a1`, `a7` ; `gp`/`tp` jamais lus ni écrits ; `sp` écrit seulement par `crt0` et le prologue de `main` ; producteur : seul `s0` parmi les sauvegardés, consommateur : aucun ; `main` sans `jalr` | Coq, sans axiome |
| Indépendance vis-à-vis des autres registres | `KernelUSys.user_UT` : vrai pour tout contenu des registres autres que `ra` et `s0` | Coq (existant) |
| Aucune instruction flottante | `KernelAbi` : toute instruction hors du fragment de 11 formes fait échouer le contrôle ; `decode RV32IM` rend « invalide » pour un mot F/D (`DecodeValid.v`) ; `build-user.sh` : `-fno-fpu` et gardes par mnémonique ET par encodage | Coq + contrôle de build |
| Même code en `ilp32` et `ilp32d` | `scripts/check-abi-ident.sh` : `producer.bin` et `consumer.bin` identiques ; et `-fno-fpu` ne change pas l'assembleur de CompCert | contrôle rejouable |
| Plus de 8 arguments, `long long`, structures | `scripts/t9-sondes.sh` : dix arguments entiers (les 9e et 10e, de valeurs 9 et 10, rangés en `0(sp)` et `4(sp)`) et `long long` comme gcc `-mabi=ilp32` ; structures par valeur refusées par CompCert (avec `-fstruct-passing` il les passe par pointeur, ce que sa source marque « Wrong » : `cparser/Machine.ml`, cible `rv32`) | observations sur CompCert 3.17, pas des preuves |

Le chemin de preuve est donc : octets du binaire → `prod_words` (`scripts/check-progs.sh`) → `prod_prog` (`prod_encodes`, Coq) → empreinte (`KernelAbi`) → comparaison avec CompCert (`AbiCompCert`).

## 3. Ce qui n'est pas établi

- **La moitié CompCert est T8.** Fermer T9 « au sens CompCert » demande d'instancier `Events.external_functions_sem` pour les trois appels, de relier le contrat `exec_step_external` à la pile `ecall` plus noyau, et de rapprocher le modèle mémoire à blocs de la RAM plate : plusieurs mois, voir `docs/silicium-logiciel.md`.
- **L'empreinte est syntaxique.** `rw` lit le registre de destination dans les champs de chaque instruction (onze formes) ; c'est une transcription de la sémantique d'exécution, recoupée par les lemmes `KernelUT.UT_*` (état suivant `setReg rd v regs`), pas démontrée contre `Execute.execute` en général. `Ecall` y est donné comme le contrat du noyau (il lit `a7`, `a0`, `a1` et écrit `a1`), hypothèse prise à `Kernel.ctxs_trap` et non propriété démontrée ici.
- **`main` ne revient jamais** pour ces deux binaires : la restauration des registres sauvegardés par l'appelé n'est pas établie, elle est vide. Le contrat est « les appels système ne modifient ni `sp` ni `s0`–`s11` » ; `main` du producteur modifie `s0` mais ne revient jamais.
- **La conservation de `sp` à travers un `ecall` complet** (processus p, puis l'autre processus, puis reprise de p) n'a pas d'énoncé dédié (pour `ra` et `s0`, la composition sur un tour existe : `KChain8.CtxAll`, nécessaire à `user_UT`) : les pièces existent (`trap_entry_correct`, `trap_exit_correct`, `ctxs_trap`) mais leur composition sur un tour n'est pas un théorème nommé. Estimée à 6–14 jours (elle rouvrirait `KChain6`/`8`/`9`, un `kernel-build` d'environ 1 h 05 par essai), elle ne change aucun théorème : non faite.
- **Le lien avec les registres d'arguments du noyau est par numéro** : `Kernel.decode` lit `a7`, `a0`, `a1` (indices 17, 10, 11), CompCert donne `R10`, `R11` ; aucun énoncé unique ne relie les deux, et les signatures de `AbiCompCert` sont transcrites de `syscall.h`.
- **La pile n'est pas établie** : les appels n'accèdent pas à la mémoire (`stubs_no_mem`), la pile de `main` est dans la partition du processus (isolation C4), mais ses cadres relèvent de CompCert (`Asmexpand.ml`, T7 et T8).
- **Chaque nouveau programme demande son contrôle** : aucune ABI générale n'est prouvée.
- La version annoncée par `ccomp` est 3.17 alors que `setup-compcert.sh` épingle le tag v3.18. L'assembleur, l'éditeur de liens et `Asmexpand.ml` sont T7. La licence de CompCert reste non commerciale dans sa version libre.

## 4. Rejouer

```bash
scripts/build-user.sh            # CompCert -fno-fpu, gardes F/D, gp/tp, fanions ELF
scripts/test-guards-fp.sh        # auto-test des gardes, sans CompCert (aussi dans la CI légère)
scripts/check-abi-ident.sh       # mêmes binaires en ilp32 et ilp32d, même assembleur avec -fno-fpu
scripts/t9-sondes.sh             # observations de CompCert contre gcc ilp32
scripts/check-progs.sh           # mots Coq = binaire
scripts/abi-compcert.sh          # AbiCompCert.v contre les définitions de CompCert
```

`KernelAbi.v` est compilé avec `proofs/priv` par `scripts/j0-build.sh` (liste de `scripts/mk-priv-bridge.sh`) ; ses axiomes sont relevés par `scripts/kernel-build.sh`.
