# J6 — Programmes utilisateur compilés par CompCert (2026-10-20)

## Fait : chaîne de compilation

- **CompCert** : révision épinglée (`env/versions.env`), cible `rv32-linux`, construite par `scripts/setup-compcert.sh` (≈ 25 min). Trois pièges : `menhir` doit être installé (ajouté au switch opam du projet, sans mise à jour d'autre paquet) ; il n'y a pas de cross-compilateur `rv32` sous la main, on utilise `riscv64-unknown-elf-gcc` qui exige `-march=rv32…` avec `-mabi=ilp32d` (d'où un `sed` sur `configure`, appliqué par le script) ; `ccomp --version` annonce **3.17** alors que le tag épinglé s'appelle `v3.18` (le fichier `VERSION` du dépôt n'a pas été relevé : c'est bien le code du tag).
- **Programmes** (`sw/user/`) : `producer.c` (envoie les caractères d'un message sur l'endpoint 0, un par tour) et `consumer.c` (reçoit sur l'endpoint 0 et écrit sur l'UART). Compilés par `ccomp -O1 -S`, assemblés (`as -march=rv32im -mabi=ilp32`) et liés (`ld`, un script par partition) par `scripts/build-user.sh` : 228 et 160 octets.
- **Contrôle** : le script échoue si le désassemblage contient une instruction flottante (le processeur n'a pas F/D ; CompCert n'en émet que pour du code `float`/`double`). Les objets sont assemblés en `ilp32` (entiers seulement), ce qui évite la divergence ILP32D du `ccomp`.

## Convention d'appel système (interface noyau ↔ utilisateur)

| | Registre | Rôle |
|---|---|---|
| numéro | `a7` | 1 = `send`, 2 = `recv`, tout autre = rien (`yield`) |
| endpoint | `a0` | indice dans les tables du noyau |
| valeur | `a1` | `send` : le message ; `recv` : le message reçu |

Correspond mot pour mot au noyau prouvé (`syscall` : `a7` = indice 17, `a0` = 10, `a1` = 11 du bloc de contexte). Les stubs `sys.s` : `sys_send(e, v)`, `sys_recv(e)` (charge `a1` de la sentinelle `0xFFFFFFFF` avant l'`ecall`, puisqu'une file vide laisse `a1` inchangé), `sys_yield()`. Les arguments C (`a0`, `a1`) sont déjà aux bons registres, donc les stubs ne font que `li a7,n ; ecall`.

**T9 (équivalence des conventions d'appel), état.** Les contextes sauvegardent `x1, x3..x31` (`trap_entry`), donc tous les registres entiers callee-saved de CompCert (`s0`–`s11`) et le `ra` survivent aux traps ; `sp` est sauvé à `ctx+8`. Les flottants ne sont pas sauvés : vérifié par le contrôle ci-dessus qu'aucun n'est utilisé. Le passage des entiers (`a0`–`a7`) et le retour (`a0`) sont ceux de l'ABI RISC-V standard partagée par ILP32 et ILP32D. Reste à relire, sur un programme avec plus de 8 arguments ou des structures, ce que CompCert fait (hors des programmes de démo).

## Plan mémoire provisoire

RAM à partir de `0x0` (comme `verif/arch-test/link_hw.ld`) ; partitions de 16 Kio : producteur `0x4000–0x8000`, consommateur `0x8000–0xC000`, pile au sommet de chaque partition. L'adresse de l'UART (`0x10013000`) est **provisoire** (valeur FE310) et doit être confirmée avec le matériel/le contrôleur UART du système. Les entrées PMP qui confinent chaque processus à sa partition (et donnent l'UART au consommateur) sont à écrire dans l'initialisation du noyau.


## Fait : validateur de traduction (2026-10-20)

`proofs/user/Validate.v` (lancé par `scripts/validate-user.sh`, données produites par `scripts/mk-validate-data.py`) : pour chaque objet (`crt0.s`, le `.s` de CompCert du programme, `sys.s`) il lit le flot d'étiquettes et d'instructions du `.s`, le traduit avec un mini-assembleur écrit en Coq (instructions entières RV32IM, pseudo-instructions `mv li j call tail lla la ret nop not neg seqz snez beqz bnez jr ecall`), calcule la disposition réelle en lisant l'image (un `call` peut être relaxé en un `jal`), puis vérifie, pour **chaque instruction attendue, que le mot de l'image binaire finale se décode, avec `decode RV32IM` de riscv-coq, en exactement cette instruction** (égalité décidable `Instruction_eq_dec`). Tout mnémonique non reconnu, étiquette inconnue ou mot différent fait échouer le contrôle. Le résultat est un théorème Coq par objet (`vm_compute; reflexivity`), `producer`/`consumer` : les trois objets de chacun sont validés. Contrôle de non-trivialité automatique : un octet d'instruction modifié (ou un `call` détourné) est refusé à l'adresse exacte (`Some (16428, "addi")`, `Some (16452, "call")`).

Pièges rencontrés : `(_ :: _ as r)` se lit `_ :: (_ as r)` en Coq (il faut `((_ :: _) as r)`), `length` est masqué par `String.length` sous `string_scope` (écrire `List.length`), les étiquettes numériques `1:`/`1b` ne sont pas gérées (`crt0.s` utilise un nom).

**Ce que cela établit et ce que cela n'établit pas.** Établi : le binaire final contient, aux adresses de la disposition réelle, exactement les instructions que l'assembleur de CompCert a imprimées (modulo les pseudo-instructions listées), avec les bons décalages de branches et d'appels et les bonnes adresses de symboles ; l'assembleur et l'éditeur de liens GNU n'ont donc pas introduit d'écart sur ces instructions (T7, partie « assembleur/éditeur de liens »). Non établi : (1) l'impression du `.s` par CompCert reflète bien son AST `Asm` (T7, partie « impression », et J7 : pont `Asm` ↔ riscv-coq) ; (2) le tokeniseur Python et le mini-assembleur sont de confiance (leurs erreurs feraient échouer le contrôle plutôt que passer, sauf compensation avec une erreur symétrique de GNU `as`, improbable mais non exclue) ; (3) les données (`.rodata`, par exemple `msg`) ne sont pas comparées ; (4) il n'y a pas de contrôle de couverture (octets du binaire qui ne correspondent à aucune instruction listée) ; (5) la table des symboles vient de `nm`, mais chaque symbole de fonction est recoupé : le code à son adresse est validé par l'objet qui le définit et les appels vers lui sont validés par rapport à cette adresse.

## Reste à faire pour clore J6

1. ~~Validateur de traduction~~ : fait, voir ci-dessus (reste à étendre aux données et à la couverture).
2. ~~Image du système~~ : faite, voir ci-dessus.
3. ~~Démo en simulation~~ : faite, voir ci-dessus.

## Fait : image du système et démo en simulation (2026-10-20)

`scripts/demo.sh` assemble une image mémoire et l'exécute sur le RTL régénéré (Verilator, Kami A4.2, `IADDR=12`, Verilog produit par `scripts/regen-verilog.sh` dans un clone neuf) : **le producteur et le consommateur, compilés par CompCert, tournent en mode utilisateur sous PMP et échangent le message « Hello from CompCert » caractère par caractère à travers le noyau compilé par bedrock2 ; le consommateur l'écrit sur le port de sortie, que le banc affiche** (3 000 000 de cycles : 742 caractères = 37 lignes complètes + « He », aucun caractère perdu ni altéré).

**Plan mémoire (RAM de 32 Kio, `system.v`).**

| Adresse | Contenu | Origine |
|---|---|---|
| `0x0000` | initialisation en mode M (`sw/boot/boot.s`) | assembleur, **non prouvé** |
| `0x0100` | `trap_entry` (42 mots, `mtvec`) | Coq : `entry_prog`, `trap_entry_correct` |
| `0x01A8` | `trap_exit` (37 mots) | Coq : `exit_prog_a0`, `trap_exit_a0_correct` |
| `0x0240` | tremplin : huit `lw a0..a7` depuis `sp` puis `j kernel_trap` | Coq (encodé) mais **non prouvé** |
| `0x0280` | noyau compilé, 295 mots, `kernel_trap` à `0x05D0` | `compiler_correct_wp`, `kernel_roundtrip` |
| `0x0800` | `{cur = 0, np = 2}` ; `0x0840` contextes (2 × 144 o) ; `0x0A00` files (2 × 5 mots) ; `0x0A40/50/60` tables `dom`, `src`, `dst` | données initiales de `scripts/mk-image.py` |
| `0x1000–0x1800` | pile du noyau (`stack_lo`/`stack_hi`) ; `0x1800` : les 8 arguments de `kernel_trap` | idem |
| `0x2000` / `0x3000` | producteur / consommateur (4 Kio chacun, pile au sommet) | CompCert + validateur |
| `0x1001200c` | port de sortie (registre LED du système) | MMIO du banc ; octet 23:16 du mot écrit |

**Comment les arguments arrivent au noyau.** `kernel_trap` a huit arguments (a0–a7) mais, à la sortie de `trap_entry`, a0–a7 contiennent encore les registres de l'utilisateur. Le tremplin les remplace par huit mots rangés au sommet de la pile du noyau (`sp` = la pile du noyau juste après `lw sp, 140(sp)`), puis saute (`jal x0`) à `kernel_trap` en gardant `ra` = début de `trap_exit`. C'est ce qui fait que `a0` à la sortie est le contexte du processus suivant, consommé par `trap_exit` (voir `exit_prog_a0`).

**PMP** (modes OFF/TOR seulement, `boot.s`) : entrée 0 `[0, 0x2000)` interdit, entrée 1 `[0x2000, 0x4000)` RWX, entrée 2 `[0x4000, 0x10012000)` interdit, entrée 3 `[0x10012000, 0x10013000)` RW. Le mode U ne voit donc ni le noyau ni ses données ; le mode M n'est pas concerné (pas de verrou).

**Ce que la démo ne montre pas / limites (à ne pas confondre avec les théorèmes).**
1. `boot.s` n’est pas prouvé (le tremplin est prouvé : `tramp_correct`, et enchaîné au noyau et à la sortie par `tramp_kernel_exit`, voir la section suivante). L'image et le placement des données ne sont pas formellement reliés aux hypothèses de `kernel_roundtrip` (`machine_ok`, `Rexec`, mémoire de `kernel_trap`) : c'est vérifié par l'exécution, pas par un théorème.
2. La PMP n'est pas reconfigurée à chaque changement de processus (le noyau prouvé n'écrit pas les CSR PMP) : **les deux processus ne sont pas isolés l'un de l'autre en mémoire**, seulement du noyau. L'isolation prouvée (`KIso`) porte sur les états locaux et les files, sous l'hypothèse de modélisation `CUser`. La vérification PMP des *fetchs* n'existe pas (décision E1 de A4.2).
3. Le noyau traite toute trap comme un appel système décodé depuis `a7/a0/a1` (il ne lit pas `mcause`) : une faute PMP est donc « sautée » (`mepc` + 4) et peut être interprétée comme un appel avec les registres du moment. C'est cohérent avec le modèle prouvé mais n'est pas une politique de faute.
4. Ordonnancement coopératif (`yield` = `ecall` inconnu) ; pas d'interruption de timer dans la démo ; le « port de sortie » est le registre LED du système de démonstration, pas un UART.
5. Le Verilog simulé est celui de la génération `regen-verilog.sh` (bsc) : l'écart T3 (imprimeur Bluespec, bsc) de `docs/tcb.md` s'applique.

## Tremplin d'arguments, oubli de la trace de fuite et chaîne tremplin → noyau → sortie (2026-10-20)

**Tremplin** (`proofs/priv/KernelTramp.v`, axiome `functional_extensionality_dep` seulement) : `tramp_correct`. Le tremplin (`tramp_prog` : huit `lw a0..a7, 4i(sp)` puis `jal x0`) est une suite `Trip 9` : si `sp = ksp`, si les huit mots à `ksp + 4i` sont lisibles et si le code est en mémoire, exécutable et à cible alignée, on arrive à la cible avec `a0..a7` = les mots chargés (à `map.get` près : `Some`), `sp` et tous les autres registres, la mémoire, les `xaddrs` et les CSR inchangés (donc `ra` = adresse de `trap_exit`). `Trip_loads` (`KernelLoads.v`) exporte pour cela deux clauses de plus (égalité des `map.get` hors des registres chargés, valeur `Some` des registres chargés).

**Obstacle et sa levée.** `compiler_correct` exige `getTrace = Some _` (trace de fuite suivie). Or `leakage_of_instr` renvoie `None` pour toute instruction CSR et `withLeakageEvent None` met la trace à `None` : après `trap_entry` la trace est perdue. `proofs/priv/KernelForget.v` (axiome `functional_extensionality_dep` seulement) montre que l'exécution de la plateforme de base ne dépend pas de la trace : `runsTo_forget` — si `runsTo m P` alors `runsTo (forget m) (fun m' => exists m0, P m0 /\ m' = forget m0)` (simulation « égales hors trace » par récurrence sur le monade libre de `interp_action`, puis sur `runsTo`).

**Chaîne** (`proofs/kernel/KChain.v`, axiomes `propositional_extensionality` et `functional_extensionality_dep`) :
- `kernel_trap_compiled_nt` : `kernel_trap_compiled` sans hypothèse sur la trace de départ (cas `Some` : tel quel ; cas `None` : on fabrique le jumeau `settr m (Some [])`, on applique le théorème, puis `runsTo_forget`) ; postcondition `KPostM` (sans trace, sans registres de départ) ;
- `exit_ready_K` : `KPostM` donne les hypothèses de `trap_exit_a0_correct` (le code de sortie est dans `Rexec`, les mots du contexte suivant sont lisibles) ;
- **`tramp_kernel_exit`** : depuis une machine `b0` arrivée au tremplin (pc au tremplin, `machine_ok` avec `Rdata ⊇` les huit arguments rangés à `stack_hi`, `Rexec` = tremplin + `trap_exit`), si toute exécution est sûre jusqu'au mode non-Machine, alors il existe la machine `b1` à l'entrée du noyau telle que toute exécution depuis `b1` atteint une sortie du noyau vérifiant `KPostM` (dont l'accord `agree_abs` avec `AbsKernel.step`) puis, 37 pas plus tard, l'état de sortie `ExitFinalA`, d'où la suite reste sûre.

**Reste.** (1) Le raccord `trap_entry` → tremplin : `trap_entry_correct` donne l'état d'arrivée en `Unch` (mots éloignés inchangés), pas en logique de séparation ; la mémoire après l'entrée (les 36 mots du contexte contenant les registres sauvés) doit être exprimée comme une instance de `KArrs` et le `machine_ok` d'arrivée au tremplin reste donc une **hypothèse** de `tramp_kernel_exit`. (2) Le raccord matériel → `trap_entry` (la trap de l'utilisateur) est `T-priv`. (3) Le placement de l'image (adresses de `scripts/mk-image.py`) n'est pas relié formellement aux hypothèses : il est vérifié par la simulation.

### Le cycle complet d'une trap : `trap_cycle` (2026-10-20)

`proofs/kernel/KChain2.v` : **`trap_cycle`** (axiomes `propositional_extensionality`, `functional_extensionality_dep`) enchaîne `trap_entry_correct`, `tramp_correct`, `kernel_trap_compiled_nt` (trace oubliée) et `trap_exit_a0_correct`. Depuis la machine arrivée au vecteur de trap en mode M (pc = `entry`), avec `machine_ok` du compilateur (code du noyau, pile, arguments rangés à `stack_hi`, code d'entrée dans `Rdata`, tremplin et sortie dans `Rexec`) et la mémoire du noyau satisfaisant la précondition de `kernel_trap_ok`, si toute exécution est sûre jusqu'au mode non-Machine, alors il existe la machine `b1` à l'entrée du noyau telle que toute exécution atteint un état de sortie du noyau vérifiant la postcondition `KPostM` (l'état abstrait obtenu est `AbsKernel.step` appliqué à l'action décodée **depuis les registres sauvés par `trap_entry`**, tableau `entry_ctxs`), puis l'état de sortie `ExitFinalA`, d'où la suite reste sûre.

Pièces ajoutées pour y arriver : `trap_entry_correct` expose la mémoire (`stw`/`saves_mem`), les `xaddrs` (`saves_xa`) et les registres (`map.get`) d'arrivée de manière explicite ; `KStore.v` (0 axiome : `stw_scalar`, `stw_array`, `saves_array`, `entry_mem_array`, `length_entry_ctxs`) traduit les écritures du contexte en logique de séparation ; `KDom.v` (0 axiome) montre que ces écritures conservent le domaine de la mémoire (donc `valid_machine`) et que `invalidateWrittenXAddrs` ne retire que les octets écrits.

**Hypothèses de `trap_cycle`** (toutes sur l'état de départ et la disposition, aucune sur le calcul) : le noyau est stoppé par la sûreté globale `RT … PostU` ; le bloc de contexte de 144 octets du processus courant est disjoint de l'empreinte de tout le code exécutable ; le mot `ksp` du contexte est `stack_hi` ; `mscratch` = adresse du contexte (convention K2) ; alignements des adresses du tremplin, du noyau et de la sortie ; PMP permissive en mode M. L'entrée de la trap depuis le mode utilisateur (matériel : T-priv) et le placement réel de l'image (`scripts/mk-image.py`) ne sont pas reliés formellement à ces hypothèses ; ils sont vérifiés par la simulation.

**Correction de l'énoncé (2026-10-20, avec `user_trap_cycle`).** La première version exigeait `sp = stack_hi` dans le `machine_ok` de la machine d'arrivée (clause du `LowerPipeline.machine_ok` d'origine) : or à l'arrivée d'un `ecall`, `sp` est celui du programme utilisateur et c'est `trap_entry` qui installe la pile du noyau. La clause n'était jamais utilisée par la preuve (la pile du noyau est établie plus loin à partir de `ksp`) ; l'énoncé utilise maintenant `machine_ok_in` (le même `machine_ok` sans la clause `sp`). Sans ce correctif, `trap_cycle` ne s'appliquait à aucun programme utilisateur dont la pile n'est pas celle du noyau.

### De l'`ecall` utilisateur au noyau : `user_trap_cycle` (2026-10-20)

`proofs/priv/KernelUser.v` (`step_ecall_user` : seul axiome `functional_extensionality_dep`, hérité de `run1_priv` ; `hw_ok_trap_user` et `psem_ecall_user` : aucun axiome) : **`step_ecall_user`** — pour une machine en **mode U** dont l'instruction à `pc` est un `ecall` (fetch autorisé : `isXAddr4`, `load_Z`, `decode`), si le calcul est sûr jusqu'à une postcondition `post` (la même pour la fin normale et pour le trap, comme `run1_priv`), alors `post` est vraie de l'état `trapped h m mc le` : mode M, `pc` = base de `mtvec` (`trap_target h`), `nextPc` = `pc + 4`, registres, mémoire et `xaddrs` **inchangés**, CSR = `trap_hw h User pc 8` (`mepc` = pc, `mcause` = 8, `mtval` = 0, `MPIE` = 0, `MPP` = U ; `mscratch`, `mtvec`, PMP conservés). `hw_ok_trap_user` montre que ces CSR restent valides.

`proofs/kernel/KChain3.v` : **`user_trap_cycle`** (axiomes `propositional_extensionality`, `functional_extensionality_dep`) compose `step_ecall_user` avec `trap_cycle`. Énoncé : depuis une machine `m` en mode U sur un `ecall`, sûre jusqu'au retour en mode utilisateur (`RT … PostU` au sens de la plateforme privilégiée, après le trap), avec les mêmes hypothèses de disposition que `trap_cycle` — mais portées par la machine **d'avant** le trap (`machine_inv` : mémoire découpée en code du noyau, pile, données, code exécutable ; registres initialisés ; `xaddrs` hors MMIO ; `machine_inv_in` les transporte à l'état d'arrivée) — il existe la machine `b1` à l'entrée du noyau telle que toute exécution depuis `b1` atteint la sortie du noyau (`KPostM` : l'état abstrait est `AbsKernel.step` appliqué à l'action décodée depuis **les registres de l'utilisateur**) puis l'état `ExitFinalA` (registres du processus suivant rechargés, `mret` vers le mode utilisateur).

**Ce que cela ferme** : le raccord matériel → `trap_entry` (cause 8 depuis le mode U, registres conservés, `mepc`/`mcause` écrits) n'est plus une hypothèse hors preuve ; il découle du modèle de la plateforme privilégiée, lui-même raffiné par le processeur Kami (T-priv).

**Ce qui reste hors preuve** (consigné dans `docs/tcb.md`) : (1) **l'invariant `machine_inv` doit être maintenu pendant l'exécution du programme utilisateur** — c'est l'hypothèse de modèle `CUser` de `KIso` : il faut montrer que, entre deux traps, un programme confiné par la PMP ne modifie que sa propre mémoire et ses registres, donc laisse le noyau, les contextes et le code exécutable intacts (induction sur les exécutions en mode U) ; (2) la sûreté globale `RT … PostU` est une hypothèse (pas de trap imprévu, pas de faute PMP du noyau) ; (3) le placement de l'image (`scripts/mk-image.py`) et `boot.s` ne sont pas reliés à `trap_cycle`.
