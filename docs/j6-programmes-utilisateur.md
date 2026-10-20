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
2. **Image du système** : binaire du noyau (`instrs_kernel`, `entry_prog`, `exit_prog_a0` extraits de Coq), initialisation (contextes, `mtvec`, `mscratch`, PMP, `mstatus`), concaténés avec les partitions utilisateur.
3. **Démo** en simulation (Verilator sur le RTL) : les deux processus échangent des caractères, l'UART affiche le message.
