# T8 — de l'Asm de CompCert à riscv-coq : cadrage et premier palier (2026-11-10)

**Français** · [English](t8-compcert-riscv-coq-cadrage.en.md)

T8 ([tcb.md](tcb.md)) : la sémantique de l'`Asm` RISC-V de CompCert n'est pas reliée à l'exécution du binaire par riscv-coq, que le théorème du dépôt utilise. Ce document dit ce qui sépare les deux, ce que les deux programmes utilisateur emploient réellement, ce qui est contrôlé depuis le 2026-11-10 (`scripts/t8-validate.sh`) et ce qui reste. Sources lues : `riscV/Asm.v`, `Asmexpand.ml`, `TargetPrinter.ml`, `AsmToJSON.ml` de CompCert (`~/compcert`, la commande annonce 3.17) ; `Spec/Decode.v` de riscv-coq. Voir aussi [t9-abi.md](t9-abi.md).

## 1. Ce que les deux programmes emploient

Tiré des `.s` produits par `ccomp -O1 -S -fno-fpu` (`sw/user/producer.c`, `consumer.c`), pas supposé. Une seule fonction chacun (`main`) :

| Forme `Asm` | Texte imprimé | Instructions réelles après `as`/`ld` | Producteur | Consommateur |
|---|---|---|---|---|
| `Pmv` | `mv` | `addi rd, rs, 0` | 1 | 1 |
| `Paddiw` | `addi` | `addi` | 5 | 4 |
| `Pslliw` | `slli` | `slli` | 0 | 1 |
| `Pluiw` | `lui` | `lui` | 0 | 1 |
| `Paddw` | `add` | `add` | 2 | 0 |
| `Plbu` (`Ofsimm`) | `lbu` | `lbu` | 2 | 0 |
| `Psw` (`Ofsimm`) | `sw` | `sw` | 3 | 3 |
| `Pbeqw` | `beq` | `beq`, déplacement résolu par `as` | 1 | 1 |
| `Pj_l` | `j .Lnnn` | `jal x0, déplacement` | 2 | 1 |
| `Pjal_s` | `call f@plt` | `jal ra, f` (l'éditeur de liens relâche le `@plt`) | 2 | 2 |
| `Ploadsymbol` | `lla rd, msg` | `auipc rd, hi` ; `addi rd, rd, lo` | 2 | 0 |
| `Plabel`, `Pcfi_adjust`, `Pcfi_rel_offset` | `.Lnnn:`, `.cfi_*` | aucune | oui | oui |

`Pallocframe` et `Pfreeframe` n'apparaissent pas dans le texte : `Asmexpand.ml` les a déjà remplacés (`mv x30, x2 ; addi x2, x2, -16 ; sw x30, 0(x2) ; sw x1, 4(x2)`…). Il n'y a ni `Pbuiltin`, ni appel indirect, ni instruction flottante, ni `Pcsel`, ni 64 bits. `sys.s` et `crt0.s` sont écrits à la main et ne passent pas par CompCert (leur empreinte est `KernelAbi`, T9).

## 2. Ce qui sépare les deux sémantiques

| Point | CompCert (`Asm.v`) | riscv-coq (`Execute`) |
|---|---|---|
| Mémoire | blocs et décalages (`Mem`), valeurs `Vint`/`Vptr`/`Vundef` | octets plats, mots de 32 bits |
| Registres | `regset : preg -> val` ; `Vundef` pour les temporaires d'une pseudo-instruction ; `X31`, `X30` réservés | 32 registres de mots |
| Compteur de programme | `PC` est une valeur (`Vptr` dans un bloc de code), `goto_label` cherche l'étiquette | mot ; `jal` ajoute un déplacement |
| Pseudo-instructions | exécutées d'un bloc (`Ploadsymbol` écrit `symbol_address`) | n'existent pas |
| Appels externes | `exec_step_external` via `Events.external_functions_sem` (paramètre, non instancié ici) | `ecall` : trappe du noyau |
| Écriture MMIO | cast entier vers pointeur, événement | écriture à une adresse d'E/S |
| Flottants | `Pfld`…, absents des programmes (`-fno-fpu`) | absents du processeur |
| `Pcfi_adjust` | non modélisé (`Stuck`/ignoré), n'existe que dans le texte | — |

Un lemme de simulation entre les deux demande donc une relation d'états qui place chaque bloc de CompCert dans la mémoire plate (le graphe de symboles de l'éditeur de liens), traite les pseudo-instructions comme des séquences, et instancie `external_functions_sem` pour l'`ecall`. C'est le travail restant (§5).

## 3. État de l'art (recherche faite le 2026-11-10)

- **CompCertELF** (Wang, Xu, Wilke, Shao, OOPSLA 2020) : assembleur et éditeur de liens vérifiés vers des objets ELF, **pour x86** ; pas RISC-V.
- **Assembleurs vérifiés pour CompCert**, cadre de génération pour les formats ELF (APLAS 2023) : appliqué à l'x86 et au RISC-V de CompCert, en améliorant CSLED pour le RISC. Je n'ai pas lu le code ni vérifié qu'il est publié ou intégré à CompCert ; il ne parle pas de riscv-coq.
- **Validation après édition de liens d'AbsInt** : l'option `-sdump` de `ccomp` existe (« save info for post-linking validation »), mais dans la construction amont `riscV/AsmToJSON.ml` est une fonction vide (23 lignes, aucun JSON produit, vérifié). Depuis le lot L4, `patches/compcert/0001-riscv-asmtojson.patch` (appliqué par `scripts/setup-compcert.sh`) la remplit, sur le modèle de `arm/AsmToJSON.ml` : `ccomp -sdump` écrit `<source>.json`, avec chaque `Asm.instruction` de l'`Asm.program` après `Asmexpand` (constructeur, registres, immédiats, étiquettes, symboles) et les variables globales. Les constructeurs hors du sous-ensemble entier RV32IM y sont notés `Unsupported`.
- Étude de la base de confiance de CompCert (arXiv 2201.10280) : l'assembleur et l'éditeur de liens GNU y sont hors preuve ; un éditeur de liens ELF général vérifié reste non résolu.
- Je n'ai trouvé aucun travail reliant l'`Asm` de CompCert à riscv-coq.

## 4. Premier palier réalisé : validation de traduction `Asm` → binaire

Voie (b) du cadrage, choisie parce qu'elle donne un énoncé complet sur les deux binaires réels sans la partie mémoire/événements.

Ce qui est établi (Rocq, `proofs/compcert-bridge/T8Validate.v`, fichiers engendrés `T8Producer.v`, `T8Consumer.v`) :

- pour `main` de chaque programme, les mots du binaire lié, décodés par `decode RV32IM`, sont **égaux, instruction par instruction et immédiats compris**, à l'expansion `expand` de la liste d'`Asm.instruction` que CompCert a émise (étiquettes locales et symboles `msg`, `sys_send`, `sys_recv`, `sys_yield` résolus avec la table de l'ELF ; `lla` = `auipc`+`addi` avec `hi + lo = cible − pc`) ;
- les octets de `msg` (`.rodata`) sont ceux du `.byte` de l'assembleur ;
- **contre-épreuve complète** : chacune des altérations d'un seul bit de chaque octet du code de `main` (et de chaque octet de `msg`) est refusée (`flips_rejected_sound` ; 8 × 88 + 8 × 21 cas pour le producteur, 8 × 56 pour le consommateur) ; en plus, quatre mutations au niveau du script (un bit du binaire, une constante du `.s`, un octet de donnée, un octet du consommateur) font échouer la compilation Rocq ;
- axiomes : `Print Assumptions` ne relève que `Archi.ptr64` (`Parameter` de CompCert, dans l'énoncé comme hypothèse `Archi.ptr64 = false`).

Rejouer : `scripts/t8-validate.sh [racine-bedrock2]` (construit les programmes, engendre, compile, relève les axiomes, joue les contre-épreuves ; environ 30 s une fois bedrock2 et CompCert construits).

### Simulation par instruction (`proofs/compcert-bridge/T8Sim.v`)

Pour neuf des onze formes (toutes sauf `lbu` et `sw`) : `Pmv`, `Paddiw`, `Paddw`, `Pluiw`, `Pslliw` (registres), puis `Pj_l`, `Pbeqw` (cas pris et non pris), `Pjal_s` et `Ploadsymbol` (compteur de programme : `lla` = deux cycles `auipc` puis `addi`), un pas de `Asm.exec_instr` sur des registres qui contiennent des `Vint` et l'exécution par riscv-coq de l'instruction que `expand` leur associe (`ExecuteI.execute`, le programme monadique du dépôt, interprété par `run` sur une machine réduite aux registres et au pc) donnent des registres en relation : le registre de CompCert qui contient `Vint n` correspond au mot `ZToReg (Int.unsigned n)`. Les lemmes `expand_*` montrent que ce sont les instructions que le validateur attend. Axiomes relevés : `Archi.ptr64`, `Asm.high_half`/`low_half` (Parameters de CompCert), axiomes classiques de la bibliothèque (`functional_extensionality_dep`, `classic`).

Le `PC` de CompCert est un pointeur `Vptr b o` ; la relation `srel` le relie au `pc` de riscv-coq (cycle : `npc := pc + 4`, `setPC` écrit `npc`, `pc := npc`) par une fonction d'adresses `addr` (bloc, index d'instruction → adresse plate) que les lemmes prennent en paramètre. Leurs hypothèses sur `addr` (une instruction de taille 1 avance de 4, `Ploadsymbol` de 8, l'adresse d'une étiquette est celle du saut, alignement sur 4) sont ce que `layout` de `T8Validate.v` calcule ; ce lien est démontré dans `T8Link.v` (ci-dessous). Les lemmes `expand_*` relient les instructions simulées à `expand`.

### Lien avec la disposition du code (`proofs/compcert-bridge/T8Link.v`)

`iaddr` donne l'adresse de l'instruction d'index `i` d'une fonction (4 octets par instruction réelle de l'expansion, 0 pour `Plabel` et `Pcfi_*`). `layout_label` démontre que les adresses d'étiquettes de `layout` sont celles de `iaddr` à la position que `label_pos` donne (celle que `goto_label` de CompCert utilise) ; `expand_code_at` que chaque instruction de `expand_code` est expansée à l'adresse `iaddr`. `sim_instr` rassemble le tout : pour toute instruction d'une fonction validée (`layout` et `expand_code` réussissent, adresses sur 32 bits alignées), dont la forme est parmi les neuf et les opérandes `Vint`, le pas de `Asm.exec_instr` et l'exécution de son expansion par riscv-coq (`steps`, un cycle par instruction réelle) donnent des états en relation `srel`. Le générateur démontre pour `main` de chaque programme que ces hypothèses tiennent (`*_link_hyps`). Hypothèses restantes de `sim_instr`, explicites dans `ops_ok` : les blocs de symboles sont placés comme la table des symboles de l'ELF (`addr bs 0 = a`, `addr bs z = a + z` pour les données) et les offsets de `lla` sont inférieurs à 2^31.

Constats sur le code réel, qui bornent ce que CompCert garantit :
- **Cadres de pile.** `Asm.v` exécute `Pallocframe`/`Pfreeframe` en allouant un bloc de mémoire ; le binaire contient leur expansion par `Asmexpand.ml` (`mv x30, x2 ; addi x2, x2, -16 ; sw x30, 0(x2)` plus `.cfi_adjust_cfa_offset`). `Pcfi_adjust` n'a pas de sémantique dans `exec_instr` (le cas est « non modélisé », donc bloqué) : le théorème de CompCert porte sur l'Asm avant cette expansion, qui est dans T7. Relier le binaire à cette garantie demande de simuler `Pallocframe` lui-même par ces quatre instructions, avec la relation bloc de pile ↔ plage de la RAM.
- **Écriture vers le port de sortie.** `consumer.c` écrit par `*(volatile unsigned *) 0x1001200c`. Dans `Asm.v`, `exec_store` appelle `Mem.storev` sur une adresse `Vint`, ce qui est `None` donc bloqué ; côté source, `volatile_store_sem` (`Events.v`) exige `Vptr b ofs`. CompCert ne donne donc aucun sens à cette écriture : pour cette instruction le théorème de CompCert n'apporte rien, seul le contrôle de l'octet (T8Validate) la couvre.

### Accès mémoire (`proofs/compcert-bridge/T8Mem.v`)

`Plbu` contre `Lbu`, `Psw` contre `Sw` (entier : `sim_sw` ; pointeur : `sim_sw_ptr`, les octets du mot sont alors des fragments de pointeur que CompCert ne relit jamais comme entiers) et `Pallocframe` contre `mv x30,x2 ; addi x2,x2,-sz ; sw x30,pos(x2)` (`sim_allocframe`) sont démontrés, pas encore intégrés à `sim_instr`. La mémoire plate d'octets de riscv-coq est rangée dans la fonction des registres, aux indices `MB + adresse` ; la relation `mrel` dit que tout octet que CompCert peut lire (`Mem.load Mint8unsigned`) est le même dans la mémoire plate à l'adresse `addr b o`. Pour `sw`, les quatre octets écrits sont ceux de `encode_val Mint32` (petit-boutiste, `Archi.big_endian = false`) et `mrel` est conservée pour tous les autres octets lisibles. Hypothèses explicites : `addr` est linéaire modulo 2^32 sur le bloc accédé, deux pointeurs valides distincts ont des adresses distinctes modulo 2^32 (séparation), le mot écrit ne dépasse pas 2^32. Les instructions `Lbu`/`Sw` passent par `translate` de riscv-coq, qui est l'identité dans l'instance par défaut utilisée ici (pas de MMU ni de PMP dans ce modèle réduit).

`sim_allocframe` relie le bloc alloué par `Mem.alloc` à la plage de la RAM sous l'ancien `sp` (hypothèse `addr stk 0 = addr sp_ancien − sz` modulo 2^32, plus linéarité et séparation sur la mémoire après allocation) ; `mrel` est conservée par l'allocation (le contenu du nouveau bloc n'est jamais lisible comme octet) et par l'écriture de l'ancien `sp`. C'est le niveau que le théorème de CompCert couvre (`Pallocframe`, avant l'expansion de `Asmexpand.ml`) : les quatre instructions du binaire en sont l'image, vérifiée ici par la simulation et par `T8Validate` pour les octets.

### Réunion et composition (`T8Step.v`, `T8Run.v`)

Le générateur replie le préambule `mv x30, x2 ; addi x2, x2, -N ; .cfi_adjust_cfa_offset N ; sw x30, ofs(x2)` du texte `.s` en `Pallocframe N ofs` (toute incohérence entre `N` et la directive fait échouer la lecture) ; `expand` donne les trois instructions réelles et `isize` 3. `sim_instr_all` réunit `sim_instr` et les cas mémoire : pour toute instruction d'une fonction validée dont les opérandes sont dans le fragment (`ops_ok` ou `memops_ok`), le pas de CompCert et l'exécution de l'expansion donnent des états en relation, registres, compteur de programme et mémoire. `sim_run` compose : pour une exécution `run_ok` de CompCert (suite de pas dont chacun a ses opérandes dans le fragment), si l'état de départ est en relation avec un état de riscv-coq, il existe une suite d'instructions (concaténation des expansions) qui, exécutée cycle par cycle, mène à un état en relation avec l'état d'arrivée. Hypothèses de `run_ok` à fournir pour une exécution concrète : les opérandes de chaque pas (valeurs `Vint`/`Vptr`, accès mémoire réussis) et la disposition `addr` (linéarité, séparation, cadre sous l'ancien `sp`).

### Appel externe (`proofs/compcert-bridge/T8Ext.v`)

CompCert exécute `call sys_send` par `exec_step_external` : registres indéfinis sauf `sp` et les registres sauvegardés par l'appelé (`undef_caller_save_regs`), résultat dans `loc_external_result`, `PC := RA`, mémoire et trace données par `external_call`. Le binaire passe par `li a7,k ; ecall ; ret` (`mv a0,a1` en plus pour `sys_recv`). `sim_ext_void` (envoi, cession) et `sim_ext_recv` (réception) démontrent : si les états sont en relation au point d'appel, alors **pour tout** état d'arrivée de l'`ecall` permis par le contrat `ecall_contract`, l'exécution de la routine mène à un état en relation avec l'état d'arrivée de CompCert (registres `Vint`/`Vptr` conservés, `pc` = adresse de retour, résultat dans `a0`, mémoire). Le contrat est l'interface avec le noyau (`Kernel.ctxs_trap`, `KernelAbi`, isolation C4) : à la reprise seuls `a1` et le compteur changent, et la mémoire du programme est conservée. Il se vérifie sur les registres écrits par les routines (`a0`, `a1`, `a7`, tous détruits par l'appel selon CompCert), ce que T9 établissait déjà sur le code ; ici la conséquence est énoncée dans la même relation d'états que les autres pas.

Exigences sur l'instance de `external_functions_sem` (un `Parameter` de CompCert, fourni à l'extraction seulement) : la mémoire n'est pas modifiée par les trois appels, et le résultat de `sys_recv` est `Vint n` avec `n` la valeur que le noyau dépose dans `a1`. Elles figurent comme hypothèses des énoncés (`Hw`, mémoire inchangée), non démontrées. La preuve que le noyau vérifie `ecall_contract` est en partie dans `T8Kernel.v` (§ L2 plus bas) ; hors périmètre : la correspondance entre les événements de CompCert et les messages du noyau.

`T8Run2.v` : `runx_ok` étend `run_ok` par les deux formes d'étape externe (sans résultat ; résultat entier dans `a0`) avec les prémisses de `exec_step_external` (bloc externe, `extcall_arguments`, `external_call` à mémoire inchangée) ; `sim_runx` compose les pas ordinaires et les appels externes en une suite de segments d'instructions de riscv-coq, indépendante de l'état de riscv-coq, valable pour tout comportement de l'`ecall` permis par `ecall_contract`. Les axiomes relevés pour `sim_runx` incluent les deux `Parameter` de CompCert `external_functions_sem` et `inline_assembly_sem` : l'énoncé est relatif à leur instance.

Non simulés : `Pfreeframe` (jamais exécuté : `main` ne rend pas la main), l'écriture vers le port de sortie (sans sens dans CompCert). Les accès mémoire sont dans `T8Mem.v` ; la relation ne couvre pas les valeurs autres que `Vint` et `Vptr`. Le lien de `ia` avec MinimalMMIO/PrivPlatform est dans le § suivant (L3).

### Exécution concrète du producteur (`proofs/compcert-bridge/T8Prod.v`, lot L1 seconde moitié, branche `t8-concrete-run`)

`producer_run_sim` instancie `sim_runx` sur l'exécution de `main` du producteur depuis son entrée jusqu'au retour du premier `sys_send` (11 instructions de `code_main`, puis l'étape externe : 12 pas), sans hypothèse de forme sur les opérandes : `ops_ok` et `memops_ok` sont démontrés sur les valeurs de l'exécution (`h0` à `h10`). Les états suivent les formes de `Asm.exec_instr` (`producer_runx`, `step0` à `step10`).

- **Programme et mémoire.** `prog` est construit dans le fichier : `main` = `code_main` de `T8Producer.v`, `msg` = 21 `Init_int8` (les octets contrôlés contre le binaire), `sys_send` et `sys_yield` externes (`EF_external`) ; `ge = Genv.globalenv prog`. La mémoire initiale est celle de `Genv.init_mem prog` : son existence vient de `Genv.init_mem_exists` (`producer_init_mem`) et ses propriétés de `Genv.init_mem_characterization(_2)`, non d'un calcul (`vm_compute` bloque sur les preuves d'accessibilité de `Mem.drop_perm`). Les blocs sont 1 (main), 2 (msg), 3 (`sys_send`), 4 (`sys_yield`), 5 (cadre de `main`).
- **État de départ.** Ce n'est PAS `Asm.initial_state`, qui met `sp` et `ra` à `Vnullptr` : c'est « `main` appelée par un appelant », comme au démarrage du matériel (`crt0.s`). `sp = Vptr bstk 0` (bloc vide de l'appelant, adresse plate `__stack_top = 0x6000`), `ra = Vptr bcrt 0` (adresse plate de `_halt`, `0x200c`), `pc = Vptr bmain 0` (`0x2018`). Placement plat (`symaddr`) : `msg` à `0x20a0`, `sys_send` à `0x2070`, `sys_yield` à `0x2090`, cadre de `main` à `0x6000 - 16`.
- **Mémoire plate de départ.** `s0` : octets de l'image du binaire à partir de `0x2000`, `ra` et `sp` à leurs valeurs. `mrel0 : mrel addr m0 s0` est démontré pour tous les blocs et décalages : seul `msg` est lisible dans `m0` (fonctions : permission `Nonempty` ; autres blocs : invalides), et ses octets sont ceux de l'image (`img_msg`, vérifié par calcul, équivalent à `Producer_msg_data`).
- **Séparation et linéarité.** Les pointeurs valides de toutes les mémoires de l'exécution sont dans `{main 0, sys_send 0, sys_yield 0, msg 0..20, cadre 0..15}` (invariant `Vinv`, conservé par `Mem.alloc` et `Mem.store`) ; `sep_of` en déduit `Hsep` (adresses plates distinctes modulo 2^32) ; `lin` donne la linéarité de tout bloc autre que `main`.
- **Extensions des lemmes.** `sim_add_ptr` (`Paddw` pointeur + entier, `Val.add (Vptr b o) (Vint n) = Vptr b (o + n)`) et `sim_sw_undef` (`Psw` d'un registre `Vundef` : les octets `Undef` ne se relisent jamais en `Vint`) dans `T8Mem.v` ; `memops_ok` et `sim_instr_all` (`T8Step.v`) les intègrent (ajout de deux alternatives ; les autres lemmes sont inchangés).
- **Hypothèses du théorème** (toutes énoncées, aucune cachée) : `Archi.ptr64 = false` ; `Hext : external_call ef_send ge [Vint 0; Vint 72] mD t Vundef mD` — l'instance de `external_functions_sem` (un `Parameter`) rend la mémoire inchangée et le résultat `Vundef` ; `stubv`, qui exige que les octets du binaire aux adresses de `sys_send`/`sys_yield` décodent en `li a7,1/0 ; ecall ; ret` (démontré par calcul, voir ci-dessous) ; le résultat porte sur tout `w` (valeur que l'`ecall` dépose dans `a1`) et, comme `sim_runx`, sur tout comportement permis par `ecall_contract` (démontré à `Hsp` et `Hmem` près, § L2).
- **Axiomes** (`t8-validate.sh`) : ceux de `sim_runx` — `Archi.ptr64`, `Asm.high_half`/`low_half`, `external_functions_sem`, `inline_assembly_sem` — et les classiques de la bibliothèque ; `srel0` n'a que `Archi.ptr64`.
- **Ce que ce n'est pas** : `producer_run_sim2` poursuit jusqu'au retour de `sys_yield` (20 pas : le premier tour de boucle, avec `Pbeqw` non pris, `Pj_l`, second `external_call` à mémoire inchangée et résultat `Vundef` en hypothèse) ; l'exécution s'arrête là (pas le tour suivant, ni le consommateur et `sys_recv`) ; `prog` est écrit ici, non lu du dumper (ordre des définitions, identifiants et `symaddr` choisis ; accord avec `symtab` contrôlé pour les trois symboles par `ops_ok`) ; le placement de la pile (`0x6000 - 16`) n'est pas relié à celui du noyau (`Hsp`, L2) ; `ecall_contract` n'est pas démontré ici.

### Suite du lot L1 (`T8Prod.v`, `T8Cons.v`)

- **Octets des routines `sys_*`.** `stubv` et `stubr` ne sont plus des prédicats posés : ils exigent que les octets du binaire à l'adresse du bloc externe, décodés par `decode RV32IM`, soient `void_code k` (`li a7,k ; ecall ; ret`) ou `recv_code` — démontré par calcul (`stub_send_ok`, `stub_yield_ok`, `stub_recv_ok`) ; ce qui reste hors de ces fichiers est le lien entre le bloc externe de CompCert et l'adresse (placement `symaddr`, par `ops_ok` sur `symtab`).
- **Tours de boucle du producteur (`producer_run_loop`).** Un tour est un invariant : `Inv i` (`pc` à l'étiquette 14, `x8 = i`) ; `tour` : de `Inv i` à `Inv (nxt i)` en 15 pas (`head`, `tail_n` ou `tail_w` pour l'octet nul, `yield_part`), sans autre hypothèse sur les registres que `Inv` ; `tours` par récurrence sur le nombre de tours (continuation) ; le théorème vaut pour tout `k` : après le démarrage (6 pas) et `k` tours, `Inv (k mod 20)` et le calcul de riscv-coq est en relation avec CompCert. Chaque appel externe a sa valeur `wf c` dans `a1` (toute fonction `wf`). Hypothèses : pour chaque octet `i` de `msg` un `external_call` de `sys_send` à mémoire inchangée et résultat `Vundef`, et un de `sys_yield`.
- **Consommateur (`consumer_run_sim`).** Même méthode (`T8Cons.v`, sp = `0x8000`, ra = `0x300c`, aucune donnée : aucun octet lisible dans `m0`) ; `sys_recv` rend `NO_MSG = 0xFFFFFFFF` (`runx_ok.XOR`, `nn = Int.mone`), le `Pbeqw` est pris, `sys_yield` rend : 11 pas. **Borne** : la branche avec message se termine sur `sw` vers `0x1001200c` (adresse `Vint`, sans sens dans CompCert, exclue par la décision L5) ; elle n'est pas exécutée ici, ce n'est pas un théorème. Hypothèses : `external_call` de `sys_recv` (résultat `Vint 0xFFFFFFFF`, mémoire inchangée) et de `sys_yield`.
- **Tours du consommateur (`consumer_run_loop`).** Sur le même chemin, un tour est un invariant (`pc` à l'étiquette 9, aucun autre registre contraint) : `ctour` (8 pas), `ctours` par récurrence, théorème pour tout `k` (démarrage 4 pas puis `k` tours). Hypothèses : un `external_call` de `sys_recv` (résultat `Vint 0xFFFFFFFF`) et un de `sys_yield`, mémoire inchangée.
- **Pas fait** : branche avec message ; `ecall_contract` ; instance de `external_functions_sem` ; placement de pile et `Hsp`.

### Instance concrète de `external_functions_sem` (`proofs/compcert-bridge/T8Sem.v`)

`Events.external_functions_sem` est un `Parameter` de CompCert (jamais défini) : T8Prod.v et T8Cons.v prenaient donc l'hypothèse `external_call ef ge args m t res m'` comme variable. `sys_sem : string -> signature -> extcall_sem` la définit pour les trois noms et `sys_sem_properties : forall name sg, extcall_properties (sys_sem name sg) sg` est **démontré** (c'est la condition de l'axiome `external_functions_properties` de CompCert, qui rend l'instanciation légitime) :

- `sys_send` (signature `[Xint; Xint] -> Xvoid`) et `sys_yield` (`[] -> Xvoid`) : mémoire inchangée, résultat `Vundef`, **trace vide** (l'effet d'un envoi sur le noyau n'est pas modélisé : la correspondance événements de CompCert ↔ messages du noyau n'est pas faite) ;
- `sys_recv` (`[Xint] -> Xint`) : mémoire inchangée, résultat donné par l'événement `Event_syscall "sys_recv" [EVint a] res` (`eventval_match ge res Tint vres`), comme les entrées de CompCert — un résultat « quelconque » sans événement rendrait `ec_determ` faux ;
- toute autre paire (nom, signature) : relation vide (satisfait trivialement les propriétés) ; un nom de la liste avec une autre signature n'a aucune exécution.

Les hypothèses de T8Prod/T8Cons deviennent des lemmes pour cette instance : sous `Hinst : external_functions_sem = sys_sem`, `send_call`, `yield_call`, `recv_call`, puis `producer_run_loop_sys` et `consumer_run_loop_sys` (mêmes énoncés que `producer_run_loop` et `consumer_run_loop`, sans plus aucune hypothèse `external_call` à fournir ; le résultat de `sys_recv` est `Vint 0xFFFFFFFF`, donné par l'événement).

**Ce que cela change** : « relatif à une instance quelconque de `external_functions_sem` » devient « relatif à `sys_sem`, qui satisfait `extcall_properties` ». **Ce que cela ne change pas** : `external_functions_sem` reste un `Parameter` dans les énoncés de CompCert (l'instanciation se fait à l'extraction : `Hinst` est une hypothèse) ; la correspondance entre événements et messages du noyau n'est pas faite ; `ecall_contract` et le placement de pile restent comme avant.

### Formes d'instruction couvertes (état de l'élargissement)

Simulées contre riscv-coq sous `srel`/`mrel` (`T8Link.sim_instr`, `T8Step.sim_instr_all`), opérandes `Vint` sauf mention : `mv`, `addi`, `add`, `sub`, `and`, `or`, `xor`, `andi`, `ori`, `xori`, `slt`, `sltu`, `slti`, `sltiu`, `slli`, `srli`, `srai`, `sll`, `srl`, `sra` (décalage dans [0, 32) exigé), `lui`, `lla`, `beq`, `bne`, `blt`, `bge`, `bltu`, `bgeu`, `j`, `call`, `lbu`, `sw` (entier, pointeur, `Vundef`), `Pallocframe`, `add` pointeur + entier.

Restent, sans simulation : `mul`, `mulh*`, `div*`, `rem*` (extension M, cas limites de la division), `lb`, `lh`, `lhu`, `lw`, `sb`, `sh` (relation mémoire à blocs ↔ octets plats), `jalr`, `Pfreeframe`. Une fonction qui en contient une n'entre pas dans la validation de traduction (`expand` rend `None`).

### Recensement sur des programmes d'essai

`tests/t8/gcd.c`, `bits.c`, `cmp.c` (feuilles en C entier, `ccomp -O1 -fno-fpu`) et `scripts/t8-forms-census.sh` : sur ces trois programmes, les seules formes non couvertes sont `lw` (rechargement de `ra` à la sortie de chaque fonction, 9 occurrences) et `jr` (retour, 9 occurrences). Aucun de ces programmes n'entre donc encore dans la validation de traduction. `lw` demande d'étendre `T8Sim.ia` (chargement d'un mot) et donc `T8Real` (lot L3) ; ce n'est pas fait.

### Restriction de `ia` à l'interprétation de riscv-coq (`proofs/compcert-bridge/T8Real.v`, lot L3, branche `t8-kernel-link`)

`Rm Dom s b` relie l'état réduit `s` à une machine réelle `b` (`RiscvMachine`) : les registres 0..31 sont ceux que `MinimalMMIO.getReg` lit, `pc` et `npc` coïncident, tout octet de la mémoire à cartes `getMem` est celui de la mémoire plate de `s`, et le domaine `Dom` (adresses que le calcul peut toucher) est dans celui de `getMem`. Démontré, sans axiome : `ia_restriction` (pour `GetRegister`, `SetRegister`, `GetPC`, `SetPC`, `LoadByte`, `StoreWord`, si `Rm` et la garde `Grd` tiennent et que `ia` satisfait `P`, `MinimalMMIO.interpret_action` satisfait la même postcondition sur un état d'arrivée en relation) ; `run_restriction` (tout calcul de la monade libre, donc tout `execute i`, qui réussit dans `ia` avec ses gardes à chaque pas réussit dans MinimalMMIO) ; `ia_restriction_priv`, `run_restriction_priv` (même énoncé pour `PrivPlatform.interpret_priv`, celle de `KHw`, avec la garde PMP `pmp_gate = true` sur l'accès, dans le mode et les CSR courants, que les primitives réduites ne changent pas) ; `translate_is_return` (`translate` est `Return` dans l'instance du dépôt) ; `cycle_restriction` (un cycle : `execute i` puis `endCycleNormal`, de `Rc` à `Rc`, où `Rc` est `Rm` sur `start s`).

Écart mesuré entre `ia` et riscv-coq, tous portés par les gardes (hypothèses sur la trace, pas conséquences de `ia`) :
- mémoire : `ia` répond pour toute adresse ; riscv-coq échoue, ou lit le MMIO, hors du domaine de `getMem` (garde `Dom`) ; `ia` ignore la source de l'accès (garde : `Execute`) ; le rangement invalide des adresses exécutables dans la machine réelle, que `Rm` ne décrit pas (un fetch après écriture n'est pas couvert) ;
- registres : `ia` lit et écrit à tout indice, riscv-coq lit 0 et ignore l'écriture hors de `[0, 32)` (garde sur le numéro) ;
- `translate` : ni primitive ni contrôle d'alignement dans l'instance (un accès non aligné passe sans trappe des deux côtés) ;
- PrivPlatform : la PMP s'ajoute ; en mode U la garde `pmp_gate` est une vraie hypothèse sur chaque accès de `main`, non démontrée ici ; les CSR et le mode ne sont touchés par aucune des six primitives.

Fait aussi : `run1_restriction` (le cycle complet de `run1`, lecture de l instruction comprise : mot lu au `pc` en mémoire, adresse exécutable, programme de fuite qui ne lit que des registres, établi pour les dix formes : `leak_addi`…). Non fait : la réciproque `T8Sim.step i s P` ⇒ `stepG Dom i s P` : faite pour `Addi`, `Add`, `Lui`, `Slli`, `Auipc`, `Lbu`, `Sw`, `Jal`, `Jalr`, `Beq` (`stepG_addi`…), c.-à-d. toutes les formes de T8Step.v ; MetricMinimalMMIO et le PrivPlatform à métriques séparément (mêmes actions plus la mise à jour des métriques) ; les accès d'autres tailles.

### De l'aller-retour du noyau à `ecall_contract` (`proofs/compcert-bridge/T8Kernel.v`, lot L2)

Démontré : `ecall_contract_from_roundtrip` (si `s` et `s'` sont en relation avec la machine à l'`ecall` `b` et la machine à la reprise `b'`, et que `RoundTrip` tient entre elles — registres 0..31 sauf `a1`, `a1 = w`, `pc + 4`, mémoire de la région utilisateur — alors `ecall_contract` tient) ; `reduce_Rm` (toute machine réelle a un état réduit en relation, donc l'état d'arrivée que quantifie T8Ext.v existe) ; `ctxs_roundtrip` (sur les tableaux de contextes : après la trappe de `p` puis celle d'un autre processus, le bloc de `p` porte ses registres sauvegardés hors `a1` et son `pc` + 4 ; `Kernel.ctxs_trap` deux fois, `KChain8.nth_entry_*`) ; `roundtrip_regs` (la même chose sur les machines, depuis deux `KChain9.NextW` successifs, que `ksafeGW_img` établit pour l'image ; deux processus) ; `ecall_contract_from_kernel` (l'assemblage). Écart de `ecall_contract` lui-même : il exige l'égalité de tous les emplacements `0 <= x < MB`, y compris `32..MB-1` que la machine réelle ne fixe pas ; traité par l'hypothèse `Rz` (ces emplacements sont nuls, invariant de `setr` et `storew`).

`ecall_contract_from_kernel` garde deux hypothèses (`Hsp`, `Hmem`) parce que `NextW` ne dit rien de `sp` et que `HighSame` et `PhaseIso` sont des énoncés distincts de `NextW`. Elles sont levées dans `proofs/compcert-bridge/T8KernelSp.v`, sans toucher aux preuves du noyau : `KSafeGWS` (copie de `ksafeGW_of_dom` à postcondition plus riche : `NextW`, `SpResume`, `HighSame` pour le même état de reprise ; `ksafeGWS_img`), `phaseS` (une phase complète à témoins explicites, avec `PhaseIso`), `ecall_exec_img` (en `runsTo XS` : phase de `p`, cycle du noyau, phase de l'autre processus, cycle du noyau, jusqu'à l'état de reprise de `p`, dont la machine `m2` a, par rapport à la machine `m` de l'`ecall`, les registres de `save_regs` sauf `a1`, le même `sp`, `pc + 4`, la même mémoire au-dessus de `pr_lo P` hors pile de l'autre processus), `ecall_contract_img` (`ecall_contract` entre tout état réduit en relation avec `m` et tout état réduit en relation avec `m2`). Obstacle surmonté : le `Good2L` existentiel de `good2L_iso_step` ne relie pas ses témoins à ceux de `NextW` ; `phaseS` prend les témoins en arguments. Pour le `sp`, la valeur reprise est `ctxs[36 q + 2]` (lue en mémoire par `dyn_ctx_load`, `ExitFinalA`), égale à celle de `ctxs` avant la trappe (`nth_entry_other`, `ctxs_trap`) puis à `sp` à l'`ecall` (`nth_entry_2`). Sans axiome autre que ceux de `ecall_contract` (`Archi.ptr64`, classiques de la bibliothèque, `propositional_extensionality` des preuves du noyau).

Restent, sur le programme et non sur le noyau : `Hdom` (la région `URof P c1`, c.-à-d. au-dessus de `pr_lo P` et hors de la pile de l'autre processus, est dans le domaine de la mémoire réelle) et `Hcov` (elle couvre tout octet que CompCert peut lire : pile et données de `p` au-dessus de `pr_lo P`, hors `OwnSt c1`, où `c1` est la configuration PMP de l'autre processus ; que `c1` diffère de celle de `p` n'est pas démontré). Plus de deux processus ; le lien entre la valeur `w` de `a1` à la reprise et le message envoyé par l'autre processus (T8Ext.v : `Hw` de `sim_ext_recv`) ; l'alignement du `pc` de l'`ecall` est tiré de `TrapSite`.

Pour reproduire : `scripts/t8-validate.sh <bedrock2> ` avec `KB` = dossier des `.vo` du noyau construits dans le même univers de `.vo` que `<bedrock2>` (`scripts/kernel-build.sh`) ; sans `KB`, `T8Kernel.v` n'est pas compilé et le script le dit.

## 5. Ce que ce palier ne donne pas

- **T8 n'est pas fermé.** Le lien entre `Asm.exec_instr` et `Execute` n'existe que pour neuf formes, avec les hypothèses d'adresses tirées de `layout` ; `lbu`/`sw` sont démontrés à part, sans le cadre de pile : `Pallocframe`, `Vundef`, appels externes, MMIO restent sans relation. Le palier ne montre que « le binaire est la traduction attendue de l'Asm de CompCert » ; la sémantique de cet Asm reste celle de CompCert.
- **`expand` est écrite à la main** (onze formes) : c'est la spécification de `as`/`ld` que le contrôle confronte aux octets, pas un théorème sur ces outils. Elle est exacte sur ces deux binaires ; une erreur de ma part qui coïnciderait avec une erreur de l'assembleur passerait.
- **Lecture de l'AST, imprimeur recoupé (lot L4).** `scripts/t8-asm-to-coq.py` lit par défaut le JSON de `ccomp -sdump`, sans aucun texte ; lecture stricte (constructeur hors liste blanche, argument inattendu, `Init_*` autre que `Init_int8` : échec). Le texte `.s` n'est plus qu'un recoupement (`--s`) : `t8-validate.sh` exige que le texte imprimé par `TargetPrinter.ml` dise la même chose que l'AST (fonctions, instructions, symboles, octets de `msg`), au renumérotage des étiquettes près (l'imprimeur renumérote par `transl_label` : `.L100` pour l'étiquette 14 de l'AST). Résultat sur les deux programmes : aucune différence ; les écarts de forme attendus sont les étiquettes, le suffixe `@plt` des appels et `lla` pour `Ploadsymbol`, que le script normalise. Restent hors contrôle : le dumper `AsmToJSON.ml` lui-même (patch Aizelin, non vérifié ; un dumper et un lecteur qui se tromperaient de la même façon passeraient, mais le dumper n'a aucun code commun avec l'imprimeur), l'assembleur et l'éditeur de liens (`expand`, voir plus haut), la cohérence entre l'`Asm.program` dumpé et celui que CompCert prouve (c'est la sortie de `Asmexpand.expand_program`, extraite, non vérifiée), et ce que le JSON ne porte pas (alignements, `.globl`, sections).
- Seul `main` est validé ; `_start`/`_halt` (`crt0.s`) et les trois appels (`sys.s`) sont pinglés par `KernelAbi`, pas par ce contrôle.
- Chaque nouveau programme ou toute nouvelle forme d'instruction demande d'étendre `expand` (le contrôle échoue sur une forme inconnue plutôt que de l'ignorer).
- Rocq 9.2 avec CompCert 3.17 (le tag épinglé par `setup-compcert.sh` est v3.18).

## 6. Reste à faire et coût estimé

| Étape | Contenu | Estimation |
|---|---|---|
| a. Simulation par instruction et composition | faite : toutes les formes des deux programmes (`sim_instr_all`), leur composition sur une suite de pas (`sim_run`) et les trois appels externes contre l'`ecall` (`sim_ext_void`, `sim_ext_recv`) ; l'étape externe est dans `runx_ok` et `main` du producteur est instancié jusqu'au retour du premier `sys_send` (`producer_run_sim`, `T8Prod.v`) ; reste à poursuivre l'exécution (boucle, `sys_yield`, consommateur et `sys_recv`), puis à passer à l'interprétation de MinimalMMIO/PrivPlatform (fait pour les six primitives et le cycle, L3 ; restent la lecture de l'instruction et la réciproque `step` ⇒ `stepG` forme par forme) | 2 à 4 semaines |
| b. Mémoire | relation bloc ↔ octets plats pour les accès `lbu`/`sw` de `main` et le graphe de symboles (`msg` en `.rodata`, pile) | 3 à 5 semaines |
| c. Appel externe et MMIO | fait côté routines (`T8Ext.v`) ; `ecall_contract` est démontré pour l'image sur l'exécution (`ecall_contract_img`, L2 ci-dessus) ; reste `Hdom`, `Hcov`, plus de deux processus, à relier les événements de CompCert aux messages du noyau, et le port de sortie (sans sens dans CompCert : exige de changer le programme source ou de l'exclure du périmètre) | 4 à 8 semaines |
| d. Imprimeur | fait pour ces deux programmes (L4) : AST dumpé lu à la place du texte, texte recoupé ; reste une preuve sur le dumper ou la vérification de l'assembleur par la voie de CompCertELF/APLAS 2023 | davantage pour une preuve |

Estimations de l'auteur du palier, non mesurées ; le total est de l'ordre de trois à six mois de travail de recherche.
