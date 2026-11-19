# Le modèle Sail officiel en Rocq : cadrage et premier palier

**Français** · [English](spec-sail-preuve-cadrage.en.md)

2026-11-10, branche `sail-preuve`. Écart visé : **T1/T2** de [tcb.md](tcb.md). La spécification des théorèmes
n'était recoupée avec le modèle officiel Sail que par des tests ([spec-sail.md](spec-sail.md)) ; ce chantier la
compare au modèle par preuve. Premier palier fait : les instructions de calcul de RV32IM (§3).

## 1. Les voies

Faits relevés le 2026-11-10 sur la machine de travail (WSL2, Ubuntu 24.04).

| Voie | Disponible ici | Ce qu'elle démontrerait | Ce qui resterait admis |
|---|---|---|---|
| **(a) Sortie Rocq de Sail** (`sail --rocq`) et preuve d'équivalence dans Rocq | Oui. sail-riscv 0.16 a une cible `build_rocq_rv32d` ; il exige Sail 0.20.3 (`cmake/sail_required_version.txt`), installable par opam (switch `sail`, OCaml 4.14.2) avec `rocq-sail-stdpp` 0.20.3, stdpp 1.13.0, Rocq 9.2.0, la version épinglée dans `env/versions.env` | Pour chaque instruction couverte, quels que soient les registres : l'exécution du modèle Sail et celle de `exec_free` (spécification des théorèmes) donnent la même valeur de registre destination, et ne changent rien d'autre | Le traducteur Sail → Rocq ; `riscv_extras.v` (fonctions écrites à la main, lues et non supposées, §3) ; stdpp ; que le modèle Sail est l'ISA ; tout ce que le palier ne couvre pas |
| **(b) Solveur SMT** (Sail → SMT, isla) | Partiellement. `sail_smt_backend` 0.20.3 est installé mais ne vérifie que des propriétés écrites en Sail (`$property`) ; isla n'est pas dans opam et il n'y a pas de chaîne Rust (`cargo` absent) ; z3 4.8.12 est là | Une équivalence par instruction sur tous les opérandes, mais entre deux formules SMT | Un traducteur de la spécification de Rocq vers SMT, à écrire et hors du noyau : il ajouterait à la base de confiance ce que (a) évite. Non tentée |
| **(c) Recoupement exhaustif par classe** | Oui | Les opérations de deux registres de 32 bits ont 2^64 entrées : l'exhaustivité est hors de portée ; une grille de valeurs limites s'ajoute aux 1 000 programmes aléatoires sans rien démontrer de plus | Tout ce qui n'est pas dans la grille |

**Choix : (a).** Les deux spécifications et la preuve vivent dans le même noyau (T1 inchangé), sans traducteur
intermédiaire à ajouter.

Obstacles rencontrés, levés dans [`patches/sail-riscv/0001-sortie-rocq.patch`](../patches/sail-riscv/0001-sortie-rocq.patch)
et [`scripts/sail-rocq-fix.py`](../scripts/sail-rocq-fix.py) : la cible Rocq officielle de 0.16 échoue avec Sail
0.20.3, par ordre d'apparition.
- Deux registres de comptabilité de type `option((index, énumération))` (`written_event_index` des compteurs HPM,
  `written_trigger_index` de Sdtrig) : « Unsupported register type ». Remplacés par deux registres de types simples.
  Ce découpage ajoute à `update_triggers` (Sdtrig) une garde `0 <= idx < num_triggers` : le comportement du modèle
  change pour un indice hors bornes, dans une extension absente de la configuration du cœur. Aucune instruction
  de calcul n'est touchée.
- `tdiv_int` et `tmod_int` absents de `rocq-sail-stdpp` : le modèle les déclare `rocq: "Z.quot"` / `"Z.rem"`, clé
  que Sail 0.20.3 ignore. Définis dans `riscv_extras.v`.
- Quatre `autocast` sans argument implicite résolu (`least_significant_one`, etc.) ; le `let` global
  `trig_reset_val`, monadique parce que dépendant de la configuration (devenu un `Parameter`) ; la fonction
  `run_hart_active` (pas complet, déclencheurs) que cette sortie ne type pas : la sortie est tronquée juste avant.
  Aucune n'intervient dans les instructions du §3 (`Print Assumptions` : aucun axiome du modèle).

Sortie : `rv32d.v` de 106 507 lignes (la fin du modèle étant retranchée), compilée en environ 4 minutes.

## 2. Méthode

- [`SailRun.v`](../proofs/sail/SailRun.v) : interprète de la monade libre de Sail sur un état de tous les
  registres du modèle (lecture, écriture). Tout autre effet (mémoire, échec) fait échouer l'interprète : un
  théorème sur `run` établit donc aussi que l'instruction n'a pas d'autre effet.
- Le modèle est engendré avec la configuration du cœur (`scripts/sail-config.py` : I, M, Zicsr, Zifencei, modes M
  et U, comme pour le simulateur de [spec-sail.md](spec-sail.md)) : les extensions absentes sont des constantes
  fausses du modèle.
- [`SailExec.v`](../proofs/sail/SailExec.v) : `run (execute_X …)` calculé pour chaque famille ; le répartiteur
  `execute` du modèle envoie chaque constructeur sur sa clause.
- [`SailSpec.v`](../proofs/sail/SailSpec.v) : `exec_free (Execute.execute …)` calculé pour les mêmes instructions.
  Chaque lemme se démontre par conversion avec le texte de riscv-coq : une transcription fausse ne se compile pas.
- [`SailArith.v`](../proofs/sail/SailArith.v), [`SailArithMD.v`](../proofs/sail/SailArithMD.v) : ponts entre les
  vecteurs de bits de stdpp (Sail) et `Zmod (2^32)` (riscv-coq), opération par opération ; cas limites de la
  division et du reste compris (`-2^31 / -1`, division par 0).
- [`SailEquiv.v`](../proofs/sail/SailEquiv.v) : relation d'états `rel` (mêmes valeurs de `x1`..`x31` et du pc) et
  sept théorèmes `equiv_*`.

## 3. Ce que le premier palier démontre

Pour tout état `st` de Sail et tout état `s` de la plateforme privilégiée tels que `rel st s`, et toute valeur des
champs de l'instruction : `run (execute_X …) st` réussit (`RETIRE_SUCCESS`), `exec_free` rend une issue normale,
et les états finaux sont encore en relation. Chaque instruction n'écrit que son registre destination.

| Théorème | Instructions |
|---|---|
| `equiv_RTYPE` | ADD, SUB, SLL, SLT, SLTU, XOR, SRL, SRA, OR, AND |
| `equiv_ITYPE` | ADDI, SLTI, SLTIU, XORI, ORI, ANDI (immédiat de 12 bits lu signé) |
| `equiv_SHIFTIOP` | SLLI, SRLI, SRAI, pour un champ de 6 bits inférieur à 32 |
| `equiv_UTYPE` | LUI, AUIPC |
| `equiv_MUL` | MUL, MULH, MULHSU, MULHU |
| `equiv_DIV`, `equiv_REM` | DIV, DIVU, REM, REMU |

Axiome : `functional_extensionality_dep`, celui de `exec_free` ([spec-executable.md](spec-executable.md)).
`Print Assumptions` des sept théorèmes l'imprime.

**Décodage puis exécution.** Pour chacune des 29 instructions, `SailFull_<X>.v` démontre `full_<X>` : pour tout mot `w`
de 32 bits dont les bits fixes sont ceux de l'instruction (un masque et une valeur) et tous états en relation,
`encdec_backwards` puis `execute` (modèle Sail) et `decode RV32IM` puis `exec_free` (spécification) réussissent et
laissent des états en relation ; les instructions de M supposent que `misa` vaut la valeur du cœur. Le décodage de
Sail est démontré par `SailDec_<X>.v` (`dec_<X>` : `encdec_backwards w` rend l'instruction et ne change pas l'état),
celui de riscv-coq par `SailDecodeZLemmas.v` (`rdec_<X>`), les ponts de champs par `SailDecodeBridge.v`. Les fichiers
`SailDec_*.v` et `SailFull_*.v` sont engendrés par `scripts/sail-gen-decode.py` et `scripts/sail-gen-full.py` ;
`sail-proof.sh` vérifie que le dépôt contient exactement leur sortie. `Print Assumptions` des `full_*` : les 68
fonctions non interprétées du modèle (`rv32d.*` : flottants, mémoire ; liste exacte dans `proofs/sail/axiomes-modele.txt`, comparée par `sail-proof.sh`), que les autres branches de `execute`
mentionnent sans que la preuve s'en serve, et `functional_extensionality_dep`. Les clauses `NTL` (Zihintntl) et
`PREFETCH` (Zicbop), qui recouvrent ADD et ORI, sont écartées parce que ces extensions sont absentes de la
configuration du cœur.

**Contre-épreuve.** `scripts/sail-proof.sh` fausse la sortie Rocq du modèle (le cas ADD de `execute_RTYPE` calcule
une soustraction) et vérifie que `SailExec.v` la refuse ; [`SailMutant.v`](../proofs/sail/SailMutant.v) réfute au
niveau de l'énoncé une spécification où ADD soustrait et une où SLT compare sans signe.

**Reproduire** (dépendances de bedrock2 construites, switch opam `sail`) :

```bash
scripts/sail-proof.sh
```

**Rejeu en une passe, dans un clone neuf.** `scripts/sail-replay-neuf.sh SOURCE REV BED CACHE SORTIE [JOBS]` clone la tête à rejouer dans un répertoire neuf
(aucun `.vo` ni journal de preuve), reprend du cache d'un rejeu précédent seulement les étapes 1 à 3 de `sail-proof.sh` (sources de Sail, sortie Rocq, bibliothèques,
modèle compilé), puis lance `scripts/sail-proof.sh` une fois avec `JOBS=N` : les modules sont construits en parallèle par `scripts/sail-pbuild.py` dans cette même
invocation (`ulimit -c 0`, 10 Go virtuels au plus par module), puis les contrôles. La dernière ligne du journal `SORTIE/replay.log` est `EXIT=<code> elapsed=<s>`.
Ce rejeu, et non un rejeu complété en plusieurs reprises, est celui qui compte pour la relecture. Exécuté une fois sur la tête 98e5f55 (§5 quinquies).

**Mémoire.** `SailInvMsCsr.v` dépassait 10 Go résidents (« out of memory » à 12 Go virtuels) : `wr_ms_keep` dépliait par `cbv`/`cbn` cinq écrivains imbriqués de `PrivRegs` sur vingt et un champs, et `repeat split` testait chaque égalité par conversion. Les projections des écrivains sont maintenant des lemmes engendrés (`SailMsFields.v`, base `msk`, `scripts/sail-gen-ms-fields.py`) : le fichier compile en 5 s et 0,6 Go. Les rejeux de pc2 de ce soir (2026-11-17) où il figurait avaient donc échoué sur ce fichier ; les rejeux complets antérieurs l'avaient compilé sans plafond de mémoire (pic non relevé). Les préconstructions parallèles du soir omettaient les modules `SailDec_*` et `SailFull_*` (boucles du script) et ne valent rien pour eux. Règle : `ulimit -c 0` avant toute compilation (un vidage de Rocq tué faute de mémoire fait plusieurs Go dans `Temp\wsl-crashes`) ; `sail-proof.sh` le fait.

## 4. Ce que le palier ne couvre pas

- Le **décodage** des autres mots : instructions illégales, mots comprimés, extensions absentes, autres encodages.
  Il n'est démontré que pour les 29 instructions de calcul, sur les mots dont les bits fixes sont ceux de
  l'instruction.
- Les instructions à effet autre que les registres : sauts et branchements, chargements et rangements, `fence`,
  CSR et instructions privilégiées (`ecall`, `mret`, `wfi`…), traps, PMP, extraction d'instruction, interruptions,
  et le pas complet (`step`, hors de la sortie compilée).
- Les effets autres que la lecture et l'écriture de registres : l'interprète les refuse, il ne les modélise pas.
- L'extension du champ de décalage : riscv-coq prend le champ de 6 bits entier, Sail seulement ses cinq bits bas ;
  l'équivalence n'est affirmée que pour un champ inférieur à 32, que le décodeur de riscv-coq impose aussi
  (`shamtHiTest` dans `Decode.v`, lu, non démontré ici).
- La fidélité de Sail à l'ISA et celle du traducteur Sail → Rocq (voie (a)), et `riscv_extras.v` : les décalages
  (`shiftl`, `shiftr`, `arith_shiftr`) y sont définis à la main ; les ponts les déplient et les comparent à `Zmod`.

## 4 bis. Le décodage : méthode et mesures

Le décodeur de Sail (`encdec_backwards`) est une cascade d'environ 700 gardes testées dans l'ordre, certaines
monadiques (`currentlyEnabled`).
- [`SailBits.v`](../proofs/sail/SailBits.v), [`SailBitsZ.v`](../proofs/sail/SailBitsZ.v) : un mot est connu par un
  masque et une valeur ; une garde `eq_vec (subrange_vec_dec w hi lo) K` (Sail) ou `Z.eqb (bitSlice inst lo hi) K`
  (riscv-coq) est décidée fausse si un bit connu contredit `K`, vraie si tous ses bits sont connus et égaux.
- [`SailDecode.v`](../proofs/sail/SailDecode.v) : saut d'une clause (`skip_block`), prise d'une clause
  (`take_block`), extensions absentes réduites à `returnM false`, `encdec_reg_backwards x = returnM (Regidx x)`.
  Trois cas demandent un traitement propre : les clauses `NTL` et `PREFETCH` (gardes indécidées quand les registres
  sont inconnus, valeur `None` parce que l'extension est absente), l'activation de M et l'opération de
  multiplication, le bit 25 du champ de décalage (garde de SLLI, SRLI, SRAI en RV32).
- Deux recouvrements réels : la pseudo-instruction `NTL` (`add x0, x0, x2..x5`) sur ADD et le `PREFETCH` de
  Zicbop (`ori` avec `rd = x0`) sur ORI. Ils ne décodent comme autre chose qu'ADD ou ORI que si Zihintntl ou Zicbop
  est présente ; la configuration du cœur les exclut, la configuration par défaut de Sail non.

**Mesures.** Un lemme `dec_<X>` se compile en 2 à 5 minutes selon la charge de la machine (cascade de 20 à 40
gardes, 2,7 Go), les 29 en un peu plus d'une heure, un fichier par instruction ; les 29 `full_<X>` en quelques
secondes chacun. Les lemmes `rdec_*` de riscv-coq : 13 minutes en tout. Deux fausses pistes avaient fait croire à
une taille de terme prohibitive : une variable existentielle non résolue dans `take_block`, puis des compilations
tuées en silence quand d'autres compilations du dépôt saturaient les 12 Go de la machine. Un seul fichier de 29
lemmes ne se termine pas dans un temps raisonnable (plus de 90 minutes) : d'où un fichier par instruction.

## 4 ter. Les deux hypothèses des sauts

- **Cible alignée sur 4 octets.** C'est la condition exacte de non-trap : le modèle Sail lève une exception si le bit 1
  de la cible est à 1 (extension C absente) et vérifie par une assertion que le bit 0 est nul ; la spécification lève
  une exception si `remu cible 4 ≠ 0`. Les théorèmes décrivent le cas sans trap ; l'entrée en trap (`mepc`, `mcause`,
  `mtval`, `mstatus`, `pc ← mtvec`) n'est comparée dans aucun des deux sens. La lever demande l'état des CSR dans la
  relation et les fonctions de trap de Sail (famille « traps et privilégiées » du §5).
- **`snpc = spc + 4`.** Le fetch pose le pc suivant au pc plus 4 avant l'exécution ; la relation `rel2` ne le garantit
  pas. Le démontrer demande le pas complet (`step` de la sortie Rocq, non typable, §5).

## 4 quater. Chargements et rangements : ce que le chemin traverse

Mesuré dans la sortie Rocq le 2026-11-13. `execute_LOAD` appelle `vmem_read`, qui traverse :
`get_transformed_data_addr` (14 lignes), `vmem_read_addr` (114), `translateAddr` (101 : privilège effectif, MPRV, `satp`),
`checked_mem_read` (80, avec une boucle `untilMT` pour les accès mal alignés et `split_misaligned`),
`check_pma_with_pmp_priority` (PMA sur la liste des régions, puis PMP) et `pmpCheck` (67, parcours des 16 entrées).
L'interprète `run` refuse aujourd'hui `MemRead` et `MemWrite` : il faut lui donner une mémoire d'octets et traiter ces
effets, puis comparer, côté spécification, `pmp_gate` et `MinimalMMIO` (RAM et dix registres MMIO). Hypothèses minimales
envisagées pour une première cible (`LW`/`SW`) : mode M, `satp` en `Bare`, aucune entrée PMP active, adresse alignée
dans la RAM. Ce chemin est commencé fonction par fonction ; l'estimation de 2 à 3 semaines du §5 tient.

Lemmes faits (un par fonction Sail traversée, `SailMemPmp.v`, aucun axiome) :
- `runG_foreach_pure` : une boucle `foreach_ZM_up'` dont chaque tour rend la même valeur sans changer l'état ne change
  rien (la boucle de seize tours de `pmpCheck` en est un cas).
- `run_pmpMatchAddr_off` : si le champ `A` de l'entrée vaut `OFF`, `pmpMatchAddr` rend `PMP_NoMatch`, état inchangé.
- `run_pmpReadAddrReg` : lecture d'un registre d'adresse PMP (granularité 0 de la configuration du cœur).
- `run_pmpCheck_off` : **restrictions exactes** : privilège `Machine` ; les entrées 0 à 15 de `pmpcfg_n` ont leur champ
  `A` à `OFF` (aucune entrée active) ; conclusion : `None` (accès autorisé), état inchangé. Le cas utilisateur, les
  entrées actives et les entrées verrouillées ne sont pas traités.

- `SailRegTac.v` (tactiques `rd`, `rdb`, `wr`, `wrb`, `rsteps`, `ifc`, tests dans `SailRegTacTest.v`) : lecture et
  écriture d'un registre arbitraire dans `run`, y compris sous l'annotation `M (mword n)` du modèle (la réécriture par
  lemme échoue, `change` réussit).
- `run_translateAddr_M` (`SailMemTrans.v`) : **restrictions exactes** : accès `Load Data`, privilège `Machine` ; aucune
  hypothèse sur l'état ; conclusion : adresse physique = adresse virtuelle étendue à 34 bits, attribut `PBMT_PMA`, état
  inchangé. Intermédiaires : `run_svukte_M` (`is_svukte_qualified` faux, après `run_senvcfg_ok`), `run_tvs_M`.
  Le cas `Store Data` suit la même preuve et n'est pas encore énoncé.
- `run_mag_aligned`, `run_pmaCheck_load` (`SailMemPma.v`, aucun axiome) : **restrictions exactes** : `Load Data`, attribut
  de page `PBMT_PMA`, accès non réservé, adresse alignée sur la largeur, région trouvée par `matching_pma_region` dans
  `pma_regions` et lisible ; conclusion : information d'accès `CannotSplit`, granularité 0, état inchangé. Le contenu de
  `pma_regions` pour la configuration du cœur (RAM) reste à relier.
- `run_within_mmio_readable_none` (`SailMemRead.v`, aucun axiome) : **restriction exacte** : `st htif_tohost_base = None` ;
  conclusion : `within_mmio_readable` rend faux (le cœur n'a ni CLINT ni SIG), état inchangé.
- `SailRunMem.v` (aucun axiome) : l'interprète `runm`, qui ajoute à `runG` l'effet `MemRead` (mémoire d'octets,
  valeur little-endian) ; `runG_to_runm` relève tout lemme déjà démontré. `MemWrite` réussit toujours (réponse `inl (Some true)`) et met à jour la mémoire (`memwrite`, little-endian) ; les autres effets sont refusés.
  **`runm` est un choix d'interprétation** de `MemRead` (mémoire plate, réponse toujours réussie), pas une propriété du
  modèle : dans la sortie Rocq la réponse est laissée à l'environnement. La première cible (LW, mode M, `MPRV` = 0, aucune
  PMP active) n'est pas le cas réel du système (mode U, PMP active).
- `SailBytes.v` (`uint_update_sub`, `uint_from_bytes4`) et `SailMemRam.v` (`runm_read_ram4_uint`, aucun axiome) :
  **restrictions exactes** : `read_ram Read_plain (Load Data)`, largeur 4 octets ; conclusion : lecture réussie, état
  inchangé, valeur = mot little-endian des quatre octets de la mémoire à l'adresse.
- `SailMemChecked.v` (`runm_checked_mem_read4`, aucun axiome) : **restrictions exactes** : `checked_mem_read (Load Data)
  PBMT_PMA Machine paddr 4 false false false false` ; seize `pmpcfg` à A = OFF ; région PMA lisible couvrant `paddr` sur
  quatre octets ; `paddr` aligné sur quatre octets ; `htif_tohost_base = None`. Conclusion : lecture réussie, état
  inchangé, `Ok (autocast data, default_meta)` avec `uint data` = mot little-endian des quatre octets à `paddr`.
- `SailMemWrite.v` (`uint_to_bytes4`, `runm_write_ram4`, aucun axiome) : **restrictions exactes** : `write_ram Write_plain (Store Data)`, 4 octets ; conclusion : réussite, registres inchangés, la mémoire reçoit les quatre octets de `data` en little-endian (`memwrite`). Premier maillon du chemin d'écriture de SW.
- `SailMemTransS.v` (`run_translateAddr_MS`, seul axiome du modèle : `plat_term_write`, comme `run_translateAddr_M`), `SailMemPmaS.v` (`run_pmaCheck_store`, `run_within_mmio_writable_none`, aucun axiome) et `SailMemCheckedW.v` (`runm_checked_mem_write4`, `runm_mem_write_ea4`, `runm_mem_write_value4`, seul axiome du modèle : `plat_term_write`) : **restrictions exactes** : `Store Data`, Machine, `PBMT_PMA`, 4 octets alignés, seize `pmpcfg` à A = OFF, région PMA inscriptible, `htif_tohost_base = None` ; conclusion : réussite, `Ok true` / `Ok tt`, registres inchangés, la mémoire reçoit les quatre octets en little-endian (`memwrite`).
- `SailDec_LW.v`, `SailDec_SW.v` (`dec_LW`, `dec_SW`, engendrés par `sail-gen-decode.py --mem`, aucun axiome) : sur tout mot connu par (masque `0x707F`, valeur `0x2003` / `0x2023`), `encdec_backwards` rend `LOAD (imm, rs1, rd, false, 4)` / `STORE (imm, rs2, rs1, 4)` (champs = tranches du mot) sans changer l'état. Les six autres accès (`SailDec_LB/LH/LBU/LHU/SB/SH.v`) et `SailDecodeZMem.v` (`rdec_*`) font de même pour le décodage de la spécification ; `SailFullMem.v` (`full_LB … full_SW`, engendré par `sail-gen-full-mem.py`) enchaîne décodage et exécution des huit accès, avec les hypothèses des `equiv_*`.
- `SailSpecMem.v` (`exec_loadw`, aucun axiome) : côté spécification, si `pmp_gate Execute` accepte l'adresse sur 4 octets et si `load_bytes 4` rend `v`, l'exécution libre « lire rs1, traduire, charger un mot, écrire rd » est normale, avec `rd := g v`, mémoire, CSR et mode inchangés (seules les métriques changent). Brique spécification de l'équivalence de LW ; la relation mémoire (`runm` ↔ mémoire de la spécification), `exec_storew` et les théorèmes `equiv_LW`/`equiv_SW` restent à faire.
- `SailMemRam1.v` (`uint_from_bytes1`, `runm_read_ram1_uint`, aucun axiome) : comme `runm_read_ram4_uint` pour un octet (LB/LBU) ; les autres largeurs (2 octets, écritures) restent à faire.
- `SailMemRam2.v` (`bytes2_z`, `uint_from_bytes2`, `runm_read_ram2_uint`, aucun axiome) : comme `runm_read_ram4_uint` pour deux octets (LH/LHU).
- `SailMemChecked1.v`, `SailMemChecked2.v` (`runm_checked_mem_read1`, `runm_checked_mem_read2`, aucun axiome logique) : `runm_checked_mem_read4` pour un et deux octets (mêmes hypothèses, adresse alignée sur la largeur) ; fichiers obtenus du lemme à 4 octets en remplaçant la largeur.
- `SailMemAccess1.v`, `SailMemAccess2.v` (`runm_vmem_read1`, `runm_vmem_read2` et la chaîne qui y mène, seul axiome du modèle : `plat_term_write`) : la chaîne de `SailMemAccess.v` pour un et deux octets (mêmes hypothèses, adresse alignée sur la largeur) ; ne reste pour LB/LBU/LH/LHU que `execute_LOAD` (extension de signe ou de zéro) et l'équivalence.
- `SailMemLoad1.v`, `SailMemLoad2.v` (`runm_execute_LOAD1`, `runm_execute_LOAD2`, seul axiome du modèle : `plat_term_write`) : `execute_LOAD imm rs1 rd u n` pour n = 1, 2 (LB/LBU, LH/LHU) réussit dans `runm`, mémoire inchangée, `rd := extend_value u data` ; mêmes hypothèses que `runm_vmem_read1/2`. Reste : côté spécification (`loadByte`, `loadHalf`), relation de valeur (`int8ToReg`, `int16ToReg`, …) et équivalences.
- `SailSpecMem1.v`, `SailSpecMem2.v` (`exec_load1`, `exec_load2`, aucun axiome) et `SailEquivLoad1.v`, `SailEquivLoad2.v` (`equiv_LOAD1`, `equiv_LOAD2`, puis **`equiv_LB`, `equiv_LBU`, `equiv_LH`, `equiv_LHU`** ; axiomes : `functional_extensionality_dep` et les fonctions du modèle `plat_term_write`, `load_reservation`) : équivalence d'exécution de LB/LBU/LH/LHU entre `runm (execute_LOAD imm rs1 rd u n)` et `exec_free (Execute.execute (Lb/Lbu/Lh/Lhu …))`, avec `rel` et `mrel`, sous les mêmes restrictions étroites que LW (mode M, `MPRV` = 0, PMP inactive, adresse alignée sur la largeur, PMA lisible, `htif_tohost_base = None`) ; extensions de signe et de zéro démontrées (`ext_signed1/2`, `ext_unsigned1/2`). Décodage de ces quatre instructions pas encore fait.
- `SailMemWrite1.v`, `SailMemWrite2.v`, `SailMemCheckedW1.v`, `SailMemCheckedW2.v`, `SailMemAccessW1.v`, `SailMemAccessW2.v` (écriture sur un et deux octets : `runm_write_ram1/2`, `runm_checked_mem_write1/2`, `runm_mem_write_ea/value1/2`, `runm_vmem_write*1/2`, **`runm_execute_STORE1`, `runm_execute_STORE2`** ; axiomes : `plat_term_write`, `match_reservation`), `SailSpecStore1.v`, `SailSpecStore2.v` (`exec_storeb`, `exec_storeh`, aucun axiome), `SailMemRelW.v` (`mrel_store1`, `mrel_store2`, aucun axiome) et `SailEquivStore1.v`, `SailEquivStore2.v` (**`equiv_SB`, `equiv_SH`** ; axiomes : `functional_extensionality_dep`, `plat_term_write`, `match_reservation`) : équivalence d'exécution de SB/SH sous les mêmes restrictions étroites que SW (mode M, `MPRV` = 0, PMP inactive, adresse alignée sur la largeur, PMA inscriptible, `htif_tohost_base = None`) ; l'octet écrit est `uint rs2 mod 2^(8n)` des deux côtés. Décodage de ces deux instructions pas encore fait.
- `SailMemPmpX.v` (`runX`, `runX_bind`, `runX_try_catch`, `runX_foreach_early`, `runG_catch_early_return_early`, aucun axiome) et `SailMemPmpTor.v` (`pmp_body`, `runX_pmp_body_nomatch/partial/match`, **`pmpCheck_first`**, aucun axiome) : première pierre de la levée de la restriction « seize `pmpcfg` à A = OFF ». `runX` lit un calcul Sail avec retours anticipés ; `pmpCheck_first` : si les entrées d'indice < k ne s'apparient pas et si l'entrée k sort par retour anticipé `r`, alors `run (pmpCheck addr width access priv) st = Some (r, st)`.
- `SailMemPmpTorM.v` (aucun axiome) : `run_pmpMatchAddr_tor` (A = 01 : `pmpMatchAddr` est pur et rend `pmp_tor_match`, grain 0), `pmp_tor_match_match` (accès entier dans `[4·préc, 4·entrée)` : `PMP_Match`) et `pmp_tor_match_no` (accès hors de l'intervalle : `PMP_NoMatch`).
- `SailMemPmpTorC.v` (aucun axiome) : **`pmpCheck_tor_allow`** (tout privilège, U compris : entrées < k à A = OFF, entrée k à A = TOR dont l'intervalle contient l'accès et dont le bit R ou W vaut 1 ⇒ `pmpCheck` rend `None`, état inchangé ; les entrées > k sont quelconques), `run_pmpCheckRWX_load/store`.
- `SailMemPmpSys.v` (aucun axiome) : **`pmpCheck_tor13_allow`**, un seul énoncé pour la configuration du système (entrées 0 et 2 à OFF, entrées 1 et 3 en TOR, 4 à 15 quelconques, tout privilège) : l'accès est accepté s'il est dans l'intervalle de l'entrée 1, ou hors de celui-ci et dans celui de l'entrée 3, avec le bit R / W de l'entrée qui le couvre ; `pmpCheck_tor_skip` (une entrée TOR qui ne couvre pas l'accès est sans effet). Il ne s'applique pas tel quel aux réglages du système : l'entrée 0 du consommateur est en TOR. L'instanciation aux deux processus passe par `pmpCheck_user_of_pmp_ok` (`SailPmpSys2.v`).
- `SailFence.v` (axiome : `functional_extensionality_dep`) : **`equiv_FENCE`, `equiv_FENCE_TSO`, `equiv_FENCEI`** (voir §5 bis). `SailDecFence.v` (aucun axiome) : `dec_FENCE`, `dec_FENCE_TSO`, `dec_FENCEI` (preuves d'une dizaine de minutes). `SailFullFence.v` (axiomes : ceux de `SailFullMem`) : **`full_FENCE`, `full_FENCE_TSO`, `full_FENCEI`**. `SailPmpSys2.v` (aucun axiome) : **instanciation aux deux processus** de `pmpCheck_user_of_pmp_ok` (réglages de docs/c4-isolation-memoire.md) : producteur `cfgP0` = 0x0B000D00, `pmpaddr0..3` = 0x800, 0xC00, 0x1000, 0x1800 ; consommateur `cfgP1` = 0x0B000D08, `pmpaddr0..3` = 0xC00, 0x1000, 0x1800, 0x4004C00. Côté spécification : `p0_data`, `p0_code`, `p1_data`, `p1_code` (`pmp_ok` accepte tout chargement de la fenêtre de code et tout chargement ou rangement de la fenêtre de données du processus). Côté Sail : `sail_p0_data`, `sail_p0_code`, `sail_p1_data`, `sail_p1_code` (`pmpCheck` accepte, sous `pmp_csr_rel` du réglage) ; `cfgP0_legal`, `cfgP1_legal` (bit haut du champ A nul). Les refus (rangement dans le code, accès hors fenêtre) ne sont pas traités ; `pmp_csr_rel` du réglage reste une hypothèse sur l'état de Sail, non démontrée comme conséquence de l'exécution du noyau.
- `SailPmpRel.v`, `SailPmpRel2.v` (aucun axiome) : **relation des CSR de PMP**. `pmp_csr_rel st cfg0 a0 a1 a2 a3` : les entrées 0 à 3 de `pmpcfg_n` / `pmpaddr_n` de Sail ont les valeurs de `PmpSpec.pmp_cfg` / `pmp_addr` et le bit haut du champ A est nul (masque WARL, décision P1) ; les entrées 4 à 15 sont quelconques. **`pmpCheck_user_of_pmp_ok`** : sous cette relation, si `PmpSpec.pmp_ok … User at_ addr sz` vaut vrai pour un chargement ou un rangement de `sz` octets (0 < sz < 2^32), `pmpCheck (Physaddr a) sz access User` rend `None`, état inchangé : les deux PMP s'accordent sur un accès permis (le refus n'est pas traité).
- `SailMemUser.v` (aucun axiome) : `run_hartSupports_S`, `run_ce_S`, **`run_satp_mode_any`** : le modèle compilé ne gère pas l'extension S (`hartSupports Ext_S` = faux), donc `satp_mode p` rend `Bare` pour tout privilège, sans hypothèse sur `satp` ni `misa`.
- `SailMemUserA.v` (axiomes : seulement `rv32d.plat_term_write` cité par les énoncés de `translateAddr`) : mode U sans MMU : `run_translateAddr_U` / `run_translateAddr_US` (chargement / rangement : adresse virtuelle étendue à 34 bits, `PBMT_PMA`, état inchangé), `run_svukte_U`, `run_is_vmem_active_P` et `run_transform_P` (tout privilège non virtuel). Reste : la chaîne d'accès (`check_pma_with_pmp_priority`, `mem_read`/`mem_write`, `execute_LOAD/STORE`) sous cette hypothèse, et le lien avec `pmp_gate` de la spécification.
- `SailMemUserL.v`, `SailMemUserL2.v` (axiomes : ceux de `SailMemAccess`, extensionnalité fonctionnelle et fonctions du modèle de `axiomes-modele.txt`) : **`runm_execute_LW_U`**, chargement LW en mode U (privilège courant User, `MPRV` = 0, pas de MMU) sous l'hypothèse `run (pmpCheck (Physaddr a) 4 (Load Data) User) st = Some (None, st)` à la place des seize `pmpcfg` à OFF ; couches `runm_checked_mem_read4_U`, `runm_mem_read4_U`, `runm_translate_and_read4_U`, `runm_vmem_read_addr4_U`, `runm_vmem_read_explicit4_U`, `runm_vmem_read4_U`. Les équivalences en mode U sont `SailEquivMemU.v`, `SailEquivMemU2.v` et `SailEquivMemUn{1,2}.v` (ci-dessous).
- `SailMemUserW.v` (axiomes : ceux de `SailMemAccessW`) : **`runm_execute_SW_U`**, rangement SW en mode U sous `run (pmpCheck (Physaddr a) 4 (Store Data) User) st = Some (None, st)` ; **`equiv_SW_U`** dans `SailEquivMemU.v` : équivalence de SW en mode U (mêmes conclusions que `equiv_SW`, `pmp_gate` accepté, hypothèses indépendantes). L'écriture des couches utilise l'adresse exacte du but : un `_` à la place de l'adresse fait diverger l'unification (`Physaddr (bits_of_physaddr ?p)` contre `Physaddr (zero_extend' 34 …)`). Restent : la relation entre les `pmpcfg_n` / `pmpaddr_n` de Sail et les CSR de la spécification, les autres largeurs en mode U, `MPRV`, les accès mal alignés et les fautes.
- `SailMemUserLd1.v`, `SailMemUserLd2.v`, `SailMemUserSt1.v`, `SailMemUserSt2.v` (engendrés par `scripts/sail-gen-user-ld.py` et `sail-gen-user-st.py`, axiomes : ceux de `SailMemLoad{1,2}` et `SailMemAccessW{1,2}`) : chaînes d'accès de un et deux octets en mode U, de `checked_mem_read` / `checked_mem_write` à `execute_LOAD` / `execute_STORE` (`runm_execute_LOAD1_U`, `runm_execute_LOAD2_U`, `runm_execute_STORE1_U`, `runm_execute_STORE2_U`), sous `pmpCheck … = None`.
- `SailEquivMemU.v` (axiomes : ceux de `equiv_LW`) : **`equiv_LW_U`**, **équivalence de LW en mode U** : mêmes conclusions que `equiv_LW`, avec le privilège courant de Sail et le mode de la machine de la spécification à User, `MPRV` = 0 et, à la place des seize `pmpcfg` à OFF, `run (pmpCheck (Physaddr a) 4 (Load Data) User) st = Some (None, st)` (établi par `pmpCheck_tor13_allow` pour la configuration du système) ; côté spécification `pmp_gate` accepté : les deux hypothèses restent indépendantes, car `rel` ne relie pas les CSR. La relation entre les `pmpcfg_n` / `pmpaddr_n` de Sail et les CSR de la spécification reste à écrire.
- `SailEquivMemU2.v` (axiomes : ceux de `equiv_LW_U`) : **`equiv_LW_U2`**, **`equiv_SW_U2`** : LW et SW en mode U avec une seule hypothèse de PMP, celle de la spécification (`pmp_gate` accepté) : l'hypothèse sur `pmpCheck` de Sail est remplacée par `pmp_csr_rel` entre les entrées 0 à 3 de Sail et `pmpcfg0` / `pmpaddr0..3` de `mpcsrs` ; `pmpCheck_user_of_pmp_ok` en tire l'acceptation côté Sail. Le refus (faute d'accès des deux côtés) n'est pas traité.
- `SailEquivMemUn1.v`, `SailEquivMemUn2.v` (engendrés par `scripts/sail-gen-user-eq.py`) : **`equiv_LB_U`, `equiv_LBU_U`, `equiv_LH_U`, `equiv_LHU_U`, `equiv_SB_U`, `equiv_SH_U`** et leurs variantes `_U2` (hypothèse de PMP de la spécification seule, avec `pmp_csr_rel`), mêmes restrictions que `equiv_LW_U`.
- `SailFullMemU.v` (engendré par `scripts/sail-gen-full-mem-u.py`, axiomes : ceux de `SailFullMem`) : **`full_X_U` et `full_X_U2`** pour les huit accès mémoire (`LB`, `LH`, `LW`, `LBU`, `LHU`, `SB`, `SH`, `SW`) : décodage du mot puis exécution en mode U, enchaînés, sous les hypothèses de `equiv_X_U` / `equiv_X_U2`.
- Portée de `rel` et de `mrel` (toutes les équivalences mémoire) : `rel` relie les registres et le pc, pas les CSR ; la PMP de Sail (`pmpcfg_n` à A = OFF) et la garde `pmp_gate` de la spécification sont deux hypothèses indépendantes ; la couverture est donc le mode M sans PMP, pas les processus utilisateur. `mrel` est unidirectionnelle (les adresses absentes de la mémoire de la spécification ne sont pas contraintes, la mémoire de `runm` est totale) : l'équivalence est conditionnelle au succès de la spécification.
- `SailMemRel.v` (`mrel`, `load_bytes_mem`, `mrel_store`, aucun axiome) : relation entre la mémoire d'octets de `runm` et celle de la spécification (les octets présents de la spécification valent ceux de `runm`) ; la valeur lue par `load_bytes` vaut `memval_nat` (si `a + n <= 2^32`) ; l'écriture 4 octets de la spécification et `memwrite` conservent la relation.
- `SailEquivMem.v` (`equiv_LW`, `lw_value` ; axiomes : `functional_extensionality_dep` et les fonctions du modèle `plat_term_write`, `load_reservation`) : **équivalence de LW** entre `runm (execute_LOAD imm rs1 rd false 4)` et `exec_free (Execute.execute (Lw rd rs1 imm))`, avec `rel` et `mrel` : sous les restrictions de `runm_execute_LW` (mode M, `MPRV` = 0, aligné, PMP inactive, PMA lisible, `htif_tohost_base = None`) et, côté spécification, `pmp_gate` accepté et `load_Z` défini (octets présents), les deux exécutions réussissent, les états finaux sont en relation et la mémoire de la spécification est inchangée. Ni mode U, ni PMP active, ni mal aligné. Le décodage est `dec_LW`.
- `SailEquivMem.v` (`equiv_SW`, mêmes axiomes) : **équivalence de SW** : sous les restrictions de `runm_execute_SW` et, côté spécification, `pmp_gate` accepté et `store_bytes 4` rendant `m2` (via `exec_storew`, `SailSpecMem.v`), les deux exécutions réussissent, `rel` est conservée et la mémoire de `runm` (`memwrite`) reste en relation (`mrel`) avec `m2`. Ce qui bloquait `exec_storew` : le `cbv` du terme monadique ne terminait pas avec `regToInt32` déplié dans la valeur écrite ; la valeur est maintenant une fonction abstraite `h`, instanciée ensuite.
- `SailMemAccessW.v` (`runm_execute_SW`, seuls axiomes du modèle : `plat_term_write`, `match_reservation`) : **restrictions exactes** : SW (`execute_STORE imm rs2 rs1 4`) ; privilège courant Machine, `mstatus.MPRV` = 0 ; adresse `rs1 + imm` alignée sur quatre octets ; seize `pmpcfg` à A = OFF ; région PMA inscriptible couvrant l'adresse physique ; `htif_tohost_base = None` ; sans CLINT. Conclusion : `RETIRE_SUCCESS`, registres inchangés, la mémoire reçoit les quatre octets de `rs2` en little-endian. Ni mode U, ni PMP active, ni mal aligné ; `MemWrite` réussit toujours (choix de `runm`) ; le lien avec la spécification (`pmp_gate`, mode U) reste à faire.
- `SailMemAccess.v` (`runm_execute_LW`, axiomes : seulement les fonctions du modèle `plat_term_write` et `load_reservation`,
  contrôlées contre `axiomes-modele.txt`) : **restrictions exactes** : LW (`execute_LOAD imm rs1 rd false 4`) ;
  privilège courant Machine et `mstatus.MPRV` = 0 ; adresse `rs1 + imm` alignée sur quatre octets ; seize `pmpcfg` à A = OFF ;
  région PMA lisible couvrant l'adresse physique ; `htif_tohost_base = None` ; sans CLINT. Conclusion : `RETIRE_SUCCESS`,
  mémoire inchangée, seul `rd` change, valeur = mot little-endian des quatre octets. Aucun chargement en mode U ni mal
  aligné ; le lien avec la spécification (`pmp_gate`, mode U, PMP active) reste à faire. Axiomes : l'énoncé cite `translateAddr`, qui
  mentionne le paramètre `rv32d.plat_term_write` (de `axiomes-modele.txt`) sans que la preuve s'en serve.

## 4 quinquies. Accès mémoire en mode U : restrictions exactes (`equiv_*_U`, `equiv_*_U2`)

`equiv_LW_U`, `equiv_SW_U` (`SailEquivMemU.v`), `equiv_LB_U`, `equiv_LBU_U`, `equiv_LH_U`, `equiv_LHU_U`, `equiv_SB_U`, `equiv_SH_U` (`SailEquivMemUn1.v`, `SailEquivMemUn2.v`) et leurs variantes `_U2` (`SailEquivMemU2.v`, `SailEquivMemUn{1,2}.v`) valent, pour la largeur de l'instruction (1, 2 ou 4 octets), sous toutes les hypothèses suivantes, et sous aucune autre :

- **Sail** : privilège courant User ; `mstatus.MPRV` = 0 (donc privilège effectif User) ; pas de MMU : le modèle compilé n'a pas l'extension S, `satp_mode` rend `Bare` pour tout privilège ; adresse `rs1 + imm` alignée sur quatre octets ; région PMA lisible (`LW`) ou inscriptible (`SW`) couvrant l'adresse physique ; `htif_tohost_base = None` ; pas de CLINT ; **la PMP de Sail accepte l'accès** : `run (pmpCheck (Physaddr a) 4 access User) st = Some (None, st)` (`_U`) ou, pour `_U2`, `pmp_csr_rel`.
- **Spécification** : mode de la machine = User ; `pmp_gate` accepte l'accès ; `load_Z` (`LW`) ou `store_bytes 4` (`SW`) défini.
- **Relation `pmp_csr_rel`** (`_U2`) : les entrées 0 à 3 de `pmpcfg_n` / `pmpaddr_n` de Sail ont les valeurs de `pmpcfg0` / `pmpaddr0..3` de la spécification, et le bit haut du champ A de chaque octet est nul (OFF ou TOR seulement, masque WARL de la spécification) ; les entrées 4 à 15 de Sail sont quelconques. La configuration du système (entrées 0 et 2 à OFF, entrées 1 et 3 en TOR) est un cas particulier ; `pmpCheck_tor13_allow` (`SailMemPmpSys.v`) la traite du côté Sail seul, sans passer par la spécification.
- **Ce qui n'est pas démontré** : le refus (faute d'accès des deux côtés) ; `MPRV` = 1 ; les accès mal alignés ; que `pmp_csr_rel` se conserve au fil de l'exécution (les écritures de CSR ne sont pas couvertes : `rel` ne relie que les registres et le pc) ; un énoncé sur un processus entier ou sur la couverture de la mémoire d'un processus.
- **Axiomes** : `functional_extensionality_dep` et des fonctions du modèle de `axiomes-modele.txt` (comme `equiv_LW`).

## 5. Compte par famille et ce qui reste

État au 2026-11-13. « Équivalence » : exécution du modèle Sail = exécution de la spécification, états en relation.
« Décodage » : mot de 32 bits ↔ instruction des deux côtés, enchaîné à l'exécution (`full_*`).

| Famille (instructions) | Équivalence | Décodage | Reste |
|---|---|---|---|
| Calcul registre-registre (10), registre-immédiat (6), décalages par immédiat (3), `LUI`/`AUIPC` (2) : 21 | 21 / 21 | 21 / 21 | — |
| Extension M : multiplications (4), divisions (2), restes (2) : 8 | 8 / 8 | 8 / 8 | — |
| Branchements conditionnels (6) | 6 / 6, cible alignée (`SailEquivJump.v`) | 6 / 6 (`full_BEQ`…`full_BGEU`, avec `rel2` et l'alignement du branchement pris) | trap d'adresse mal alignée |
| `JAL`, `JALR` (2) | 2 / 2, cible alignée, avec `snpc = spc + 4` (`SailEquivJump2.v`) | 2 / 2 (`full_JAL`, `full_JALR`, mêmes hypothèses) | trap d'adresse mal alignée |
| Chargements (5), rangements (3) : 8 | 8 / 8 (`LW`, `LB`, `LBU`, `LH`, `LHU`, `SW`, `SB`, `SH` : `equiv_LW`, `equiv_SW`, `equiv_LB`…`equiv_SH`, sous des restrictions étroites : mode M, `MPRV` = 0, PMP inactive, adresse alignée) | 8 / 8 (`full_*` : décodage et exécution enchaînés, mode M) ; en mode U : 8 / 8 en équivalence d'exécution et en décodage enchaîné (`equiv_*_U`, `equiv_*_U2`, `full_*_U`, `full_*_U2`, §4 quinquies) | refus (faute d'accès) ; `MPRV` ; mal aligné |
| `FENCE`, `FENCE.I` (2) | 2 / 2 (`equiv_FENCE`, `equiv_FENCEI`, `SailFence.v`, sous `runB` : barrière sans effet) | 2 / 2 (`full_FENCE`, `full_FENCEI`, `SailFullFence.v` ; `full_FENCE_TSO` pour le mot 0x8330000F, que Sail décode en `FENCE_TSO`) | effet de barrière non observé |
| `WFI` (1) | 1 / 1, mode Machine (`equiv_WFI`, `SailWfi.v`) | 0 / 1 | modes S et U ; écart d'attente (§5 bis) |
| `MRET` (1) | 1 / 1, mode Machine (`equiv_MRET`, `SailMretEq.v`) | 0 / 1 | mode U (trap) ; `mst_rel` en entrée (§5 bis) |
| `ECALL`, `EBREAK` (2) | 2 / 2, modes Machine et User, avec l'entrée en trap (`equiv_ECALL`, `equiv_EBREAK`, `SailTrapEq.v`) | 0 / 2 | mode S ; `mst_rel`, `mtv_rel` en entrée (§5 bis) |
| Zicsr (6) | CSR par CSR : `mscratch`, `mtval`, `mepc`, `mcause` (sous `okw_cause`), `pmpaddr0..3`, `pmpcfg0` (précondition sur la valeur écrite), mode Machine | 0 / 6 | `mtvec`, `mie`, `mstatus`, `mip`, compteurs, CSR en lecture seule, droits par privilège |
| Pas complet : fetch, interruptions | 0 | — | le `step` de la sortie Rocq est à rendre typable ; 2 à 3 semaines |

Total : 37 instructions sur 57 avec équivalence et décodage enchaîné (les 8 sauts sous les hypothèses du §4 ter), plus 2 (`FENCE`, `FENCE.I`, `full_FENCE`, `full_FENCEI` sous `runB`), plus 8 (`LW`, `LB`, `LBU`, `LH`, `LHU`, `SW`, `SB`, `SH`) avec équivalence d'exécution et décodage enchaîné (`full_*`) en mode M sans PMP ; les huit ont aussi une équivalence d'exécution en mode U sous une PMP qui accepte l'accès (§4 quinquies) : 47 sur 57 pour l'équivalence d'exécution sans CSR, plus `WFI`, `MRET`, `ECALL` et `EBREAK` : 51 sur 57 (31 sans précondition au-delà de `rel`, 19 sous précondition dont `MRET`, `ECALL`, `EBREAK`, `WFI` mode M seulement). Les 6 Zicsr sont closes CSR par CSR (tableau ci-dessus) ; il ne reste aucune instruction hors Zicsr ; le trap d'une instruction illégale n'est traité que pour l'écriture d'un CSR en lecture seule. Le compte ne change pas avec le mode U : il lève une restriction sur huit instructions déjà comptées. Le reste est estimé à
environ deux mois : trap des sauts (1 semaine), chargements et rangements
(2 à 3 semaines), Zicsr, privilégiées, traps et PMP (4 à 8 semaines), pas complet (2 à 3 semaines).


## 5 bis. Instructions restantes : obstacle et ordre d'attaque

`FENCE` et `FENCE.I` : équivalence d'exécution (`SailFence.v`) et décodage enchaîné (`SailDecFence.v`, `SailFullFence.v`) démontrés. `runB` est `run` où l'effet `Barrier` est sans effet sur l'état, comme dans la spécification (`patches/riscv-coq/0002` : `fence` et `fence.i` sont des nop). Sail décode le mot 0x8330000F en `FENCE_TSO` ; `full_FENCE` l'exclut et `full_FENCE_TSO` le traite.

Ordre du moins coûteux au plus coûteux :

| # | Instructions | Obstacle |
|---|---|---|
| 1 | `WFI` | `execute_WFI` ne lit que le privilège (et `mstatus.TW` en modes virtuels) mais rend `Enter_Wait`, pas `RETIRE_SUCCESS` : l'attente est traitée par le pas de Sail (hors `execute`), à comparer à la spécification au niveau du pas |
| 2 | `CSRRW`, `CSRRS`, `CSRRC`, `CSRRWI`, `CSRRSI`, `CSRRCI` | `rel` ne relie pas les CSR ; fonctions de lecture et d'écriture de CSR de Sail, légalisation des champs (WARL), droits d'accès par privilège ; une relation `csr_rel` entre registres du modèle et `pcsrs` de la spécification |
| 3 | `MRET` | fait en mode Machine (`SailMretEq.v`, ci-dessous) |
| 4 | `ECALL`, `EBREAK` | faits en modes Machine et User (`SailTrapEq.v`, ci-dessous) |

**`MRET` dans le cadre** (`SailMret.v`, `SailMretBits.v`, `SailMretSpec.v`, `SailMretEq.v`) : **`equiv_MRET`**, en privilège Machine des deux côtés : `execute_MRET` de Sail (`run_MRET_U`, `run_MRET_M` : écritures de `mstatus`, du privilège et de `nextPC`, tout le reste inchangé) et `Mret` de la spécification (`exec_Mret`) conservent `rel2`, `csr_rel csr_tblA` et `mst_rel` (bits MIE, MPIE, MPP, MPRV de `mstatus` face aux champs de `PrivRegs`) ; le privilège d'arrivée est celui de `MPP` des deux côtés (User ou Machine) ; `mepc` est aligné par `align_pc` côté Sail et par `set_mepc` côté spécification. Hypothèses : `mst_rel`, `MPP` dans {0, 3}, bit `MPV` (39) de `mstatus` nul (pas d'extension H), `misa` égal à `misa_coeur` (0x40101100 ; la constante valait 0x40041100 et a été corrigée : les théorèmes de décodage et `full_*` la supposent), privilège Machine. `Print Assumptions` : `functional_extensionality_dep` seulement. Non couvert : `MRET` en mode U (trap d'instruction illégale), les autres bits de `mstatus`, les écritures de `mstatus` par les instructions CSR.

**`ECALL` et `EBREAK` dans le cadre** (`SailTrap.v`, `SailTrapSpec.v`, `SailTrapEq.v`) : **`equiv_ECALL`**, **`equiv_EBREAK`**, en privilège Machine ou User des deux côtés. Côté Sail, `execute_ECALL` et `execute_EBREAK` rendent `Trap (privilège, contexte, pc)` (`run_execute_ECALL`, `run_execute_EBREAK`), puis `handle_exception` fait l'entrée en trap (`run_handle_exception`, générique en le contexte : délégation (toujours Machine : pas de mode S), `trap_handler_inner`, `catch_early_return` traité par `runG_try_catch`) : `mcause` reçoit le code, `mstatus` reçoit MPIE := MIE, MIE := 0, MPP := privilège, `mtval` := 0, `mepc` := pc, privilège Machine, `nextPC` := base de `mtvec` ; les écritures de `mtval2` et `mtinst` n'ont pas de contrepartie dans la spécification. Côté spécification, `exec_Ecall`, `exec_Ebreak` (`raiseException`) terminent par `OEarly` avec l'état finalisé (`trap_final`). La relation après le trap est celle de l'état après le pas du pc (`PC` := `nextPC`) : `rel`, `csr_rel csr_tblA`, `mst_rel`, `mtv_rel` (`uint (st mtvec) = 4 * r_mtvb`, base alignée, mode direct), privilège Machine ; `mtval` vaut 0 pour `ECALL` et pour `EBREAK` parce que `software_breakpoint_writes_xtval` est faux dans la configuration. `Print Assumptions` : `functional_extensionality_dep` seulement. Non couvert : mode S et interruptions ; pour une instruction illégale, voir le paragraphe suivant.

**Écriture d'un CSR en lecture seule** (`SailIllegalSail.v`, `SailIllegalSpec.v`, `SailIllegalEq.v`) : en privilège Machine, `run_execute_CSRReg_ro` et `run_execute_CSRImm_ro` : une écriture (`CSRRW`, `CSRRWI`, et `CSRRS`, `CSRRC` et formes à immédiat quand elles écrivent) d'un CSR dont les bits 11 et 10 valent 11 rend `Illegal_Instruction` sans rien modifier ; côté spécification, `exec_Csrrw_ro` et les cinq autres lemmes terminent par `OEarly`, cause 2, `mtval` 0. `equiv_CSRRW_ro` compose `CSRRW` avec l'entrée en trap (`equiv_illegal_trap`, `handle_exception` sur le contexte `ctx_illegal w`, `excinfo` = le mot) : mêmes relations qu'`equiv_ECALL`, sauf que la relation sur les CSR est `csr_tblN`, la table `csr_tblA` sans `mtval` : le modèle écrit le mot dans `mtval` (`illegal_instruction_writes_xtval` est vrai), la spécification 0, écart que l'ISA permet (`docs/spec-sail.md`). Hypothèse non démontrée : le `step` de Sail, qui transforme `Illegal_Instruction` en `handle_exception (ctx_illegal w)`, n'est pas dans la sortie Rocq. Mode Machine seulement ; `Print Assumptions` : `functional_extensionality_dep` et `rv32d.get_16_random_bits` (CSR `seed` dans `read_CSR`). Les mots illégaux autres que les écritures de CSR en lecture seule (décodage invalide, CSR inexistant) ne sont pas traités.

Hors des 57 : le pas complet (fetch, interruptions). Le lot suivant est le 1 et le 2 avec la relation `csr_rel` ; `pmp_csr_rel` en est le cas particulier des `pmpcfg0`/`pmpaddr0..3`.

`pmp_csr_rel` : hypothèse nommée des théorèmes `_U2` et de `SailPmpSys2.v`. Elle n'est pas démontrée pour les états que produit le noyau (ni qu'un état réel la satisfait, ni qu'elle se conserve quand le noyau écrit les CSR) ; elle est inscrite dans `tcb.md` (T2).

`SailCsr.v` (premier pas vers `csr_rel`, côté Sail seulement) : **`run_CSRRW_340`**, l'exécution de `CSRRW` sur `mscratch` (0x340) en privilège Machine : le résultat est `RETIRE_SUCCESS` et l'état où `mscratch` reçoit la valeur de `rs1` et `rd` l'ancienne valeur (`rd` = `x0` compris, `CSRWrite` sans lecture). Les calculs sur les constantes (numéro de CSR, privilège) passent par `vm_compute`, les résultats par réécriture. Axiome : `rv32d.get_16_random_bits` (liste `axiomes-modele.txt`). Restrictions : privilège Machine, `CSRRW`, `mscratch` seul ; la comparaison avec `exec_free` de la spécification et la relation `csr_rel` restent à énoncer. `WFI` : la spécification en fait un nop (sauf `TW` en mode S) et Sail entre dans un état d'attente que le pas quitte à tout moment (sortie forcée) ; la comparaison est un raffinement et non une égalité, et suppose le pas de Sail rendu typable.

`SailCsrSpec.v` et `SailEquivCsr.v` : **`equiv_CSRRW_340`**, l'équivalence de `CSRRW` sur `mscratch` entre `execute_CSRReg` de Sail et `Csrrw rd rs1 832` de la spécification (`exec_free`), en privilège Machine des deux côtés, avec `rel` et `csr_rel` conservées. `csr_rel tbl st cs` est la relation générale : pour chaque entrée de la table `tbl` (une lecture côté Sail, un champ de `PrivRegs` côté spécification), les deux valeurs sont égales ; `csr_tbl` ne contient que `mscratch`, un CSR de plus est une entrée et un cas de conservation de plus. `csr_rel` est une hypothèse des théorèmes de CSR : aucune preuve qu'un état réel la satisfait. Restrictions : privilège Machine, `CSRRW`, `mscratch` seul.

**Les six instructions sur un CSR quelconque** (`SailCsrGen.v`, `SailCsrSpecGen.v`, `SailCsrBr.v`, `SailEquivCsrGen.v`, `SailCsrInst.v`) : `run_doCSR_gen` (côté Sail), `gen_Csrrw` … `gen_Csrrci` (côté spécification) et **`equiv_CSR_reg`**, **`equiv_CSR_imm`** (`CSRRW`, `CSRRS`, `CSRRC` et leurs formes à immédiat) se démontrent une fois pour toutes ; un CSR est une *instance* : cinq calculs par `vm_compute` sur son numéro (contrôle d'accès, lecture, écriture, droits, numéro non `mip`/`sip`) et quatre obligations sur la relation (`hR` : lectures égales ; `hW` : l'écriture conserve `csr_rel` ; `hWx` : l'écriture de Sail ne touche ni les registres entiers ni le pc ; `hTbl` : la table ne dépend pas des registres entiers). Une **précondition sur la valeur écrite** (`okw`, un prédicat sur le mot que Sail écrit) est un paramètre du cadre : `hW` et `hWrite` ne valent que pour les valeurs qui la satisfont, et les théorèmes demandent que la valeur écrite (`csr_nv op lecture opérande`, quand l'instruction écrit) la satisfasse ; les CSR sans légalisation prennent `fun _ => True`. Instances démontrées : **`mscratch` (0x340)**, **`mtval` (0x343)**, **`mepc` (0x341)** et **`mcause` (0x342, sous `okw_cause`)**, les six instructions chacune (`equiv_CSR_340_reg/imm`, `equiv_CSR_343_reg/imm`, `equiv_CSR_341_reg/imm`, `equiv_CSR_342_reg/imm`), avec `csr_tblN` (quatre entrées). Pour `mcause`, `okw_cause v` dit que `uint v` est l'un des codes que `legalize_cause` accepte (0 à 9, 11, 12, 13, 15, 19, bit d'interruption à 0 ; `run_legalize_cause_ok`) ; la relation est `uint (mcause) = (r_mci << 31) | r_mcc` et l'écriture côté spécification est `wr_cause` (code = 31 bits bas, interruption = bit 31). Pour `mepc`, `SailCsrMepc.v` établit que sans `Zca` la légalisation de Sail (`legalize_xepc`, `align_pc`) efface les deux bits de poids faible (`apc`, `uint_apc`), ce qui est le `WARL` de `set_mepc` (`Z.land v (-4)`) ; la lecture est `apc (mepc)`. Les six instructions de Zicsr restent donc non comptées dans le total (elles ne sont démontrées que pour ces deux CSR, en privilège Machine).

CSR de la spécification non couverts par une équivalence (tous ont un théorème `InvM_CSR_*`, §5 sexies), et pourquoi : `mcause` (0x342) hors de `okw_cause` : **écart démontré** (`SailCsrCause.v`) : `legalize_cause` de Sail laisse l'ancienne valeur quand on écrit une interruption de code non plateforme (`legalize_cause_keeps` : 0xFFFFFFFF) ou une exception dont le code a un des bits 7 et 6 non nuls (`legalize_cause_keeps_exc` : 0xC0), alors que la spécification range sans condition le code et le bit d'interruption ; écart nommé dans `tcb.md` ; `mtvec` (0x305), `mie` (0x304), `mstatus` (0x300), `mstatush`, `menvcfg`, `mcounteren`, `misa` : champs composés et écritures légalisées ; `mip` (0x344) : lecture spéciale (`read_mip`) ; `pmpcfg0` à `3` et `pmpaddr0` à `15` : verrous et légalisation de Sail (c'est le lieu où `pmp_csr_rel` se déduirait de `csr_rel`) ; compteurs (`mcycle`, `minstret`, `mhpmcounter*`, `mhpmevent*`) : lus 0 par choix (isa-conf), `InvM_CSR_*` dans `SailInvCnt` et `SailInvHpm` ; `mvendorid`, `marchid`, `mimpid`, `mhartid`, `mconfigptr` : lecture seule, l'écriture est illégale des deux côtés (`equiv_CSRRW_ro` pour csrrw ; au niveau `InvM`, les six instructions : `SailInvRo.v`).

**PMP dans `csr_rel`** (`SailCsrPmp.v`) : `csr_tblP` a neuf entrées (les quatre octets de `pmpcfg_n`, les quatre `pmpaddr_n[0..3]`, et « `pmpcfg0` de la spécification est légal » : bits 7 à 4 de chaque octet à 0, ce que garantit `pmp_legal`). **`pmp_csr_rel_of_csr_rel`** : `csr_rel` sur `csr_tblP` donne `pmp_csr_rel` ; l'hypothèse nommée des théorèmes `_U2` et de `SailPmpSys2.v` se réduit donc à `csr_rel`. Non démontré : la conservation de ces entrées par les écritures de `pmpcfg0` et `pmpaddr0..3`. Écart de Sail à connaître : `pmpWriteCfg` masque l'octet par 0x9F, donc garde le bit L (verrou) et le bit haut de A, que `pmp_legal` (masque 0x0F0F0F0F) efface ; les deux modèles s'accordent quand l'octet écrit a ses bits 7 à 4 à 0 (la précondition « valeur légale » : `Z.land v 0xF0F0F0F0 = 0`), le cas de W sans R étant légalisé de la même façon (permissions effacées, `PMP_ClearPermissions`). `pmpWriteAddr` ignore l'écriture d'une entrée verrouillée ou dont la suivante est TOR verrouillée (précondition « non verrouillé », sur l'état : le cadre a un prédicat `okw` qui dépend maintenant de l'état). Les deux configurations du noyau (`cfgP0`, `cfgP1`) sont des valeurs légales (`KernelExit.land_cfgP`).

**`pmpaddr_n` côté Sail** (`SailVecLemmas.v`, `SailCsrPmpAddr.v`) : `run_pmpReadAddrReg` (la lecture rend `pmpaddr_n[n]`, `sys_pmp_grain` = 0) et `run_pmpWriteAddrReg` (l'écriture met `v` dans `pmpaddr_n[n]` quand l'entrée `n` n'est pas verrouillée, que l'entrée `n + 1` n'est pas une TOR verrouillée et que `uint v < 2^30`), avec `vec_access_update_dec` (lecture après mise à jour d'un vecteur). Deux faits du modèle compilé, à connaître : le cœur n'a que **4 entrées PMP** (`sys_pmp_usable_count` = 4 : une écriture de `pmpaddr4..15` est sans effet) et **`physaddr_bits` = 32** : `pmpWriteAddr` ne garde que les 30 bits bas (`subrange v 29 0`), alors que la spécification range le mot entier ; **écart nommé** pour `v ≥ 2^30`, que le noyau ne produit pas (ses valeurs vont jusqu'à 0x4004C00). Reste à faire pour l'invariant : relier ces lemmes au cadre (`csr_tblA` = `csr_tblN` plus `csr_tblP`, une entrée « le bit L de l'octet 4 est nul » pour le verrou TOR de `pmpaddr3`, lemmes de stabilité des entrées existantes) et le cas de `pmpcfg0` (boucle `pmpWriteCfgReg`).

**`pmpaddr0..3` dans le cadre** (`SailCsrInst.v`, `SailCsrPmpLock.v`) : la table `csr_tblA` réunit les quatre CSR déjà couverts et les dix entrées PMP (`csr_tblP`, dont l'entrée « le bit L de l'octet 4 est nul »). **`equiv_CSR_3B0_reg/imm` à `equiv_CSR_3B3_reg/imm`** : les six instructions sur `pmpaddr0` à `pmpaddr3`, en privilège Machine, avec `rel` et `csr_rel csr_tblA` conservées, sous une seule hypothèse sur la valeur écrite (`uint v < 2^30`, quand l'instruction écrit) : la condition « non verrouillé » se déduit de `csr_rel` (`lockfree_of_rel` : octets 0 à 3 légaux par `pmp_legal`, octet 4 par `e_pl4`). Les quatre CSR précédents conservent aussi les entrées PMP (cas ajoutés à leurs lemmes de conservation). 

**`pmpcfg0` dans le cadre** (`SailCsrInstCfg.v`, `SailCsrPmpCfg*.v`) : **`equiv_CSR_3A0_reg/imm`**, les six instructions sur `pmpcfg0`, en privilège Machine, `rel` et `csr_rel csr_tblA` conservées, sous une hypothèse sur la valeur écrite (quand l'instruction écrit : les quatre octets valent moins de 16, c'est-à-dire bits 7 à 4 nuls : ni verrou L, ni mode NA4/NAPOT) ; « non verrouillé » se déduit de `csr_rel` (`unlocked4_of_rel`). Côté Sail, `pmpWriteCfgReg` rend pour chaque octet `legal_nib` (R, W, X effacés quand W = 1 et R = 0), côté spécification `pmp_legal` ; leur égalité est vérifiée par calcul sur les 65 536 combinaisons de quatre demi-octets (`pmp_legal_nibs`). Hors précondition (verrou, mode NA4/NAPOT, écriture d'un octet verrouillé) : non couvert. **`WFI`** (`SailWfi.v`, aucun axiome) : `equiv_WFI`, en privilège Machine : `execute_WFI` de Sail rend `Enter_Wait WAIT_WFI` sans toucher un registre, la spécification retire `Wfi` sans effet. Écart nommé : Sail attend une interruption (`hart_state`, au pas suivant), la spécification continue aussitôt (l'ISA permet les deux) ; modes S et U non traités. Toutes les instructions CSR sur les CSR PMP conservent désormais `csr_tblP` ; `pmp_csr_rel` n'est pas encore un invariant du pas complet (instructions sans CSR, et CSR non couverts dont `mtvec` et `mstatus`).

**`pmpcfg0`, premier pas** (`SailCsrPmpCfg.v`) : `run_pmpWriteCfg_ok` : pour une entrée non verrouillée et un octet écrit `b` dont les bits 7 à 4 sont nuls (`uint b < 16`), `pmpWriteCfg` rend `lbyte b`, c'est-à-dire `legal_nib (uint b)` : l'octet lui-même, sauf quand W = 1 et R = 0, où R, W et X sont effacés (`PMP_ClearPermissions`) ; c'est l'octet que calcule `pmp_legal` côté spécification. Le calcul est fait pour les 16 valeurs possibles de l'octet. Reste pour `pmpcfg0` : le déroulement de la boucle `pmpWriteCfgReg` (quatre octets), la lecture `pmpReadCfgReg` (concaténation des octets), l'égalité avec `pmp_legal` sur le mot de 32 bits, une entrée de `csr_rel` qui borne `r_pmpcfg0` à 32 bits, puis les six instructions.

**`pmpcfg0`, suite** (`SailCsrPmpCfgZ.v`, `SailCsrPmpCfgReg.v`) : `pmp_legal_nibs` (côté spécification, par calcul des 65 536 combinaisons de quatre demi-octets : quand les quatre octets de `v` valent moins de 16, l'octet `j` de `pmp_legal v` est `legal_nib` de l'octet `j` de `v`, et `pmp_legal v` a ses bits 7 à 4 nuls) ; `run_pmpWriteCfgReg0` (côté Sail : la boucle de quatre itérations remplace l'octet `i` de `pmpcfg_n` par `lbyte` de l'octet `i` de `v`, si les entrées 0 à 3 ne sont pas verrouillées) ; `run_pmpReadCfgReg0` et `uint_rd_cfg` (la lecture rend la concaténation des octets 3 à 0, dont `uint` est la somme pondérée des octets). Restent : le branchement dans le cadre (instance `pmpcfg0` : lecture et écriture de `write_CSR` 0x3A0, lemmes d'état, une entrée `csr_rel` qui borne `r_pmpcfg0` à 32 bits) et les six instructions.

## 5 ter. Ce qui dépend encore de `pmp_csr_rel` (tête 2026-11-18)

`pmp_csr_rel st cfg0 a0 a1 a2 a3` (relation entre `pmpcfg_n` et `pmpaddr_n` de Sail et les champs `r_pmp*` de la spécification) se déduit
d'`InvM` (`SailInv.inv_pmp`). Elle reste une hypothèse explicite des théorèmes suivants :

- équivalences d'accès mémoire en mode U sous `pmp_gate` : `equiv_LW_U2`, `equiv_SW_U2` (`SailEquivMemU2.v`), `equiv_LB_U2`, `equiv_LBU_U2`,
  `equiv_SB_U2` (`SailEquivMemUn1.v`), `equiv_LH_U2`, `equiv_LHU_U2`, `equiv_SH_U2` (`SailEquivMemUn2.v`), les huit `full_*_U2` (`SailFullMemU.v`) ;
- accès refusés : `equiv_LW_U_fault` (`SailEquivMemUFault.v`), `equiv_LOAD1_U_fault`, `equiv_LB_U_fault`, `equiv_LBU_U_fault`
  (`SailEquivMemUFault1.v`), `equiv_LOAD2_U_fault`, `equiv_LH_U_fault`, `equiv_LHU_U_fault` (`SailEquivMemUFault2.v`),
  `equiv_STORE{4,1,2}_U_fault`, `equiv_Sw_U_fault`, `equiv_Sb_U_fault`, `equiv_Sh_U_fault` (`SailEquivMemUFaultS{4,1,2}.v`), `equiv_fetch_U_fault` (`SailEquivFetchFault.v`) ;
- lemmes PMP : `pmpCheck_user_of_pmp_ok` et ses auxiliaires `prev_rel`, `entry_nomatch_sail`, `entry_hit_sail`, `first_k` (`SailPmpRel2.v`),
  `pmpCheck_user_deny` (`SailPmpDeny.v`), `pmpCheck_user_deny_F` (`SailPmpDenyF.v`), `pmpCheck_user_of_pmp_ok_F` (`SailPmpAllowF.v`, fetch accepté), `pmpCheck_machine_of_pmp_ok` et `pmpCheck_machine_aligned` (`SailPmpAllowM.v`, mode M),
  `hp_load` (`SailInvMem.v`) ;
- lemmes de cadre : `pmp_csr_rel_frame`, `frame_nw`, `frame_prot` (`SailFrame.v`), `pmp_csr_rel_of_csr_rel` (`SailCsrPmp.v`) ;
- réglages concrets : `sail_accepts`, `sail_p0_data`, `sail_p0_code`, `sail_p1_data`, `sail_p1_code` (`SailPmpSys2.v`), `st_reset_hyps`
  (`SailReset.v`), `u_pmp_rel` (`SailResetWit.v`).

Elle n'est plus une hypothèse de `InvM_LW_U2`, `InvM_LB_U2`, `InvM_LBU_U2`, `InvM_LH_U2`, `InvM_LHU_U2`, `InvM_SW_U2`, `InvM_SB_U2`,
`InvM_SH_U2` (`SailInvMem.v`), de `InvM_LW_U_fault`, `InvM_LOAD{1,2}_U_fault`, `InvM_STORE{4,1,2}_U_fault`, `InvM_fetch_U_fault`, ni de
`InvM_exception` et `InvM_interrupt` : elle y vient d'`InvM`. Ce sont les théorèmes `InvM_*` qui se composent pour le pas complet.

**Mode M avec PMP active.** Les équivalences `equiv_LW`, `equiv_SW`, `full_*` et les `InvM_LW`, `InvM_SW` du mode M exigent toujours que les seize `pmpcfg`
aient A = OFF. Pour une PMP quelconque en mode M : `pmpCheck_machine_aligned` (accès aligné, sous `pmp_csr_rel`, `unlocked4`, `pmp_hi_off`), les chaînes
`SailMemMachLd1/2`, `SailMemMachSt1/2`, `SailMemMachL4`, `SailMemMachW4`, les équivalences `equiv_{LW,LB,LBU,LH,LHU,SW,SB,SH}_P` (`SailEquivMemP`,
`SailEquivMemPn1/2`) et `InvM_X_P` (hypothèse `pmpCheck … Machine = Some (None, st)`) ou `InvM_X_P2` (hypothèse `pmp_hi_off st` seule ; `pmp_csr_rel` et
l'absence de verrou viennent d'`InvM`) pour les huit accès (`SailInvMemP.v`) ; `SailFullMemP.v` (engendré par `scripts/sail-gen-full-mem-p.py` ; axiomes : `functional_extensionality_dep` et les fonctions du modèle, comme `SailFullMem`) : `full_{LB,LH,LW,LBU,LHU,SB,SH,SW}_P`, décodage du mot puis exécution en mode M sous deux hypothèses PMP, une par côté : `pmpCheck … Machine = Some (None, st)` côté Sail et `pmp_gate … = true` côté spécification (comme `full_X_U`), avec la région PMA (`matching_pma_region`, lisible ou inscriptible), `is_aligned_paddr`, `st htif_tohost_base = None`, `MPRV` = 0, `mrel` et `load_Z`/`store_Z` ; **reste le cas non aligné en mode M**, hors de tous les théorèmes mémoire (hypothèse d'adresse alignée). Sous `InvM` aucune entrée PMP n'est verrouillée, donc un accès aligné n'est jamais refusé en mode M ; pour un accès non aligné, `sys_misaligned_allowed_within_exp` est nul dans le modèle et `split_misaligned` coupe l'accès en morceaux (un `pmpCheck` par morceau) ou le laisse entier (`CannotSplit` : un seul `pmpCheck` sur toute l'étendue, qui refuse même en mode M sur un recouvrement partiel d'entrée), selon la PMA de la région (`check_pma_with_pmp_priority`, `pmaCheck`). L'énoncé demanderait de modéliser `pmaCheck` pour les régions du cœur (`pma_regions`) et le traitement du mal aligné côté spécification : non fait, lacune nommée.

## 5 quater. Rejeu de la tête 47d072c (pc2, 2026-11-17)

Vert : `EXIT=0`. Compilation des 248 modules de `proofs/sail` (`~/pbuild.py`, ordonnanceur parallèle), puis `scripts/sail-proof.sh` avec `REUSE=1` (1 243 s) :
7 théorèmes d'équivalence, `equiv_BTYPE`, `equiv_JAL` et `equiv_JALR` ; 183 lemmes de décodage et de ponts clos ; la preuve de chacun des 37 `full_*` n'ajoute aucun
axiome à son énoncé ; les 68 fonctions du modèle sont toutes de sorte `Type` ; équivalences et `full_*` des huit accès mémoire ; 153 théorèmes d'invariant, de
`mtvec`, de `mstatus` et des suites (153 impressions d'axiomes) ; le modèle faussé est refusé.

Axiomes par nom : `functional_extensionality_dep` et les 68 fonctions `rv32d.*` de `proofs/sail/axiomes-modele.txt` (4 d'entre elles apparaissent dans les énoncés d'invariant).

Limite : les modules n'ont pas été compilés en une seule passe depuis zéro : ils l'ont été en plusieurs reprises de l'ordonnanceur dans la soirée (les passes précédentes avaient
échoué sur `SailInvMsCsr`, puis sur l'ordre des modules `SailDec_*` et `SailFull_*`), la dernière ne reconstruisant que les six modules restants. Le journal est
`~/replay-head8.log` sur pc2. Un rejeu depuis zéro, en une passe, de la tête reste à faire.

## 5 quinquies. Rejeu en une passe de la tête 98e5f55, clone neuf (pc2, 2026-11-18)

Vert : `EXIT=0`, 5 127 s (85 min). `scripts/sail-replay-neuf.sh` depuis un paquet git de la branche, clone neuf sans `.vo` ni journal de preuve, seuls les étapes 1 à 3 de
`sail-proof.sh` (sources de Sail, sortie Rocq, bibliothèques, modèle compilé) reprises d'un rejeu antérieur, `JOBS=3`, 10 Go virtuels au plus par module, `ulimit -c 0`.
Les 255 modules de `proofs/sail` sont construits dans cette seule invocation (255 `.vo`, aucun `Admitted`) ; puis les contrôles de `scripts/sail-proof.sh` : 7 théorèmes
d'équivalence, `equiv_BTYPE`, `equiv_JAL`, `equiv_JALR` ; 183 lemmes de décodage et de ponts clos ; chacun des 37 `full_*` sans axiome ajouté à son énoncé ; équivalences et
`full_*` des huit accès mémoire ; **201 théorèmes d'invariant, de `mtvec` et de `mstatus`** ; le modèle faussé est refusé.

Axiomes par nom (sur les 201 impressions d'invariants : 157 avec axiomes, 44 clos) : `functional_extensionality_dep` et quatre fonctions du modèle, `rv32d.get_16_random_bits`,
`rv32d.load_reservation`, `rv32d.match_reservation`, `rv32d.plat_term_write` (les 68 fonctions `rv32d.*` de `proofs/sail/axiomes-modele.txt` sont toutes de sorte `Type`).

Limite : ce rejeu porte sur la tête 98e5f55. Les fichiers ajoutés ensuite (`SailPmpAllowM`, `SailFetchOkM`, `SailMemMach*`, `SailEquivMemP*`, `SailInvMemP`, `SailDecCls`, `SailDecIll*`) n'ont
été compilés qu'isolément et ne sont pas dans ce rejeu. Le journal est `~/replay-neuf-98e5f55/replay.log` sur pc2.

## 5 sexies. Jonction décodage → classe (2026-11-19)

**Démontrée, sans axiome** : `SailDecJunction.decode_junction_thm` (`decode_junction` de `SailDecCls.v`) : pour tout mot `w`, `encdec_backwards w` rend, sans changer l'état, une instruction de la classe `class_ast`
(calcul, chargements et rangements d'un, deux ou quatre octets, branchements, sauts, CSR de tout numéro, `ECALL`, `EBREAK`, `MRET`, `SRET`, `WFI`, `FENCE`, `FENCE.I`, ou `ILLEGAL`).
Les 128 valeurs de l'opcode se partagent entre 117 opcodes qu'aucune instruction traitée n'utilise et 11 opcodes traités.

- **Opcodes non traités** : `SailDecAll.ill_all` (engendré par `scripts/sail-gen-dec-all.py`) : `encdec_backwards w = ILLEGAL w`, en une seule preuve : préambule `pre` (64 s), saut des quelque 2 000 clauses
  par `eapply` d'un lemme `skip_block'` (34 s ; `rewrite` reparcourait tout le terme à chaque clause), 80 lemmes « le décodeur d'opérande réussit quand son `_matches` est vrai » et quelques lemmes « la fonction de validité
  rend faux » pour les clauses d'extensions absentes. Mesure : 4 min et 5,2 Go résidents pour les 117 opcodes. La première méthode, une cellule par opcode, coûtait 4 à 6 min et 5,4 Go chacune
  (soit environ 8 h) et échouait par manque de mémoire sur pc2 ; elle est supprimée.
- **Opcodes traités** : `SailDecH_<XX>.v` (engendrés par `scripts/sail-gen-dec-handled.py`, outils dans `SailDecHLib.v`) : un parcours par opcode qui ne se sépare qu'aux clauses du même opcode (le bloc rend `None` :
  la chaîne continue ; le bloc rend `Some X` : `X` est de la classe). Mesure : 2 min 10 s à 3 min 5 s et 5 Go par opcode, soit environ 30 min pour les 11 (la couverture par cellules fines en aurait demandé 163, environ 14 h).
  `SailDecJunction.v` assemble les 128 valeurs (1 s).
- **CSR inconnus** : pour tout numéro que la spécification ne connaît pas (`csr_exists` faux, 3 967 numéros), `SailCsrUndef.csr_undef_check` (sans axiome ; engendré par `scripts/sail-gen-csr-undef.py`) : le contrôle d'accès de Sail refuse en mode Machine ;
  `SailCsrUndefTrap.InvM_CSR_undef_{reg,imm}` : trap illégal des deux côtés et `InvM` conservé. 192 numéros que `is_CSR_accessible` mentionne ou que ses tranches atteignent sont traités un par un par calcul (6 s), les 3 775 autres par un lemme d'ensemble (7 s).
- **Ce que la classe ne dit pas** : `class_ast` accepte tout numéro de CSR ; des 129 numéros que la spécification connaît, 120 ont un `InvM_CSR_*`, dont les 87 de `mhpmcounter3..31`, `mhpmcounterh3..31` et `mhpmevent3..31` (`SailInvHpm.v`, engendré par `scripts/sail-gen-inv-hpm.py` : `sys_writable_hpm_counters` est nul, l'écriture de Sail ne change rien, la spécification lit 0 et ignore ; 2 min 30 s, 1,3 Go) ; 8 autres sont faits : `mvendorid`, `marchid`, `mimpid`, `mhartid`, `mconfigptr` (0xF11 à 0xF15, `SailInvRo.v` engendré par `scripts/sail-gen-inv-ro.py` : `InvM_CSR_<hex>_w_{reg,imm}` pour l'écriture, trap illégal des deux côtés, et `InvM_CSR_<hex>_r_{reg,imm}` pour la lecture seule, csrrs/csrrc avec rs1 = x0 ou imm = 0 ; 6 s) et `mcounteren`, `menvcfg`, `menvcfgh` (0x306, 0x30A, 0x31A, `SailInvCntK.v` engendré par `scripts/sail-gen-inv-cntk.py` : variante de `SailCsrGen` dont le contrôle d'accès dépend de l'état, `InvM_cntK_reg/imm` sous `st misa = misa_coeur` que `InvM` donne, car le contrôle passe par `currentlyEnabled Ext_U` ; `legalize_mcounteren` écrit toujours 0, `legalize_menvcfg` est sans état dans notre configuration : neuf extensions absentes ; 45 s) ; `mstatush` (0x310, `SailInvMsh.v` engendré par `scripts/sail-gen-inv-msh.py`, 6 s) : sous `InvM` (mstatus propre, MPP = 0 ou 3, `misa = misa_coeur`, `K310_of_InvM`) l'écriture de Sail `legalize_mstatus o {v, bas(o)}` rend exactement `o` (`legal_X_eq` : les bits 3, 7, 11, 12, 17 et 21 sont ceux de `o`, les autres nuls par `leg_clean`), donc aucun registre ne change, y compris `mstatus` (`wst310_same`) ; `InvM_cntK2_reg/imm` reprend `InvM_cntK_reg/imm` avec `hWrite` et `hFr` sous la précondition `K310` ; **les 129 CSR connus de la spécification ont tous un théorème `InvM_CSR_*`** (conservation de l'invariant `InvM` en privilège Machine, et non équivalence : `rel` n'y est pas énoncée et les valeurs lues, compteurs et `mip` en tête, ne sont pas comparées) ; `SRET` (décodé, puis refusé à l'exécution : `SailInvIllegal.InvM_SRET` en mode Machine, `InvM_illegal_trap` en est le cœur ; `SailInvSretU.InvM_SRET_U` en mode U, avec `InvM_illegal_trap_P` pour un privilège Machine ou User) ; `FENCE`, `FENCE_TSO` et `FENCEI` (`SailInvFence.InvM_FENCE`, `InvM_FENCE_TSO`, `InvM_FENCEI`, sous `runB` comme `SailFence` : l'état est inchangé) ;
  la jonction n'établit pas que l'exécution de chaque classe est couverte pour toutes les valeurs des champs (les `InvM_*` portent leurs hypothèses propres).
- **Nature de `decode_junction_thm`** : preuve de couverture. `class_ast ILLEGAL` est vrai : un mot valide décodé à tort en `ILLEGAL` satisfait donc la conclusion. Ce que la jonction exclut est une instruction hors de la classe fermée par les constructeurs listés. La réciproque (un mot que la spécification accepte n'est pas décodé en `ILLEGAL`) est démontrée instruction par instruction par les `dec_*` et `full_*` : les 37 instructions de calcul, de branchement et de saut, les 8 accès mémoire, `FENCE`, `FENCE.TSO` et `FENCE.I` (le décodage de Sail rend l'instruction attendue pour tous les champs). Elle ne l'est pas pour `CSR*`, `ECALL`, `EBREAK`, `MRET`, `SRET` et `WFI` : lacune nommée.
- **Assemblage d'un pas : non démontré.** Aucun théorème ne consomme `class_ast` : `decode_junction_thm` donne la classe, les `InvM_*` donnent la conservation classe par classe, mais « pour tout mot, un pas complet de Sail conserve `InvM` » n'est pas énoncé. Il demanderait, par classe : (i) le lien entre le décodage de Sail et celui de la spécification pour tout mot de la classe (`dec_*` : présent pour calcul, branchements, `JAL`, `JALR`, accès mémoire, `FENCE*` ; absent pour `CSR*`, `ECALL`, `EBREAK`, `MRET`, `SRET`, `WFI`) ; (ii) le traitement des cas hors des hypothèses des `InvM_*` : cible de saut non alignée, accès non aligné ou refusé, Zicsr hors mode Machine, valeur écrite hors des conditions d'écriture (`okw_cause`, `pmpaddr` sous 2^30, `MPP`), `WFI` hors mode Machine ; (iii) le contexte d'exception du `step`, absent de la sortie Rocq. Aucun des trois n'est fait. La table de [sail-theoremes-tete.md](sail-theoremes-tete.md) donne, classe par classe, ce qui est couvert et sous quelles hypothèses.
- **`WFI` et Zicsr en mode U** : `InvM_WFI` n'existe qu'en mode Machine (hors Machine : non énoncé) ; tous les `InvM_CSR_*` exigent le privilège Machine (un Zicsr en mode U, refusé des deux côtés par un trap illégal, n'a pas de théorème). Lacunes nommées.
- **Rejeu** : ces modules (une quinzaine de fichiers, environ 45 min de calcul à 5 Go) sont dans `scripts/sail-proof.sh` ; ils n'ont pas encore été rejoués en une passe (clone neuf). S'y ajoutent, par ordre d'ajout, `SailFullMemP` (10 min, 3 Go), `SailInvHpm` (2 min 30 s, 1,3 Go), `SailInvRo` (6 s), `SailInvSretU`, `SailInvFence` (1 s chacun), `SailInvCntK` (45 s, 2 Go) et `SailInvMsh` (6 s) ; mesurés isolément sur le poste local, sous le garde mémoire `scripts/rocq-guard.py`.

## 5 septies. Le pas de la famille de calcul en mode Machine (2026-11-19)

**Fichiers** (nouveaux, au-dessus de la candidate e78395e, non rejoués) : `SailFetchLink.v`, `SailFetchLinkM.v` (lien du fetch), `SailStepFrame.v` et `SailStepFrameA.v` (engendré par `scripts/sail-gen-step-frame.py`) : `nextPC` conservé par `execute` des 29 instructions de calcul côté Sail ; `SailStepSpec.v` : le même cadre côté spécification (`pc`, `nextPc`, CSR, mode, mémoire) ; `SailStepSpecRun.v` : `spec_step_compute` ; `SailStepA.v` : `sail_step` et `sail_step_compute_M` ; `SailStepWit.v` : le témoin.

**Les deux fonctions du « pas »**. Côté Sail : `SailStepA.sail_step`, **transcrite à la main** (voir ci-dessous). Côté spécification : `run1 RV32IM` de `riscv.Platform.Run` interprété par `exec_free` (c'est le chemin instruction de `SpecExec.exec_step false` ; `irq_takenB` est le chemin interruption, hors énoncé).

**Énoncé** (`sail_step_compute_M`) : sous les hypothèses de `fetch_link_M` (`InvM`, `rel`, `mrel`, privilège Machine, `pc` aligné sur 4, `htif_tohost_base` vide, `pmp_hi_off`, régions PMA exécutables et alignées pour les deux moitiés, `pmp_gate Fetch`, `isXAddr4B`, `load_Z = Some z`), plus `snpc s = spc s + 4` (invariant de la spécification, pas conséquence de `rel`), `z mod 4 = 3` (pas de Zca), `forall w, uint w = z -> fam_compute w` et, **hypothèse explicite Zicfilp**, `eq_vec (st elp) (landing_pad_bits_backwards LP_EXPECTED) = false` (le cœur n'attend pas de landing pad) : il existe `st''` et `s''` tels que `runm sail_step (st, mem)` rend `st''` sans toucher la mémoire de Sail, `exec_free (run1 RV32IM) s = ONormal tt s''`, `rel st'' s''`, `snpc s'' = spc s'' + 4`, `InvM st'' (mpcsrs s'')` et la mémoire de la spécification est inchangée. Dépendances : `fetch_link_M`, `InvM_decexec_compute`, `frz_decexec_compute`, `dec_compute`, `spec_step_compute`.

**Nouvel écart de confiance : `sail_step` n'est pas engendrée par Sail.** C'est une transcription à la main de `model/postlude/step.sail` de sail-riscv 0.16 (commit e5acebb04ff573e93203596486b831a5974117c3) : `try_step`, ligne 281 (prologue `minstret_increment = should_inc_minstret(cur_privilege)`) et lignes 363 et 377 (`tick_pc`, incrément de `minstret` si retiré) ; `run_hart_active`, ligne 148 (`ext_fetch_hook(fetch())`) et lignes 192 à 221 (branche `F_Base` : `ext_decode`, test du landing pad, `nextPC = PC + 4`, `execute` avec une redirection `ExecuteAs`). Le texte Sail d'origine est en commentaire au-dessus de chaque morceau de `SailStepA.v` pour une relecture ligne à ligne. La fonction `try_step` n'est pas dans la sortie Rocq (non typable). Ce que la transcription **omet** (elle n'égale `try_step` que si ces points sont sans effet ou ne se produisent pas) : (1) `ext_pre_step_hook` et `update_mip` (l. 270 et 273 ; `update_mip` écrit `mip`, registre non protégé) ; (2) l'état d'attente `HART_WAITING` (`hart_state = HART_ACTIVE` supposé) ; (3) les triggers (`find_highest_priority_pending_trigger`, `match_memory_trigger_before` pour l'adresse et pour l'instruction, `prevent_reentrance`, `match_icount_triggers`, `update_triggers`) ; (4) les interruptions (`dispatchInterrupt`, `Step_Pending_Interrupt`, `handle_interrupt`, l. 130 à 133) : supposées non prises ; (5) tout fetch en erreur, le fetch compressé, et tout résultat d'exécution autre que `Retire_Success` (trap, instruction illégale, attente, extensions) : la transcription ne fait rien dans ces cas alors que `try_step` agit ; (6) la branche du landing pad (exclue par l'hypothèse `elp`) ; (7) les fonctions d'observation sans effet sur l'état architectural (`sail_instr_announce`, `fetch_callback`, `print_log_instr`, `pc_write_callback`, `instret_callback`, `dispatch_events`, `clear_written_event_index`, `rvfi_*`, `ext_post_step_hook`) et le `tick_clock` de la boucle `loop` (qui incrémente `mcycle` et `mtime` : hors de `try_step`).

**Landing pad (Zicfilp).** Hypothèse explicite de l'énoncé : `InvM` ne contraint pas le registre `elp`. L'état du reset la satisfait : `elp` y vaut `NO_LP_EXPECTED` (`SailStepWit.step_wit_M` instancie le théorème à cet état).

**`minstret` : écart ouvert Sail ↔ spécification, démontré.** Sail l'incrémente dans `sail_step` quand `minstret_increment` (calculé à l'entrée par `should_inc_minstret` : `mcountinhibit.IR` nul et filtre de `minstretcfg` du privilège) ; la spécification n'a pas de compteur : elle lit 0 et ignore l'écriture (écart volontaire du cœur, [tcb](tcb.md)). `minstret` n'est pas un registre protégé : ni `rel` ni `InvM` ne le voient, et `sail_step_compute_M` ne compare aucun compteur. **Fait établi** (`SailStepMinstret.minstret_gap`, `pro_true`, sans hypothèse, depuis l'état du reset) : `should_inc_minstret` y est vrai (`mcountinhibit` et `minstretcfg` nuls ; `mcountinhibit` est « non supporté » dans `config-coeur.json`, mais `should_inc_minstret` lit le registre de Sail, nul au reset), donc après le pas de `addi x1, x0, 1` le registre `minstret` de Sail vaut 1 ; la lecture du CSR 0xB02 côté Sail (`read_CSR`, `SailInvCnt.mB02_hRead`) rend ce registre : elle rend 1 ; la spécification rend 0 (`mB02_hGet`, `lookupCSR 2818 = MInstRet`). **Contre-exemple concret** : `addi x1, x0, 1` puis `csrrs rd, minstret, x0` depuis le reset : `rd` vaut 1 côté Sail et 0 côté spécification (les états finaux ne sont pas en relation). Ce n'est pas exclu par la configuration du cœur : c'est un écart réel, que `SailInvCnt` ne couvre que par la conservation de `InvM` (« valeur lue non comparée »). Les tests de recoupement d'isa-conf (arch-tests, programmes aléatoires) ne lisent pas ces compteurs ; leur concordance ne le dément pas.

**Recoupement des compteurs au simulateur (2026-11-19, `verif/sail/compteurs.S`).** Quinze cas lancés par `scripts/arch-test.sh` (`EXTS="" EXTRA=verif/sail/compteurs.S`, avec `SAIL`, `SPEC_RUN`), sur le modèle Sail officiel 0.16 (`sail_riscv_sim`, configuration du cœur), la spécification extraite de Coq, le matériel (Verilator, Verilog engendré du clone d138237 = isa-conf2 lot C) et QEMU. Valeurs lues, Sail / spécification / matériel : cas 1 (écart entre deux `csrr minstret` séparés de deux `nop`) **3** / 0 / 0 ; cas 2 (idem `mcycle`) **2** / 0 / 0 ; cas 3 et 4 (`minstret`, `mcycle` lus 0 ?) non / oui / oui ; cas 5 (`minstret` := 0x1234 puis lu) **0x1234** / 0 / 0 ; cas 6 (`mcycle` := 0x1234 puis lu) **0x1235** / 0 / 0 ; cas 15 (`csrw minstret, x0 ; addi ; csrr minstret`) **1** / 0 / 0, le contre-exemple de `minstret_gap` ; la spécification et le matériel s'accordent partout. QEMU compte lui aussi (valeurs de plusieurs milliers, dont le point de départ n'est pas celui de Sail) : les deux simulateurs de référence implémentent les compteurs, pas le cœur. **Moitiés hautes** : `minstreth`, `mcycleh` lus 0 par tous les modèles pour ces programmes courts (cas 9 et 10), mais **une écriture de -1 y est acceptée par Sail et QEMU** (relues 0xffffffff, cas 7 et 8) et ignorée par la spécification et le matériel (relues 0) : même écart, caché par l'absence de compte jusqu'à 2^32. **Compteurs hpm** : pas d'écart. Sail lit 0 aux cas 11 à 14, y compris après avoir écrit `mhpmevent3` := 1 (relu 0) : avec `base.writable_hpm_counters` nul, `write_mhpmevent` et `write_mhpmcounter` ne font rien (`counters.sail`, gardes sur `sys_writable_hpm_counters`), aucun événement n'est sélectionnable, aucun incrément n'existe ; QEMU, qui les implémente, lit autre chose (cas 13 et 14). `mcycle` était déjà dans le catalogue des écarts (`ecarts-isa.S`, cas 41 : « Sail compte »). Aucune correction n'est faite : implémenter `minstret` et `mcycle` dans le cœur, ou configurer Sail autrement, est une décision de l'utilisateur ; l'écart reste ouvert.

**Témoin** (`SailStepWit.step_wit_M`) : à l'état du reset (`st_m`, pc = 0, région PMA exécutable, PMP éteinte), avec les quatre octets de `addi x1, x0, 1` (0x00100093) à l'adresse 0 des deux mémoires, toutes les hypothèses sont vraies ensemble et le théorème s'instancie.

**Ce qui reste hors de l'énoncé** : toute autre famille que le calcul ; le mode U (le pas de la famille de calcul n'y est pas énoncé : lien de fetch `fetch_link_U` non composé) ; le `pc` non aligné sur 4, le fetch refusé et les traps ; le fetch compressé ; les interruptions, triggers et l'attente (ci-dessus).

**Famille (C) : FENCE, FENCE.TSO, FENCE.I** (`SailStepC.sail_step_fence_M`, `SailStepRunB.v`, témoin `SailStepWitC.step_wit_fence_M` : `fence` = 0x0000000F au pc de reset). Même énoncé que `sail_step_compute_M` pour un mot de `fam_fence`, avec l'interprète `runmB` (`runm` où l'issue `Barrier` est sans effet : `runm_to_runmB` ramène le fetch, `runB_to_runmB` les morceaux sans mémoire). La barrière ne change aucun registre : l'état après `execute` est celui d'avant des deux côtés (`dec_fence`, `spec_fence_exec`), sans cadre de `nextPC`. Mêmes hypothèses (dont `elp`) et mêmes omissions que la famille de calcul ; `minstret` s'incrémente de même.

**Famille (B) : branchements, JAL, JALR** (`SailStepB.sail_step_jump_M`, `InvM_decexec_jump`, témoin `SailStepWitB.step_wit_jump_M` : `jal x1, 8` = 0x008000EF au pc de reset). Même schéma, pour un mot de `fam_jump`, avec `jump_hyp` (cible d'un branchement pris, de JAL ou de JALR alignée sur 4 : hypothèses de `InvM_decexec_*` ; un saut désaligné n'est pas couvert) et `snpc s = spc s + 4`. Le pas de Sail écrit `nextPC = PC + 4` avant `execute` ; le saut pris le remplace par la cible, que `tick_pc` recopie dans `PC` ; côté spécification `setPC` règle `nextPc` et `endCycleNormal` le recopie dans `pc` : `rel2` porte l'égalité. **Non énoncé pour cette famille** : la mémoire de la spécification inchangée (pas de lemme de cadre pour l'exécution d'un saut, dont la branche d'exception de cible désalignée n'est pas exclue structurellement) et la valeur de `minstret` après le pas (pas de cadre de `minstret` pour `jump_to` et `try_catch`) ; le pas l'incrémente comme pour la famille de calcul (écart `minstret_gap`).

**Famille (D), `LW` en mode Machine** (`SailStepLW.sail_step_lw_M`, `SailStepSpecMem.v`, témoin `SailStepWitD.step_wit_lw_M` : `lw x1, 0(x0)` = 0x00002083 au pc de reset, qui relit sa propre instruction). Même schéma, pour un mot `lw rd, imm(rs1)` lu par le fetch, avec `lw_hyp` (les hypothèses de `InvM_decexec_LW_M` : `MPRV` nul, adresse alignée sur 4, région PMA lisible, `pmp_gate` en exécution, `load_Z` réussi). Côté Sail, l'exécution lit la mémoire sous `runm` et son état final est explicite (`runm_lw_explicit` : `sset st (ridx rd) data`, mémoire inchangée), d'où `nextPC` inchangé sans cadre structurel (l'exécution d'un chargement contient des branches d'exception qui écrivent `nextPC`). Côté spécification, `SailStepSpecMem` : un chargement qui réussit ne change ni `pc`, ni `nextPc`, ni la mémoire (`exec_free_nwfm`). **Non énoncé** : la valeur de `minstret` après le pas ; les autres accès (LB, LH, LBU, LHU) se traitent de même (non faits : « mécaniques ») ; SW est fait (ci-dessous) ; SB et SH se traitent de même (non faits).

**`SW` en mode Machine** (`SailStepSW.sail_step_sw_M`, cadre `SailStepSpecMem.exec_free_nwfs`, témoin `SailStepWitE.step_wit_sw_M` : `sw x0, 0(x0)` = 0x00002023 au pc de reset, qui écrase sa propre instruction). Même schéma que `LW`, avec `sw_hyp` (celles de `InvM_decexec_SW_M` : `MPRV` nul, adresse alignée sur 4, région PMA inscriptible, `pmp_gate` en rangement, `store_bytes` réussi vers `m2`). L'état de Sail est inchangé par le rangement (`InvM_decexec_SW_M` le dit : `(st, mem')`), donc `nextPC` aussi ; la mémoire de Sail devient `mem''` et la conclusion donne `mrel mem'' (getMem s'')`. Côté spécification, un rangement qui réussit ne change ni `pc`, ni `nextPc`, ni les CSR. **Non énoncé** : les adresses exécutables de la spécification après le rangement (invalidées par `exec_store` : un fetch ultérieur sur ces octets rend OStuck côté spécification ; non étudié ici), la valeur de `minstret`.
