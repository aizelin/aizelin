# Sail ↔ spécification : théorèmes de tête et lacunes nommées (pour la relecture contradictoire)

Liste exacte de ce que démontre `proofs/sail/` pour la relecture contradictoire, avec ce qui n'est pas démontré. Contexte et méthode : [spec-sail-preuve-cadrage.md](spec-sail-preuve-cadrage.md) ; place dans la base de confiance : [tcb.md](tcb.md) (T2).

**Français** · [English](sail-theoremes-tete.en.md)

## 1. Où lire la liste exacte

| Fichier | Contenu |
|---|---|
| `proofs/sail/theoremes-tete.tsv` | une ligne par théorème de tête (764 lignes) : nom, fichier de définition, nombre d'axiomes, axiomes par nom |
| `proofs/sail/theoremes-tete-enonces.txt` | l'énoncé complet de chacun, tel que Rocq l'imprime (`Check`) : **toutes les hypothèses y figurent** ; c'est la référence, les résumés ci-dessous n'en tiennent pas lieu |

Les noms sont exactement ceux que `scripts/sail-proof.sh` soumet à `Print Assumptions` (blocs « invariants », accès mémoire, traductions mémoire, décodage et décodage enchaîné de chaque instruction) ; `scripts/sail-liste-theoremes.py gen DIR` les relit dans le script et écrit les deux fichiers sources, `… tsv` assemble les résultats. Les deux fichiers sont engendrés par Rocq sur un état des `.vo` construit depuis la tête indiquée dans le journal du dépôt ; ils ne sont pas rejoués par `sail-proof.sh`.

## 2. Axiomes

Sur la liste de 764 théorèmes : 177 sont clos (aucun axiome) ; 587 dépendent d'axiomes, tous de deux sortes : `functional_extensionality_dep` (axiome standard de Rocq, 551 théorèmes) et des fonctions du modèle Sail laissées axiomatiques, `rv32d.*`. Les 68 fonctions du modèle (53 d'arithmétique flottante `riscv_f16*`, `riscv_f32*`, `riscv_f64*`, conversions comprises, plus `get_16_random_bits`, `plat_term_write`, `load_reservation`, `match_reservation`, `cancel_reservation` et dix autres) figurent toutes parmi les dépendances d'au moins un théorème, parce que les énoncés mentionnent le type d'état `sstate` ; ce sont des déclarations sans hypothèse sur leur comportement, toutes de sorte `Type` (liste exacte : `proofs/sail/axiomes-modele.txt`, contrôlée par `sail-proof.sh`). Aucun `Admitted`. La colonne `axiomes` du TSV donne l'ensemble exact de chaque théorème. Les théorèmes `InvM_decexec_*` et leurs mots témoins (§6) portent les mêmes axiomes que les `full_<I>` : `functional_extensionality_dep` et les 68 fonctions du modèle ; dans `SailDecExecWit`, `st_wit_InvM`, `s_wit_rel2` et `wit_mem_partial_U` sont clos, `wit_decexec_{BEQ,JAL,JALR}` portent ceux des théorèmes qu'ils instancient et n'en ajoutent aucun.

## 3. Familles de théorèmes et hypothèses

« `InvM` » est l'invariant `SailInvMs.InvM` (relation Sail/spécification des CSR, `mstatus` propre, `misa` du cœur, `MPP` légal, bit `TW`) ; `Inv` en est la partie sans `mstatus` propre.

| Famille | Fichiers | Théorèmes (voir le TSV) | Hypothèses principales (énoncés complets : voir `theoremes-tete-enonces.txt`) |
|---|---|---|---|
| Jonction décodage → classe | `SailDecJunction`, `SailDecAll`, `SailDecCls`, `SailDecH_*` | `decode_junction_thm`, `ill_all` | aucune : pour tout mot, `encdec_backwards` rend une instruction de la classe traitée ou `ILLEGAL`. **Preuve de couverture** : `class_ast ILLEGAL` est vrai, un mot valide décodé à tort en `ILLEGAL` la satisfait ; la réciproque est dans `dec_*` (§ ci-dessous), pas pour `CSR*`, `ECALL`, `EBREAK`, `MRET`, `SRET`, `WFI` |
| Décodage et décodage enchaîné | `SailDec_*`, `SailFull_*`, `SailDecFence`, `SailFullFence` | `dec_<N>`, `full_<N>` (37 instructions, les 8 accès mémoire, `FENCE*`) | le décodage de Sail rend l'instruction attendue pour tous les champs (donc jamais `ILLEGAL`) ; exécution sous les hypothèses des `equiv_*` de l'instruction |
| Équivalence d'exécution (calcul, branchements, sauts, accès mémoire, FENCE) | `SailEquiv*`, `SailJump*`, `SailFence` | `equiv_<I>` | `rel st s` ; sauts : cible alignée ; accès mémoire : adresse alignée, `MPRV` = 0, pas de MMU, PMP (OFF, TOR ou `pmp_gate`), mode M sans PMP, U sous PMP acceptante, M sous PMP quelconque (`_P`) ; `FENCE*` sous `runB` |
| Conservation de `InvM` par classe | `SailInv*`, `SailInvNoncsr`, `SailInvMem*` | `InvM_<classe>` | `InvM st (mpcsrs s)`, privilège (`cur_privilege`) et mode (`mpmode s`) donnés ; accès : cible alignée, PMP |
| Zicsr, CSR par CSR | `SailInvTblInst`, `SailInvMsCsr`, `SailInvMsMtvec`, `SailInvMisa`, `SailInvMie`, `SailInvMip`, `SailInvMtval`, `SailInvNop`, `SailInvCnt`, `SailInvHpm`, `SailInvRo`, `SailInvCntK`, `SailInvMsh` | `InvM_CSR_<hex>_{reg,imm}` (129 CSR connus de la spécification ; ids en lecture seule : `_w_`, `_r_`) | **`st cur_privilege = Machine`**, `mpmode s = Machine`, `InvM` ; écritures : `okw_cause` (mcause), `pmpaddr` sous 2^30, octets de `pmpcfg0` sous 16, MPP écrit dans {0, 3} (mstatus) |
| Zicsr, CSR inconnu ou en lecture seule | `SailCsrUndef`, `SailCsrUndefTrap`, `SailInvRo`, `SailInvIllegal`, `SailInvSretU` | `csr_undef_check`, `InvM_CSR_undef_*`, `InvM_illegal_trap(_P)`, `InvM_SRET(_U)` | `InvM`, `rel`, privilège Machine (ou User pour `_P`, `SRET_U`) |
| Traps et interruptions | `SailInvMsEv`, `SailInvMsExc`, `SailTrapIrq`, `SailInvMsIrq` | `InvM_ecall`, `InvM_ebreak`, `InvM_MRET`, `InvM_exception`, `InvM_interrupt`, `InvM_*_fault` | le contexte d'exception du `step` de Sail et l'état final de la spécification (hypothèses nommées, §5) |
| PMP | `SailPmpAllow*`, `SailPmpDeny*`, `SailFetch*`, `SailMemMach*`, `SailHiOff` | `pmpCheck_*`, `runm_fetch_*`, `hi_off_*` | `pmp_csr_rel` (déduite d'`InvM` : `inv_pmp`), `unlocked4`, `pmp_hi_off` (entrées 4 à 15 éteintes) |
| Accès mémoire en mode M sous PMP | `SailEquivMemP*`, `SailInvMemP`, `SailFullMemP` | `equiv_*_P`, `InvM_*_P(2)`, `full_*_P` | `equiv_*_P`, `full_*_P` : `pmpCheck … Machine = Some (None, st)` côté Sail **et** `pmp_gate … = true` côté spécification, région PMA, adresse alignée ; `InvM_*_P2` : `pmp_hi_off st` seul |
| État de reset | `SailReset*`, `SailResetWit` | `reset_*`, `u_*` | aucune sur l'état de reset ; `u_*` : un état de mode U à PMP active (processus 0) |

## 4. Base de confiance de ces théorèmes

- La sortie Rocq du modèle Sail officiel (sail-riscv 0.16, Sail 0.20.3, retouches `scripts/sail-rocq-fix.py`, patch `patches/sail-riscv/0001`) est prise telle quelle ; la fonction `step` (fetch, interruptions, `run_hart_active`) n'est pas dans cette sortie (non typable) : voir §5.
- L'interprète `run` des monades Sail refuse les barrières ; `runB` (`SailFence`) les rend sans effet sur l'état, comme la spécification (un cœur, ni cache ni réordonnancement) : `FENCE`, `FENCE.TSO`, `FENCE.I` ne sont énoncés que sous `runB`.
- La spécification est riscv-coq patchée (`patches/riscv-coq/`) avec `processor.SpecExec` et `PrivPlatform` : ce que les énoncés appellent côté spécification (`exec_free`, `MPrivMachine`). Son adéquation à l'ISA officielle est le sujet de T2, recoupée avec QEMU et Sail, pas démontrée par cette liste.

## 5. Lacunes nommées (liste exacte)

1. **Pas complet non assemblé.** Aucun théorème ne consomme `class_ast` ni n'enchaîne fetch, décodage, exécution et entrée en trap en un pas : « pour tout mot, un pas de Sail conserve `InvM` » n'est pas énoncé. Il manque, par classe, le lien de décodage Sail ↔ spécification (absent pour `CSR*`, `ECALL`, `EBREAK`, `MRET`, `SRET`, `WFI`), le traitement des cas hors hypothèses (cible ou accès non aligné, accès refusé, Zicsr hors mode Machine, valeur écrite hors conditions, `WFI` hors mode Machine) et le contexte du `step` (2). Détail : cadrage §5 sexies.
2. **Contexte du `step`.** Le contexte d'exception (`excinfo` = le mot, interruption choisie) est celui que le `step` de Sail passe au gestionnaire : absent de la sortie Rocq, supposé (hypothèse nommée) ; de même l'état final de la spécification après exception (`exc_final`).
3. **Accès non alignés** (tous modes). Les théorèmes mémoire supposent l'adresse alignée. Le modèle coupe un accès non aligné en morceaux (un `pmpCheck` par morceau) ou le garde entier (`CannotSplit`, un seul `pmpCheck`, qui refuse même en mode M sur un recouvrement partiel d'entrée), selon la PMA de la région ; il faudrait modéliser `pmaCheck` pour les régions du cœur (`pma_regions`) et le traitement du mal aligné de la spécification. Inclut le refus PMP en mode M d'un accès non aligné. Sous `InvM` (aucune entrée verrouillée) un accès aligné n'est jamais refusé en mode M.
4. **Zicsr hors mode Machine.** Tous les `InvM_CSR_*` exigent `cur_privilege = Machine` : un Zicsr en mode U (accès refusé, trap illégal des deux côtés) n'est pas énoncé. `SRET` est traité en M et en U.
5. **`WFI`** en mode Machine seulement ; l'écriture de `hart_state` par le pas de Sail après WFI n'est pas traitée (écart d'attente nommé).
6. **Écarts démontrés, pas des preuves d'équivalence** : `mcause` hors de `okw_cause` (Sail garde l'ancienne valeur, la spécification et le matériel rangent : `SailCsrCause`) ; `mstatus.MPP` écrit à 1 ou 2 (Sail range 00, la spécification garde l'ancienne valeur : `mpp_discrepancy`) ; `mtval` d'une instruction illégale (le mot dans Sail, 0 dans la spécification : permis par l'ISA).
7. **Valeurs lues non comparées.** Pour les compteurs (`mcycle`, `minstret`, `mhpm*`), `mip` et les identifiants, la valeur rendue dans `rd` n'est pas comparée (Sail compte, la spécification lit 0) : seule la conservation de l'invariant est énoncée. `rel` n'est pas énoncée pour `misa`, `mie`, `mip`, `mtval` et les compteurs, et ne se conserve pas à la lecture de `mtval`.
8. **`pmp_csr_rel`** reste hypothèse explicite des `equiv_*` et `full_*` de bas niveau (accès en mode U, refus) ; les théorèmes `InvM_*` la déduisent d'`InvM` (`inv_pmp`) et la composent. Réglages concrets (`sail_p0_data`, `u_pmp_rel`, …) : `SailPmpSys2`, `SailResetWit`.
9. **Extensions absentes** : modes S et H, `Zca`/`Ziccif` (le fetch lit deux octets), MMU.
10. **Rejeu.** Les modules ajoutés après la tête 98e5f55 (`SailPmpAllowM`, `SailFetchOkM`, `SailMemMach*`, `SailEquivMemP*`, `SailInvMemP`, `SailDec{All,Cls,H_*,Junction}`, `SailFullMemP`, `SailInv{Hpm,Ro,CntK,Msh,SretU,Fence}`, `SailCsrUndef*`) n'ont été compilés qu'isolément : le rejeu en une passe, en clone neuf, d'une tête qui les contient reste à faire (un rejeu lancé sur pc2 n'est pas confirmé).

## 6. Décodage + exécution par famille : `InvM_decexec_*` 

Ces théorèmes sont dans le TSV de la section 1 (leurs noms : `scripts/sail-gen-decexec.py --names`). Pour tout mot `w` d'une famille, `encdec_backwards w >>= execute` du modèle Sail et `exec_free (execute (decode RV32IM (uint w)))` de la spécification réussissent, les états finaux sont en relation (`rel`, ou `rel2` pour les sauts) et **`InvM` est conservé**. Les familles sont des disjonctions de motifs `known w masque valeur` (fichiers engendrés par `scripts/sail-gen-decexec.py`, preuve instruction par instruction : `full_<I>` existant, `dec_<I>`, cadre de `SailFrame`, `finish_I`/`finish_M` de `SailInvNoncsr`).

| Famille | Fichier | Théorèmes | Hypothèses explicites | Témoins |
|---|---|---|---|---|
| (A) calcul, 29 instructions | `SailDecExecA` | `InvM_decexec_compute`, `InvM_decexec_<I>` | `InvM st (mpcsrs s)`, `rel st s` (`misa` vient d'`InvM`) | `wit_compute_<I>` : un mot par instruction |
| (C) `FENCE`, `FENCE.TSO`, `FENCE.I` | `SailDecExecC` | `InvM_decexec_fence`, `InvM_decexec_<I>` | `InvM`, `rel` ; sous `runB` | `wit_fence_<I>` |
| (B) branchements, `JAL`, `JALR` | `SailDecExecB` | `InvM_decexec_branch`, `InvM_decexec_{BEQ,…,BGEU,JAL,JALR}` | `InvM`, `rel2` ; cible alignée sur 4 quand le saut est pris (`branch_hyp`) ; `JAL`, `JALR` : `snpc s = spc s + 4` et cible alignée | `wit_branch_<I>` (mots) ; `SailDecExecWit` : un état concret `st_wit`, `s_wit` qui satisfait toutes les hypothèses (`wit_decexec_{BEQ,JAL,JALR}`) |
| (D) `LW`, `LB`, `LH`, `LBU`, `LHU`, `SW`, `SB`, `SH` | `SailDecExecD` | `InvM_decexec_<I>_M` (mode Machine), `InvM_decexec_<I>_U` (mode User) | celles de `full_<I>_P` et `full_<I>_U2`, avec `pmp_hi_off st` à la place de `pmpCheck` (mode M) et sans `pmp_csr_rel` (mode U : elle vient d'`InvM`) ; `pmp_gate` côté spécification, région PMA, adresse alignée, `MPRV` = 0, `htif_tohost_base = None`, `mrel`, `load_Z` / `store_bytes` | `wit_mem_<I>` (mots) ; état : **partiel**, voir ci-dessous |

Chaque famille a aussi `fam_<f>_spec` (tout mot de la famille est décodé par la spécification dans la classe) et la liste de mots témoins `wit_*` (chaque instruction a un mot dans la famille, décodé par la spécification en l'instruction attendue). La réciproque (tout mot que la spécification décode dans la classe est dans la famille) n'est **pas** démontrée : la disjonction de masques pourrait être plus étroite que la classe de la spécification sans que ces lemmes le montrent ; il n'y a pas de théorème de famille pour (D), ses hypothèses dépendant de l'instruction.

**Témoin d'état.** (B) : `SailDecExecWit` construit une machine de la spécification (registres vides, `pc` = 0, `nextPc` = 4) en relation avec l'état de reset de Sail (`nextPC` = 4) ; `InvM`, `rel2`, `snpc = spc + 4` et l'alignement des cibles y sont vrais, et les théorèmes de (B) s'y instancient pour `BEQ`, `JAL`, `JALR`. (D) : `wit_mem_partial_U` montre que, pour un chargement de 4 octets à 0x4000 en mode User, les hypothèses qui ne portent pas sur la mémoire sont vraies ensemble à `st_u` / `cs_u` de `SailResetWit` : `InvM`, privilège User, `MPRV` = 0, `htif_tohost_base = None`, région PMA qui apparie, adresse alignée et `pmp_gate` de la spécification (`pmpCheck` de Sail y accepte le même accès : `u_allow`). **Lacune nommée** : une machine de la spécification `s` avec `rel st s`, `mrel mem (getMem s)` et un `load_Z` ou `store_bytes` réussi n'est pas construite ; le témoin d'état de (D) est donc incomplet, et il n'y en a pas pour le mode Machine.

**Ce qui sépare ces théorèmes d'un pas complet.**
1. *Fetch.* La lecture de l'instruction n'est pas dans l'énoncé : `w` est un mot quelconque de la famille. La réussite du fetch côté Sail est prouvée (`SailFetchOk`, `SailFetchOkM` : deux lectures de deux octets sous PMP acceptante) mais seule, sans relation avec le fetch de la spécification (`loadWord` au `pc`, `pmp_gate` en exécution) ni avec le mot `w` ; la composition avec `InvM_decexec_*` n'est donc pas directe, elle demande ce lien (un théorème Sail ↔ spécification pour le fetch) et n'est pas faite.
2. *Avance du PC et retrait.* `execute` laisse `PC`, `nextPC` dans l'état prévu par `rel2` pour les sauts ; la mise à jour de `PC` par le pas (`PC ← nextPC`), les compteurs (`minstret`) et les interruptions relèvent du `step` de Sail, absent de la sortie Rocq.
3. *Entrée en trap.* Cible ou accès non aligné, accès refusé, `ILLEGAL` : hors de ces théorèmes (lacunes du §5).
4. *Classes sans `dec_*`.* `CSR*`, `ECALL`, `EBREAK`, `MRET`, `SRET`, `WFI` : pas de version « mot ».
