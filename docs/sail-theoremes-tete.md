# Sail ↔ spécification : théorèmes de tête et lacunes nommées (pour la relecture contradictoire)

Liste exacte de ce que démontre `proofs/sail/` pour la relecture contradictoire, avec ce qui n'est pas démontré. Contexte et méthode : [spec-sail-preuve-cadrage.md](spec-sail-preuve-cadrage.md) ; place dans la base de confiance : [tcb.md](tcb.md) (T2).

**Français** · [English](sail-theoremes-tete.en.md)

## 1. Où lire la liste exacte

| Fichier | Contenu |
|---|---|
| `proofs/sail/theoremes-tete.tsv` | une ligne par théorème de tête (645 lignes) : nom, fichier de définition, nombre d'axiomes, axiomes par nom |
| `proofs/sail/theoremes-tete-enonces.txt` | l'énoncé complet de chacun, tel que Rocq l'imprime (`Check`) : **toutes les hypothèses y figurent** ; c'est la référence, les résumés ci-dessous n'en tiennent pas lieu |

Les noms sont exactement ceux que `scripts/sail-proof.sh` soumet à `Print Assumptions` (blocs « invariants », accès mémoire, traductions mémoire, décodage et décodage enchaîné de chaque instruction) ; `scripts/sail-liste-theoremes.py gen DIR` les relit dans le script et écrit les deux fichiers sources, `… tsv` assemble les résultats. Les deux fichiers sont engendrés par Rocq sur un état des `.vo` construit depuis la tête indiquée dans le journal du dépôt ; ils ne sont pas rejoués par `sail-proof.sh`.

## 2. Axiomes

Sur la liste de 645 théorèmes : 120 sont clos (aucun axiome) ; 525 dépendent d'axiomes, tous de deux sortes : `functional_extensionality_dep` (axiome standard de Rocq, 489 théorèmes) et des fonctions du modèle Sail laissées axiomatiques, `rv32d.*`. Les 68 fonctions du modèle (53 d'arithmétique flottante `riscv_f16*`, `riscv_f32*`, `riscv_f64*`, conversions comprises, plus `get_16_random_bits`, `plat_term_write`, `load_reservation`, `match_reservation`, `cancel_reservation` et dix autres) figurent toutes parmi les dépendances d'au moins un théorème, parce que les énoncés mentionnent le type d'état `sstate` ; ce sont des déclarations sans hypothèse sur leur comportement, toutes de sorte `Type` (liste exacte : `proofs/sail/axiomes-modele.txt`, contrôlée par `sail-proof.sh`). Aucun `Admitted`. La colonne `axiomes` du TSV donne l'ensemble exact de chaque théorème.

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
