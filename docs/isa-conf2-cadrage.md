# isa-conf 2 : écarts volontaires restants à l'ISA

**Français** · [English](isa-conf2-cadrage.en.md)

Suite d'`isa-conf` ([spec-sail.md](spec-sail.md) §4), lancée le 2026-10-30 sans demande explicite du propriétaire du projet
(annoncée, conformément à la règle « avancer sans solliciter, annoncer avant toute tâche longue »). Branche
`isa-conf2`.

## 1. Constat

Le catalogue `verif/sail/ecarts-isa.S` est étendu à l'espace SYSTEM hors Zicsr (cas 44 à 55, mode M). Sur le
Verilog et la spécification d'`isa-conf` :

| Cas | Sail (et QEMU sans S) | Cœur | Spécification |
|---|---|---|---|
| 14 `sfence.vma` | instruction illégale | nop | nop |
| 15 `mstatus.MPRV`, `TW` | écrivables | figés à 0 | figés à 0 |
| 44 `uret` (extension N retirée) | instruction illégale | nop | nop |
| 55 `sret` en mode M (pas de mode S) | instruction illégale | trap, `mtval` 0 | **non définie** : riscv-coq ne lève rien quand le mode est au moins S, puis lit `SPP`, champ absent de la plateforme (`CsrSpec.sys_post` : `False`) |
| 45 à 54 : `hfence.vvma`, `fence.i` (témoin), `mret`/`ecall`/`ebreak`/`wfi`/`sfence.vma` à champs réservés, `funct12` inexistant, `funct3` = 4, `dret` | instruction illégale (témoin : sans effet) | idem | idem |

Le cas 55 n'est pas un écart de conformité seulement : c'est un trou de la spécification. Le matériel y fait
quelque chose (un trap) que les théorèmes ne décrivent pas ; ils restent justes parce que le système n'exécute
jamais `sret` (T-priv ne porte que sur les pas où la spécification est définie). QEMU 8.2 par défaut a le mode S
et y exécute `sret` : le catalogue le lance avec `-cpu rv32,c=false,h=false,s=false`, et sans `wfi` en mode M
(QEMU y attend une interruption).

## 2. Lots

- **Lot A** (`uret`, `sret`, `sfence.vma` illégales, `mtval` 0) : matériel, `rv32TrapNow` reçoit `uret` et
  `sfence.vma` (`sret` y est déjà) ; spécification, `ExecuteCSR.execute` de riscv-coq lève l'instruction illégale
  pour `Uret`, `Sret` et `Sfence_vma` (patch `riscv-coq/0005`), sans toucher au décodeur (donc ni à T-user ni à
  `EncodeDecode`) ; preuves : `CsrSpec.sys_post`, `psem_ins`, `KamiCsr` (`m_trap`, `nop_word` réduit à `wfi`),
  `KernelPhase`. `mtval` reste 0 comme pour `sret` et les traps d'accès CSR (choix permis : Sail y met le mot).
- **Lot B** (`mstatus.TW` écrivable) : `wfi` reste un nop, ce que l'ISA permet quand l'instruction se termine
  aussitôt (Sail choisit la limite de temps 0 et lève l'exception en mode U si TW = 1 : choix différent, permis) ;
  un champ de plus à la fin de `PrivRegs`, `HW` et `rv32PrivStr`, lu et écrit dans `mstatus`. Le noyau n'écrit
  `mstatus` qu'une fois, à 0 (`boot.s`).
- **Lot C** (`mstatus.MPRV` écrivable et effectif) : les accès aux données du mode M avec MPRV = 1 sont vérifiés
  par la PMP avec le mode `MPP` ; `mret` efface MPRV quand il quitte le mode M. Touche la vérification PMP des
  données (matériel et `PmpSpec`), T-priv, et l'invariant du noyau (MPRV = 0 dans tout le système). Le plus gros.

Hors champ : `mip.MTIP` lu 0 (le fil du timer est un oracle de la spécification), `mcycle`/`minstret` lus 0
(choix du propriétaire du projet), `wfi` sans effet (permis).

## 3. Ordre et coût

Lot A d'abord (quelques heures, dont la construction et la vérification en clone neuf), puis B, puis C (une à
deux journées), chacun fusionné après vérification. Accepté par le propriétaire du projet le 2026-10-30 (« Oui, isa-conf 2 »).
Ajouter un champ à l'état touche environ 150 endroits (constructeurs de `PrivRegs`, `HW` et de la structure de
Kami, relation `hw_rel`, preuves du noyau) : le lot B ajoute donc **deux** champs, `TW` et `MPRV`, ce dernier figé
à 0 jusqu'au lot C.

## 4. Lot A fait (2026-10-30)

- **Spécification** : `patches/riscv-coq/0005` (`ExecuteCSR.execute` : `Sret`, `Uret`, `Sfence_vma` lèvent
  l'instruction illégale, `mtval` 0).
- **Matériel** : `patches/kami/0016` (`rv32TrapNow` reçoit `uret` et `sfence.vma` ; `uret` devient un mot
  privilégié, `rv32PrivIs`).
- **Preuves** : `CsrSpec` (`sys_post`, `psem_ci`, `exec_priv` ; `sat_sfence_nop` retiré), `KamiCsr` (`m_isP`,
  `m_trap`, `nop_word` réduit à `wfi`, `hw_uret`, `hw_sfence`, `hw_sret` dans les deux modes, `nonpriv_cases` sans
  branche `uret`, `PrivIns`), `Transfer` (`NAP_tail_uret` retiré), `KamiPrivGlue`. T-user inchangé.
- **Bancs** : `gen.py` (classe `nos` : trap de cause 2, `mtval` 0, émis avec `GEN_TRAP`), catalogue (cas 44 à 55,
  QEMU sans S pour les tests `EXTRA`, `scripts/arch-test.sh`).
- **Résultats** (clone de développement) : construction complète sans erreur, `end2end_lightbulb` : les 3 axiomes
  standard ; catalogue : matériel = spécification sur les 55 cas, Sail différent sur les 18 attendus (dont 14, 44
  et 55 par `mtval` seulement) ; riscv-arch-test : 55 signatures Sail = matériel = spécification, 54 = QEMU ;
  `GEN_SAIL` 1 000 / 1 000 sur Sail et sur le matériel, sans `GEN_SAIL` 1 000 / 1 000, `GEN_TIMER` 200 / 200,
  `spec-random` 120 / 120.

## 5. Lot B (2026-10-30)

- **Matériel** : `patches/kami/0017` (champs `tw` et `mprv` ajoutés à la fin de `rv32PrivStr` ; `rv32NxTw` : TW reçoit
  le bit 21 de la valeur écrite dans `mstatus`, garde sa valeur sur un trap et sur `mret` ; `rv32NxMprv` : MPRV garde
  sa valeur de reset, 0 ; `rv32MstatusWord` relit TW au bit 21, écrit en concaténation `rv32TwBit` ; les quatre
  constructions de l'état privilégié recopient les deux champs).
- **Spécification** : `PrivRegs` reçoit `r_tw`/`r_mprv`, `HW` reçoit `h_tw`/`h_mprv` (à la fin, tous les
  constructeurs étendus) ; TW n'est plus un champ figé (`regs_get`/`regs_set TW`, `set_tw`, `hs_tw`) ; `mstatus_word`
  relit TW, `csr_set` de `mstatus` l'écrit (`bitSlice v 21 22`, comme riscv-coq) ; `hw_ok` borne les deux champs ;
  `wfi` suit riscv-coq : instruction illégale en mode S avec TW = 1 (`sat_wfi`, `psem_ci`), nop sinon — le cœur n'a pas
  de mode S, le matériel ne voit que le nop. MPRV reste figé dans la spécification (lu 0), son champ attend le lot C.
- **Preuves** : `KamiCsr` (`hf19`/`hf20`, `hw_rel` à 20 conjoints, `ev_nx19`/`ev_nx20`, `b21_unsigned`, lecture de
  `mstatus`, `next_fields_write`, `psem_trap_regs`, `ok_out`), `KamiPrivGlue`, preuves du noyau de `proofs/priv`
  (motifs de `hw_ok` à 20 conjoints, `hboot` : TW = 0 après `boot.s`), `verif/spec/SpecExtract.v` (`csr0`).
- **Bancs** : `gen.py` (TW au bit 21, aussi dans `GEN_SAIL` : sans effet puisque `wfi` n'est jamais émis en mode U).
- **Résultats** (clone de développement) : `KamiRiscvStep.v` 33 min sans erreur ; catalogue : matériel =
  spécification sur les 55 cas (cas 15 : TW relu, MPRV pas encore), Sail différent sur les 18 attendus ;
  riscv-arch-test : 55 signatures Sail = matériel = spécification, 54 = QEMU ; `GEN_SAIL` 1 000 / 1 000 sur Sail et
  sur le matériel, sans `GEN_SAIL` 1 000 / 1 000, `GEN_TIMER` 200 / 200, `spec-random` 120 / 120.

## 6. Lot C : cadrage (2026-10-30, à annoncer avant de commencer)

Ce que dit l'ISA : avec `mstatus.MPRV` = 1, les chargements et rangements du mode M sont traduits et protégés comme
s'ils venaient du mode `MPP` (le fetch n'est pas concerné) ; `mret` qui quitte le mode M (`MPP` ≠ M) remet MPRV à 0.
Sur Aizelin, seuls les modes M et U existent : avec MPRV = 1 et `MPP` = U, la PMP s'applique aux données du mode M
avec les droits du mode U.

- **Matériel** (`patches/kami/0018`, une dizaine de lignes) : `rv32PmpOk` remplace `umode` par le mode effectif
  `umode || (mprv && !mppm)` ; `rv32NxMprv` : MPRV reçoit le bit 17 d'une écriture de `mstatus`, 0 sur un `mret`
  qui retourne en mode U, garde sa valeur sur un trap ; `rv32MstatusWord` relit le bit 17.
- **Spécification** : MPRV n'est plus un champ figé (`regs_get`/`regs_set MPRV`, `hs_mprv`, `csr_set` et
  `mstatus_word` au bit 17) ; `pmp_gate Execute` vérifie avec le mode effectif ; `Mret` remet MPRV à 0 quand `MPP`
  vaut U (à confronter à riscv-coq, qui n'a peut-être pas ce champ : sinon un patch riscv-coq de plus).
- **Preuves** : `KamiCsr` (la faute PMP des données dépend du mode effectif, `hw_rel` porte déjà `h_mprv`,
  `ev_nx20`), `KamiPrivGlue`, et surtout le noyau : il n'écrit jamais le bit 17, donc **MPRV = 0 est un invariant**
  du système (reset, `csrw mstatus` du noyau avec des constantes où le bit 17 est nul, traps et `mret` qui le
  conservent ou l'effacent). Les preuves du noyau qui raisonnent sur la PMP en mode M doivent recevoir cet
  invariant : c'est la partie longue.
- **Bancs** : catalogue (cas 15 relu en entier ; nouveaux cas : chargement et rangement en mode M avec MPRV = 1 et
  `MPP` = U, refusés puis permis selon la PMP, `mret` qui efface MPRV), `gen.py` (MPRV aléatoire en `GEN_PMP`),
  riscv-arch-test, Sail (qui implémente MPRV), rejeu.
- **Coût estimé** : 1 à 2 jours, dont deux constructions complètes (environ 2 h chacune) et une vérification en clone
  neuf (environ 3 h). Après le lot C, le Verilog est stable : la session du Lab refait portes, `sim.wasm` et
  `fpga-data.js`, et le flux FPGA est relancé.

## 7. Lot C : fait (2026-11-03)

- **riscv-coq** n'effaçait pas MPRV sur `mret` : `patches/riscv-coq/0006-mret-efface-mprv.patch` (un `when`
  après la lecture de `MPP`). Le champ existait déjà dans riscv-coq (`MPRV` de `CSRField`).
- **Matériel** : `patches/kami/0018-mstatus-mprv-effectif.patch` — `rv32MprvBit`, `rv32NwB17`, `rv32NxMprv` (trap :
  gardé ; `mret` : gardé si `MPP` = M, 0 sinon ; écriture de `mstatus` : bit 17), et `rv32PmpUm := umode || (mprv &&
  !mppm)` dans `rv32PmpEntry` et le dernier cas de `rv32PmpOk` (le fetch garde `umode`).
- **Spécification** : MPRV sort des champs figés de `PrivPlatform` ; `data_mode r md` donne le mode des données
  (`MPP` en mode M avec MPRV = 1) et `pmp_gate Execute` l'utilise ; `CsrSpec` : `hs_mprv`, `mstatus_word` au bit 17,
  `csr_set` de `mstatus`, `mret_mprv`. `Transfer.mem_gate` suit `data_mode`.
- **Preuves** : `KamiCsr` (`ev_nx20`, lecture et écriture de `mstatus`, `hw_mret`, `pmp_off` et `ev_memFaultD` avec
  le mode effectif) et `KamiPrivGlue` (`data_mode_hw`) ; noyau : l'invariant `hw_okM h := hw_ok h /\ h_mprv h = 0`
  remplace `hw_ok` dans `St` (`KernelTrip`) et dans l'invariant du mode U (`Dyn` de `KChain6`) : MPRV reste 0 en mode
  U (les CSR ne changent pas), à travers un trap (gardé) et le `mret` du noyau vers U (effacé) ; la seule écriture de
  `mstatus` du noyau est `csrw mstatus, x0` (`boot.s`, `KernelPmpSnip.uni_ok`) ; au reset, MPRV vaut 0 comme
  l'exige l'ISA (`h_reset`). `RT_embed_restricted` et `gate_img` prennent `h_mprv h = 0`.
- **Piège** : le `Qed` de `KamiCsr.hw_ok_cwrite` dépassait 9 Go (des `try exact (bs1_01 v k)` essayés sur tous les
  buts) ; deux lemmes explicites pour `mstatus` et `pmpcfg0` le ramènent à rien (`KamiRiscvStep.v` : 22 min,
  4,6 Go).
- **Bancs** : `gen.py` modélise MPRV (lecture, écriture, mode des données, effacement par `mret`) ; les écritures
  aléatoires de `mstatus` ne posent MPRV qu'avec `GEN_TRAP`, et des blocs du mode U posent MPRV avant le `mret`, qui
  doit l'effacer ; catalogue : cas 56 (chargement en mode M avec MPRV = 1 et `MPP` = U, aucune entrée PMP : faute,
  `mtval` 0), 57 (avec `MPP` = M : permis), 58 (`mret` vers M : MPRV gardé).
- **Vérification depuis un clone neuf** (`~/risc-v-fresh17`, commit `d138237`) : construction de base sans erreur (690 min, un seul fil), preuves du noyau sans erreur (57 min) ; `Print Assumptions` : les 3 axiomes standard seulement ; riscv-arch-test : 54 signatures = QEMU (seul écart : `misalign-jal-01`, déjà connu), Sail = matériel = spécification sur les 55 ; catalogue (58 cas) : matériel = spécification sur les 58, Sail différent sur 17 cas, les mêmes qu'au lot B moins le cas 15 ; graines 1 à 50 des cinq variantes : 250 / 250 sur Sail et sur le matériel avec `GEN_SAIL`, 250 / 250 sans, `GEN_TIMER` 50 / 50, spécification 60 / 60 ; Lab : 8 concordances sans écart, moniteur RVFI 69 / 69.
