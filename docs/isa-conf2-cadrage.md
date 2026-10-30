# isa-conf 2 : écarts volontaires restants à l'ISA

**Français** · [English](isa-conf2-cadrage.en.md)

Suite d'`isa-conf` ([spec-sail.md](spec-sail.md) §4), lancée le 2026-10-30 sans demande explicite de l'utilisateur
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
(choix de l'utilisateur), `wfi` sans effet (permis).

## 3. Ordre et coût

Lot A d'abord (quelques heures, dont la construction et la vérification en clone neuf), puis B, puis C (une à
deux journées), chacun fusionné après vérification. Accepté par l'utilisateur le 2026-10-30 (« Oui, isa-conf 2 »).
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
