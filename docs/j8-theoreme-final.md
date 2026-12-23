# J8 — le théorème final : de l'état de reset au système qui tourne

**Français** · [English](j8-theoreme-final.en.md)

État au 2026-11-10. Ce document rassemble ce que les jalons J4 à J8 ont établi côté logiciel, où
cela vit dans `proofs/`, sous quelles hypothèses, et ce qui reste. Les écarts de confiance sont tenus à jour dans
[tcb.md](tcb.md) ; les journaux de chaque palier sont [j4-modele-noyau.md](j4-modele-noyau.md),
[j5-micronoyau.md](j5-micronoyau.md), [j6-programmes-utilisateur.md](j6-programmes-utilisateur.md) et
[c4-isolation-memoire.md](c4-isolation-memoire.md).

> **Portée.** Les théorèmes `KHw*` de ce document valent sur la version antérieure à l'ajout des interruptions (tag `v0.5-t9-abi`) ; `kernel-build.sh` les exclut du build par défaut. Théorèmes actuels : `KStepIG.hw_system_Q_iso` et `KOutQD12.hw_system_Q_out_D` (sortie, sans hypothèse), voir [tcb.md](tcb.md) T16. Ils ne relient au processeur que le journal : l'isolation mémoire est démontrée sur la machine de spécification.

## 0. Le théorème matériel

`KHw.hw_system` (`proofs/kernel/KHw.v`, 2026-10-25) :

```
forall (t : list LabelT) (mFinal : KamiImplMachine),
  Behavior (p4mm 12 15 _ _ img_vec) mFinal t ->
  exists t' s, KamiLabelSeqR t t' /\ HInv s /\ traces_related t' (getLog s)
```

Lecture : prenons le processeur pipeliné `p4mm` — celui dont le Verilog est extrait —, avec une mémoire
d'instructions de 2^12 mots et une mémoire de 2^15 octets (la configuration de `scripts/demo.sh`), initialisée avec
les octets de l'image (`img_vec`, les fichiers `program0..3.hex`). Pour toute exécution finie depuis la mise sous
tension, la suite de ses étiquettes est une suite d'entrées-sorties MMIO, et c'est le journal d'une machine
privilégiée `s` qui vérifie `HInv` : il existe une machine « ombre » `s0` (la même, avec seulement les adresses de
code exécutables) telle que **toute exécution depuis `s0` atteint un bon état du système** (`KHwInv.SysInv`, d'où
`LiveC` : autant de phases complètes qu'on veut), que les octets exécutables de `s0` soient ceux de l'image, et que
les interruptions soient désactivées. Axiomes : `propositional_extensionality`, `functional_extensionality_dep`,
`eq_rect_eq` — les mêmes que `end2end_lightbulb`.

Composition : T-priv sur toute exécution (`KamiPrivEnd.p4mm_priv_sound`) avec l'invariant `HInv`, conservé par tout
pas (`hinv_step`) et vrai au reset de Kami (`hinv_reset`). `hinv_step` assemble : l'invariant de pas tiré du théorème
logiciel (`KHwInv.sysinv_step`), la simulation sur les adresses exécutables (`KernelXLe.step_irq_xle`), la
conservation des octets exécutables (`KernelUnch.sat_unch`), l'absence d'écriture de `mie` par les instructions de
l'image (`KHwIrq.static_ok`, par calcul ; `KernelIrq.NoF_execute`, `KernelIrqRun.run1_irq`), donc l'absence
d'interruption pour toute valeur du fil de timer. `hinv_reset` : `KHwMem.riscvMemInit_img` (la mémoire de Kami est
`img_mem`), `prelated_init` et `sysinv_reset`.

**Avec le lien abstrait** : `KHwL.hw_system_abs` (`proofs/kernel/KHwL.v`, 2026-10-25) a la même forme, avec `HInvL`
au lieu de `HInv` : toute exécution depuis la machine ombre atteint un bon état **dont l'état abstrait est atteint
depuis `cs_img` par une exécution `KIso.CRun`** (`Good2L imgP cs_img`), où `cs_img` est l'état abstrait du premier état
utilisateur (contextes et files de l'image, processus 0). C'est la même exécution abstraite pour toutes les phases :
`KChain10.good2L_step` (une phase utilisateur puis un cycle du noyau ramènent à `Good2L P cs`, les `CRun` se
concatènent) et `KChain10.boot_good2L` (le premier état utilisateur, exécution abstraite vide).
`KFinal.abs_isolation` (non-interférence de `KIso.isolation_concrete`) s'applique donc aux états abstraits des bons
états de la machine de spécification (seul le journal est relié au processeur). Mêmes trois axiomes.

**Avec l'isolation mémoire** : `KHwIso.hw_system_iso` (`proofs/kernel/KHwIso.v`, 2026-10-25), même forme avec
`HInvI` : depuis la machine ombre, toute exécution atteint un bon état `g` (lien abstrait compris) d'où **toute phase
complète mène à un bon état qui ne diffère de `g` au-dessus de 0x4000 que dans la pile du processus courant**
(`KIsoMem.PhaseIso`) : sur la machine de spécification, un processus n'écrit jamais dans la pile de l'autre ni ailleurs dans la RAM utilisateur
(`KIsoMem.good2L_iso_step` ; détail et portée : [c4-isolation-memoire.md](c4-isolation-memoire.md) §10). Mêmes trois
axiomes.

### 0 bis. Ce que le système écrit (C6, 2026-10-25)

`KHwOut.hw_output` (`proofs/kernel/KHwOut.v`) :

```
forall (t : list LabelT) (mFinal : KamiImplMachine),
  Behavior (p4mm 12 15 _ _ img_vec) mFinal t ->
  exists t' s j, KamiLabelSeqR t t' /\ HInvO s /\ traces_related t' (getLog s) /\ getLog s = outlog j
```

`outlog j` est le journal attendu après `j` caractères : les écritures sur le port 0x1001200c de `msg[0] << 16`,
`msg[1] << 16`, …, `msg[(j − 1) mod 20] << 16` (le plus récent en tête ; `msg` = « Hello from CompCert\n »), et aucun
autre événement d'entrée-sortie. Toute trace du processeur depuis la mise sous tension est donc un préfixe du message
répété. Sûreté seulement : rien ne dit que `j` croît. Chaîne et automate des valeurs : [c6-sortie.md](c6-sortie.md).
Axiomes : les trois de `hw_system`.

### 0 ter. La sortie avance (C7, 2026-10-25)

`KLive.system_output` (`proofs/kernel/KLive.v`) :

```
forall s, St (Wd 0) regs img_mem xs_img2 nil h s ->
  SysInvO s /\ (forall n, runsTo XS s (fun s' => logOf s' = outlog n))
```

Depuis tout état de reset (journal vide), l'invariant de sortie tient (en tout état atteint, le journal est un
`outlog j`) et, pour tout `n`, toute exécution de la machine de spécification atteint un état où `n` caractères ont
été écrits. Mesure : `KOut.mu`, au plus quatre phases par caractère (douze avec les trois processus ajoutés ensuite). Axiomes : `propositional_extensionality`,
`functional_extensionality_dep`. Limite : l'énoncé porte sur la spécification ; la progression du processeur Kami
est `p4mm_output_progress`, plus bas ; détail [c7-vivacite.md](c7-vivacite.md).

Vu du processeur, `KHwLive.hw_output_live` (`proofs/kernel/KHwLive.v`) :

```
forall t mFinal, Behavior (p4mm 12 15 _ _ img_vec) mFinal t ->
  exists t' s j, KamiLabelSeqR t t' /\ HInvO s /\ traces_related t' (getLog s) /\ getLog s = outlog j /\
    forall n, runsTo XS s (fun u => exists k, n <= k /\ getLog u = outlog k)
```

Pour toute trace du processeur depuis la mise sous tension : le journal est un préfixe du message (C6) et, quel que
soit le point où le matériel en est, toute exécution de la spécification depuis ce point écrit au moins `n`
caractères, pour tout `n`. Axiomes : les trois de `hw_system`. Que le processeur exécute effectivement des
instructions (T14 de [tcb.md](tcb.md), fermé) est l'énoncé suivant ; restent les écarts matériels du § 4.

Sur le processeur pipeliné lui-même, `KHwProg.p4mm_output_progress` (`proofs/kernel/KHwProg.v`, T14.5, 2026-10-27) :

```
forall n o t, Behavior (p4mm 12 15 _ _ img_vec) o t ->
  exists o' t' t2 j, Multistep (p4mm 12 15 _ _ img_vec) o o' t' /\
    KamiLabelSeqR (t' ++ t) t2 /\ traces_related t2 (outlog j) /\ n <= j
```

Toute trace du processeur depuis la mise sous tension se prolonge, par une suite finie de pas de la sémantique de
Kami, en une trace qui écrit au moins `n` caractères du message et aucun autre événement ; `hw_output_progress`
réunit cette progression et la sûreté de `hw_output` sur la même trace. Axiomes : les trois de `hw_system`. Limites :
des pas de Kami, pas des cycles (aucune borne de temps) ; la forme « toute trace assez longue » reste fausse, la
sémantique de Kami admettant un pas vide à tout état ([t14-progres-pipeline.md](t14-progres-pipeline.md) §9).

## 1. L'énoncé

`KFinalC.system_from_reset_C` (`proofs/kernel/KFinalC.v`) :

```
forall (h : HW) (regs : Registers),
  hw_ok h -> regs_initialized regs ->
  RTs (St (Wd 0) regs img_mem xs_img2 h) (fun s0 => forall n, LiveC imgP n s0)
```

Lecture : prenons n'importe quel état de reset de la machine privilégiée — pc 0, mode M, CSR `h` quelconques mais
valides (`hw_ok` : mots de 32 bits, `mepc` aligné, `mpp` ∈ {U, M}), registres `regs` quelconques mais définis, RAM
égale à l'image système `img_mem`, adresses de code exécutables `xs_img2`. Alors toute exécution depuis cet état
(`RT`, « runs to » : tous les chemins, la machine étant non déterministe) atteint un état `s0` tel que, pour tout
`n`, `LiveC imgP n s0` : `s0` est bon et toute exécution depuis `s0` fait une phase utilisateur jusqu'à une trap,
puis un cycle du noyau qui atteint un nouvel état bon, et ainsi de suite `n` fois (`KChain9.LiveC`). Une phase
complète = une exécution utilisateur en mode U qui se termine par une trap à l'un des quatre `ecall`, puis le cycle
du noyau (entrée, tremplin, noyau compilé, sortie) qui rend la main à un processus en mode U, dans un état de nouveau
« bon ». Les `n` phases sont celles de l'exécution elle-même : chaque maillon est un `UT` ou un `RT` (des « runs to »
sur la machine), sans quantificateur existentiel entre eux.

**Historique (constat du 2026-10-24, corrigé le même jour).** L'énoncé précédent, `KReset.system_from_reset`, conclut
`forall n, Live imgP n s0`, plus faible qu'il n'en a l'air : `KChain6.Next` quantifie existentiellement l'état
d'entrée dans le noyau compilé et l'état utilisateur suivant (`exists b1, … RT (b1 …) (fun s => exists b' sf, … /\ G sf
/\ …)`), sans les relier à l'exécution ; `Live` ne reliait donc à l'exécution que la première phase. `LiveC` corrige
cela : `KChain9.good2_step` (de tout bon état, toute exécution atteint une trap d'où toute exécution atteint un bon
état) assemble `KernelUSysR.user_UTR` (la phase utilisateur, avec l'état d'avant la trap relié à l'état de départ),
`KernelUSysR.UT_RM` (registres définis conservés) et `KChain9.KSafeG` (le noyau, depuis la trap réelle, rend un bon
état ; chaîne en forme introduction `KRTEmbedQ` à postcondition quelconque). `system_from_reset`, `Live`, `LiveA`
restent dans le dépôt ; c'est `system_from_reset_C` qu'il faut citer.

Les énoncés suivants restent utiles seuls :

- `KFinalC.system_runs_hex_C` : la même conclusion depuis l'état d'arrivée du `mret` de `boot.s` (`StRet`), sans
  parler du code d'amorçage ;
- `KFinal.system_runs_abs_hex` : de plus, il existe un état abstrait initial `cs` tel que chaque phase est un pas
  `CUser` puis un pas `CTrap` de `KIso` (`LiveA`) ; `KFinal.abs_isolation` applique alors `KIso.isolation_concrete`
  (non-interférence sur les contextes et les files par domaine). `LiveA` est bâti sur `Live` et a donc la même
  faiblesse ; la version reliée est `KChain10.good2L_step` (chaque phase de l'exécution prolonge la même `CRun`),
  composée avec le processeur dans `KHwL.hw_system_abs` (§ 0).

Ce que cet énoncé logiciel **ne** dit **pas** à lui seul : rien sur le processeur Kami (c'est l'objet du § 0, par T-priv,
[j3b-zicsr-traps.md](j3b-zicsr-traps.md)), rien sur la vivacité en temps borné (le timer est un oracle), rien sur ce
que les programmes calculent au-delà de leur sûreté (`UT`) et du message échangé.

## 2. La chaîne, de bas en haut

| Couche | Fichiers | Ce qui est établi |
|---|---|---|
| Machine privilégiée | `proofs/priv/PrivPlatform.v`, `CsrSpec.v`, `PmpSpec.v`, `KernelModel.v`, `KernelRT.v` | sémantique des traps, CSR, PMP ; `RT`, `St`, `StRet` |
| Stubs en mode M | `KernelEntry.v`, `KernelExit.v`, `KernelTramp.v`, `KernelBoot.v`, `KernelMT.v`, `KernelMT2.v`, `KernelBootRT.v` | `trap_entry`, `trap_exit` (avec `pmpcfg0` du processus), tremplin, `boot.s` : formes élimination (`Trip`) et introduction (`RT`) |
| Noyau bedrock2 | `proofs/kernel/AbsKernel.v`, `KSend.v`, `KRecv.v`, `Kernel.v`, `KIso.v` | `send`/`recv`/`syscall`/`kernel_trap` contre la spécification abstraite ; isolation abstraite |
| Noyau compilé | `KCompile.v`, `KLink.v`, `KEnd.v`, `KChain.v` | `compiler_correct_wp` instancié ; `kernel_roundtrip`, `tramp_kernel_exit` |
| Cycle de trap | `KChain2.v`, `KChain3.v` | `trap_cycle`, `user_trap_cycle` |
| Confinement du mode U | `KernelConf*.v`, `KernelPhase.v`, `KernelProt.v`, `KConf.v`, `KChain4.v` | `user_phase_cycle` : une phase utilisateur ne touche pas le noyau (PMP) et finit par une trap |
| Amorçage | `KernelBoot.v`, `KChain5.v`, `KChain7.v` | `boot_correct`, `boot_phase_cycle`, `boot_good` |
| Bouclage | `KChain6.v`, `KChain8.v` | `Good`/`Good2`, `loop_step2`, `live_all2`, `LiveA`, `boot_live2`, `boot_liveA` |
| Programmes utilisateur | `KernelUT.v`, `KernelProgs.v`, `KernelUProd.v`, `KernelUCons.v`, `KernelUSys.v`, `KernelPmpProc.v` | `UT` des deux binaires sous leur configuration PMP ; `user_store_confined` |
| Sûreté du noyau | `KernelEmbedS.v`, `KernelFrame.v`, `KernelGateImg.v`, `KRTEmbed.v`, `KSafeImg.v`, `KRTEmbedQ.v`, `KChain9.v` | `KSafe imgP` : le cycle du noyau est sûr (forme introduction) ; `KSafeG imgP` : il rend, dans l'exécution, un bon état |
| Phase reliée | `KernelUSysR.v`, `KChain9.v` | `user_UTR` (état d'avant la trap relié à l'état de départ, `RamOnly`), `UT_RM`, `good2_step`, `LiveC`, `liveC_all` |
| Image | `KLayout.v`, `KImageLayout.v`, `KImageStat.v`, `KExist.v`, `KImageMem.v`, `KImageBoot.v`, `KImageEx.v`, `KImageWords.v`, `KImageHex.v`, `KImageHex2.v` | disposition réelle (`imgP`, `Stat2`), octets réels (`img_mem`), `DynBoot`/`UHi` sur ces octets |
| Énoncé final | `KFinal.v`, `KReset.v`, `KFinalC.v` | `system_runs`, `system_runs_hex`, `system_runs_abs_hex`, `system_from_reset` (avec `Live`) ; **`system_runs_hex_C`, `system_from_reset_C`** (avec `LiveC`, relié à l'exécution) |
| Lien abstrait relié | `KChain10.v`, `KHwL.v` | `good2L_step` (chaque phase prolonge la même `CRun`), `boot_good2L`, `system_from_reset_L`, `SysInvL`, `HInvL`, **`hw_system_abs`** |
| Isolation mémoire | `KernelUSysR.v`, `KIsoMem.v`, `KHwIso.v` | `RamOnly c` (pile propre), `ksafeH_img` (`HighSame`), `good2L_iso_step` (`PhaseIso`), **`hw_system_iso`** |
| Processeur Kami | `KamiPrivEnd.v`, `KHwInv.v`, `KHwMem.v`, `KernelXLe.v`, `KernelIrq.v`, `KernelIrqRun.v`, `KernelUnch.v`, `KHwIrq.v`, `KHw.v` | `p4mm_priv_sound`, `SysInv`, `riscvMemInit_img`, `step_irq_xle`, `run1_irq`, `sat_unch`, `static_ok`, **`hw_system`** |

## 3. Les invariants

| Nom | Où | Sens |
|---|---|---|
| `Params` / `imgP` | `KChain6.v`, `KImageStat.v` | les constantes de l'image : noyau 0x280, pile 0x1000–0x1800, `cur` 0x800, contextes 0x840, files 0xA00, tables 0xA40/50/60, entrée 0x100, 2 processus, 2 files de capacité 4, `lo` = 0x4000 |
| `Stat2 P` | `KChain8.v` | conditions arithmétiques sur la disposition, `lo ≤ 0x4000`, `R00` = le message ; démontré pour `imgP` par calcul (`stat2_img`) |
| `Fk` | `KChain4.v` | l'empreinte du noyau : code compilé, pile, arguments, message, code d'entrée/sortie/tremplin, code utilisateur (`RexE`), `cur`, contextes, files, tables |
| `DynBoot P curp ctxs qs R m` | `KChain7.v` | la mémoire de `m` est `Fk * R`, tailles des contextes et files, pile du noyau dans chaque contexte, adresses de code exécutables, registres définis, pas de MMIO en mémoire ni dans les adresses exécutables |
| `Dyn` / `Good` / `Good2` | `KChain6.v`, `KChain8.v` | `DynBoot` plus les CSR du processus courant (`mscratch`, vecteur, PMP par processus `PmpDyn`), plus l'état utilisateur attendu (`USt3`, `CtxAll`, `PmpPc`) |
| `UHi mem` | `KChain8.v` | la RAM utilisateur [0x4000, 0x8000) est présente et le port 0x1001200c absent de la mémoire (c'est un périphérique) |
| `KSafe P` | `KChain8.v` | depuis tout bon état et toute trap, le cycle du noyau mène sans faute à un état non-M ; démontré pour l'image (`ksafe_img`) |
| `Live P n s` | `KChain6.v` | `n` phases complètes depuis `s` — seule la première est reliée à l'exécution (voir § 1) |
| `LiveC P n s` | `KChain9.v` | `s` est bon et toute exécution depuis `s` enchaîne `n` phases complètes (reliées) |

## 4. Hypothèses et axiomes

Axiomes Rocq (`scripts/kernel-build.sh` les imprime) : `system_runs*`, `live_all2`, `boot_live2`, `ksafe_img`,
`system_from_reset`, `system_from_reset_C` dépendent de `propositional_extensionality` et `functional_extensionality_dep`, qui viennent du
compilateur bedrock2 ; les lemmes d'image (`img_bytes_segs`, `img_mem_boot`, `dynboot_hex`, `img_CodeAt`) n'ont
aucun axiome ; `boot_RT` n'a que `functional_extensionality_dep`.

Hypothèses du théorème final, et ce qu'elles valent :

| Hypothèse | Statut |
|---|---|
| `hw_ok h` à la mise sous tension | **démontrée de l'état initial de Kami** : `KamiPrivEnd.prelated_init` relie l'état de reset du processeur à la machine `s_reset` (CSR `h_reset` tous nuls, mode M, pc 0), `s_reset_facts` donne `hw_ok h_reset` ; composée avec le théorème logiciel dans `KHw.hw_system` (§ 0) |
| `regs_initialized regs` | **démontrée de même** (`riscvRegsInit`, registres 1 à 31 définis) ; même remarque |
| RAM = `img_mem` | `img_mem` est la transcription des quatre fichiers `program0..3.hex` par `scripts/hex-to-coq.py` ; la fidélité de la transcription est contrôlée (`--check`, rejoué par `scripts/demo.sh`), pas prouvée |
| `xs_img2` exécutable | hypothèse de modèle de la plateforme de base (riscv-coq matérialise les adresses exécutables) : le code et l'amorce |
| `Hled` | **démontrée** (`Hled_img`) : 0x1001200c est dans la plage GPIO0 de la plateforme FE310 |
| `Stat2 imgP`, `KSafe imgP`, `DynBoot`, `UHi`, `CtxAll` | **démontrées** pour l'image |

Au-dessus de cette couche, les hypothèses matérielles de [tcb.md](tcb.md) demeurent : T-priv relie Kami à cette
machine privilégiée sous ses propres conditions ; T2 à T6 (fidélité de la spécification, extraction, synthèse,
placement-routage, périphériques) ; le fetch en mode U vérifié par la PMP est l'objet de C4b.

## 5. Reproduire

```
scripts/kernel-build.sh ~/risc-v          # compile proofs/kernel contre un arbre bedrock2 construit, puis Print Assumptions
scripts/demo.sh                           # image + check-image.py + hex-to-coq.py --check + simulation Verilator
python3 scripts/hex-to-coq.py DOSSIER --check proofs/kernel/KImageWords.v
```

Si l'image change (nouveau noyau, nouveau programme, nouvelle disposition), régénérer `KImageWords.v`
(`hex-to-coq.py DOSSIER proofs/kernel/KImageWords.v`), puis adapter `img_segs`/`pieces` dans `KImageHex.v` et
`KImageHex2.v` (les bornes des segments) et les constantes de `KImageStat.v`/`KImageBoot.v`.

Pièges de preuve rencontrés sur l'image (détail dans l'entrée A2 de [tcb.md](tcb.md)) : ne jamais laisser une liste
de 32 768 octets dans un but (`vm_compute` sur un booléen seulement) ; ne jamais comparer `img_mem` ou
`instrs_kernel` à autre chose dans une unification (`Opaque` ne suffit pas) ; pas de réécriture setoïde dans un
`sep` profond.

## 6. Ce qui reste

- **Fait le 2026-10-25 (A5)** : le lien entre le processeur Kami et la machine de reset, `KHw.hw_system` (§ 0).
  Restent les hypothèses de confiance du matériel (spécification privilégiée, extraction, synthèse, mémoire
  externe et son initialisation, fil de timer : [tcb.md](tcb.md)) ; `hw_system` porte sur les préfixes
  d'exécution (sûreté) ; la progression du processeur est `KHwProg.p4mm_output_progress` (T14, 2026-10-27, § 0 ter). Le lien abstrait de chaque phase, composé avec le
  processeur, est `KHwL.hw_system_abs` (fait le même jour) ; reste l'hypothèse de modèle de `KIso` (tcb.md, A4 : `CUser`, un pas
  utilisateur abstrait ne change que le contexte du processus courant).
- Les limites de l'isolation entre processus : depuis C4c (2026-10-25) le code de chaque processus n'est plus
  lisible ni exécutable par l'autre (PMP par processus, adresses comprises) ; le confinement des lectures et du fetch
  reste un lemme local sur la PMP, voir [c4-isolation-memoire.md](c4-isolation-memoire.md) §12.
