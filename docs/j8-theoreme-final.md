# J8 — le théorème final : de l'état de reset au système qui tourne

État au 2026-10-24 (branche `a2-hex`). Ce document rassemble ce que les jalons J4 à J8 ont établi côté logiciel, où
cela vit dans `proofs/`, sous quelles hypothèses, et ce qui reste. Les écarts de confiance sont tenus à jour dans
[tcb.md](tcb.md) ; les journaux de chaque palier sont [j4-modele-noyau.md](j4-modele-noyau.md),
[j5-micronoyau.md](j5-micronoyau.md), [j6-programmes-utilisateur.md](j6-programmes-utilisateur.md) et
[c4-isolation-memoire.md](c4-isolation-memoire.md).

## 1. L'énoncé

`KReset.system_from_reset` (`proofs/kernel/KReset.v`) :

```
forall (h : HW) (regs : Registers),
  hw_ok h -> regs_initialized regs ->
  RTs (St (Wd 0) regs img_mem xs_img2 h) (fun s0 => forall n, Live imgP n s0)
```

Lecture : prenons n'importe quel état de reset de la machine privilégiée — pc 0, mode M, CSR `h` quelconques mais
valides (`hw_ok` : mots de 32 bits, `mepc` aligné, `mpp` ∈ {U, M}), registres `regs` quelconques mais définis, RAM
égale à l'image système `img_mem`, adresses de code exécutables `xs_img2`. Alors toute exécution depuis cet état
(`RT`, « runs to » : tous les chemins, la machine étant non déterministe) atteint un état `s0` d'où le système
exécute `n` phases complètes, pour tout `n` (`Live`). Une phase complète = une exécution utilisateur en mode U qui se
termine par une trap à l'un des quatre `ecall`, puis le cycle du noyau (entrée, tremplin, noyau compilé, sortie)
qui rend la main à un processus en mode U, dans un état de nouveau « bon ».

**Portée réelle de `Live` (constat du 2026-10-24, à corriger : PLAN A5.1).** La lecture ci-dessus est plus forte que
l'énoncé. `Live (S n) s` dit : toute exécution depuis `s` atteint une trap de la phase utilisateur (`Phase`, relié à
l'exécution), puis `Next P (Live n) t` pour l'état d'arrivée `t`. Or `Next` (`KChain6.v`) est
`exists b_in h', t = … /\ exists b1, getPc b1 = … /\ RT (b1 …) (fun s => exists b' sf, s = … /\ G sf /\ RT sf PostU)` :
l'état `b1` d'entrée dans le noyau compilé et l'état utilisateur suivant `sf` sont quantifiés existentiellement,
sans que l'exécution depuis `t` passe par `b1` ni que l'état atteint en fin de noyau mène à `sf`. Les liens existent
dans les preuves (`leaf_cycle` en forme élimination, `ksafe_img` en forme introduction) mais ne sont pas exportés.
Ce que `system_from_reset` relie vraiment à l'exécution : du reset au premier état bon (`boot_RT`), puis toute la
première phase utilisateur jusqu'à sa trap. Au-delà, `Live` affirme seulement l'existence d'un cycle du noyau sûr et
d'un état bon suivant, pas que ce soient ceux de l'exécution. La sûreté du cycle du noyau depuis la trap réelle
(`KSafe`, `RT t PostU`) est démontrée mais consommée dans la preuve, et ne dit pas que l'état rendu est bon.

Les deux énoncés dont il découle restent utiles seuls :

- `KFinal.system_runs_hex` : la même conclusion depuis l'état d'arrivée du `mret` de `boot.s` (`StRet`), sans
  parler du code d'amorçage ;
- `KFinal.system_runs_abs_hex` : de plus, il existe un état abstrait initial `cs` tel que chaque phase est un pas
  `CUser` puis un pas `CTrap` de `KIso` (`LiveA`) ; `KFinal.abs_isolation` applique alors `KIso.isolation_concrete`
  (non-interférence sur les contextes et les files par domaine).

Ce que l'énoncé **ne** dit **pas** : rien sur le processeur Kami ni sur le Verilog (c'est le périmètre de T-priv,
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
| Sûreté du noyau | `KernelEmbedS.v`, `KernelFrame.v`, `KernelGateImg.v`, `KRTEmbed.v`, `KSafeImg.v` | `KSafe imgP` : le cycle du noyau est sûr (forme introduction) |
| Image | `KLayout.v`, `KImageLayout.v`, `KImageStat.v`, `KExist.v`, `KImageMem.v`, `KImageBoot.v`, `KImageEx.v`, `KImageWords.v`, `KImageHex.v`, `KImageHex2.v` | disposition réelle (`imgP`, `Stat2`), octets réels (`img_mem`), `DynBoot`/`UHi` sur ces octets |
| Énoncé final | `KFinal.v`, `KReset.v` | `system_runs`, `system_runs_hex`, `system_runs_abs_hex`, `system_from_reset` |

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
| `Live P n s` | `KChain6.v` | `n` phases complètes depuis `s` |

## 4. Hypothèses et axiomes

Axiomes Rocq (`scripts/kernel-build.sh` les imprime) : `system_runs*`, `live_all2`, `boot_live2`, `ksafe_img`,
`system_from_reset` dépendent de `propositional_extensionality` et `functional_extensionality_dep`, qui viennent du
compilateur bedrock2 ; les lemmes d'image (`img_bytes_segs`, `img_mem_boot`, `dynboot_hex`, `img_CodeAt`) n'ont
aucun axiome ; `boot_RT` n'a que `functional_extensionality_dep`.

Hypothèses du théorème final, et ce qu'elles valent :

| Hypothèse | Statut |
|---|---|
| `hw_ok h` à la mise sous tension | **démontrée de l'état initial de Kami** : `KamiPrivEnd.prelated_init` relie l'état de reset du processeur à la machine `s_reset` (CSR `h_reset` tous nuls, mode M, pc 0), `s_reset_facts` donne `hw_ok h_reset` ; la composition avec `system_from_reset` n'est pas faite (§ 6) |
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

- Le lien entre l'état initial du processeur Kami et la machine de reset de `system_from_reset`. **Première étape
  faite** (`proofs/priv/KamiPrivEnd.v`) : `p4mm_priv_sound` — pour le processeur pipeliné extrait en Verilog, tout
  invariant de la plateforme privilégiée vrai de `s_reset` et conservé par tout pas (les deux valeurs du fil de timer)
  vaut le long de toute exécution, et la trace de Kami est le journal MMIO d'une machine qui le satisfait ;
  `prelated_init` relie l'état initial de Kami à `s_reset`. Axiomes : `functional_extensionality_dep`, `eq_rect_eq`.
  Restent, pour en déduire `system_from_reset` sur le matériel : (i) tirer de `RT … (forall n, Live n)` un invariant
  de pas ; (ii) exclure les interruptions (aucune écriture de `mie`/`mip` dans le code exécuté) ; (iii) égaler
  `riscvMemInit memInit` et `img_mem` ; (iv) passer de `kamiXAddrs` à `xs_img2` (simulation sur les adresses
  exécutables) ; (v) instancier les cartes et la spécification MMIO. Détail dans l'entrée correspondante de
  [tcb.md](tcb.md).
- Les limites de l'isolation entre processus : le code de l'autre processus reste lisible et exécutable (même fenêtre
  R+X), voir [c4-isolation-memoire.md](c4-isolation-memoire.md).
