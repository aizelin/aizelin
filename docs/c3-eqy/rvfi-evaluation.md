# C3 : évaluation de RVFI + riscv-formal (2026-10-24) — **non réalisé**

**Français** · [English](rvfi-evaluation.en.md)

Évaluation par lecture du Verilog régénéré (`mkTop.v`, 2026-10-16) et de la documentation de riscv-formal consignée dans [references.md](references.md) (§2.1 et 2.2). Rien n'a été téléchargé ni exécuté pour riscv-formal.

## Ce que riscv-formal exige
Un port RVFI (une retraite d'instruction par cycle et par canal) : mot d'instruction, `pc_rdata`/`pc_wdata`, numéros et valeurs de `rs1`/`rs2`, `rd` et sa valeur écrite, adresse, masques et données mémoire, indicateur de trap. Les contrôles (`insn`, `pc_fwd/bwd`, `reg`, `causal`, `unique`, `ill`…) comparent ces retraites à un modèle ISA de riscv-formal, en `mode bmc` (borné) par défaut.

## Ce que `mkTop` expose
Seulement l'interface mémoire : `obtain_rq_get` (69 bits, requête), `send_rs_put` (32 bits, réponse), `EN_*`/`RDY_*`, `CLK`, `RST_N`. **Aucune information de retraite** n'est visible depuis l'extérieur. Les données nécessaires existent à l'intérieur : banc de registres plat `proc_m4_rf` (1 024 bits), tableau de marquage `proc_m5_sbFlags`, registres d'étage (`proc_m6_pff_rv`, `proc_m7_pff_rv`, `proc_m9_pff_rv` de 237 bits, `proc_m13_priv` de 168 bits, `proc_m13_lastPc`), `proc_m10_pc`.

## Pourquoi je ne l'ai pas fait ici
1. **Il faut modifier le matériel** : ajouter des sorties RVFI, soit dans le Verilog généré (greffe textuelle sur un fichier de sortie de `bsc`, hors de la chaîne prouvée), soit dans les sources Kami/Bluespec (`patches/`, interdits à cette session car modifiés en parallèle par C4b, et à refaire passer dans la preuve). Dans les deux cas le port RVFI **s'ajoute à ce qu'il faut croire** : un bug du port ferait un faux positif ou un faux négatif sans rapport avec le processeur.
2. **Décoder le paquet de 237 bits de l'étage d'exécution** (champs, ordre des écritures du banc de registres sous marquage, requêtes mémoire différées, traps A2/A3 avec CSR et PMP) demande de lire les sources Kami correspondantes ; je ne l'ai pas fait.
3. **Le modèle ISA de riscv-formal** (RV32IM de base) ne couvre pas les CSR, traps, interruptions et PMP du matériel actuel ; il faudrait restreindre les contrôles aux instructions de base ou compléter les modèles.
4. **Garantie obtenue** : contrôles bornés (profondeur de quelques dizaines de cycles) du RTL, **pas** de la netlist ni du silicium. Ce n'est pas T4 ; cela complète T2/T3 (cohérence du matériel avec un modèle indépendant) à côté de riscv-arch-test (45/45 identiques à QEMU) et du test différentiel.

## Estimation et décision à prendre
Port RVFI par greffe sur le Verilog généré + harnais riscv-formal pour RV32I seul : plusieurs jours, plus de 2 h de calcul par contrôle borné sur cette machine. À lancer comme tâche séparée, une fois C4b terminé (ils partagent les mêmes fichiers générés), avec accord explicite avant tout téléchargement de riscv-formal (~2 Mo, dépôt YosysHQ).

## Mise à jour du 2026-10-29 : ce que le banc du Lab fournit déjà, et l'obstacle du chargement
Relu dans les sources de Kami (copie vendorée de bedrock2, patchs appliqués : `Kami/Ex/ProcFetchDecode.v`, `ProcThreeStage.v`) et dans le banc de trace d'Aizelin Lab (`verif/lab/tb_lab.v`), qui lit déjà chaque retrait dans les registres internes de `mkTop`. Rien n'a été téléchargé ni exécuté pour riscv-formal.

- **Retrait (`rvfi_valid`, `rvfi_order`)** : les signaux `WILL_FIRE_RL_proc_m13_*` des sept règles de retrait (`wbNm`, `wbNmZ`, `repLd`, `repLdZ`, `repSt`, `reqLdF`, `reqStF`), que le banc lit déjà ; un compteur donne l'ordre.
- **Instruction et pc (`rvfi_insn`, `rvfi_pc_rdata`)** : champs `rawInst` et `curPc` de l'élément e2w (`proc_m9_pff_rv`, ou `proc_m13_stalled` pour un chargement en attente), positions relevées dans l'en-tête du banc et contrôlées sur chaque trace par `scripts/lab-trace.py`.
- **Registres lus (`rvfi_rs1_addr`, `rvfi_rs2_addr`, `_rdata`)** : pour une instruction « Nm » (calcul, saut, branchement, CSR), `decodeNm` lit `val1` et `val2` dans le banc de registres après le contrôle du tableau de marquage (`ProcFetchDecode.v`) : ce sont les valeurs exactes de rs1 et rs2, portées jusqu'à e2w. Pour un rangement, `val1` est la valeur rangée (rs2) et rs1 se déduit de l'adresse (`addr` moins l'immédiat) ; pour un chargement, rs1 se déduit de même, `val1` et `val2` étant vides.
- **Registre écrit (`rvfi_rd_addr`, `rvfi_rd_wdata`)** : `dst` d'e2w et la nouvelle valeur du banc (`proc_m4_rf$D_IN`), comme le fait le banc.
- **Mémoire (`rvfi_mem_addr`, `_wmask`, `_wdata`, `_rmask`, `_rdata`)** : `addr`, `byteEn` et `val1` d'e2w pour un rangement ; pour un chargement, l'adresse et la réponse du bus (`send_rs_put`) consommée par `repLd`.
- **pc suivant (`rvfi_pc_wdata`)** : il n'est **pas** dans e2w, dont `nextPc` est la prédiction du fetch. Il est calculé à l'écriture (`commitPc` et `commitPcP` de `ProcThreeStage.v`) : la prédiction si elle est juste, sinon la valeur mise dans la file `w2d`, qui est `npcP` de la spécification privilégiée pour un trap. La greffe doit donc lire l'activation et la donnée de cette file.
- **Trap, interruption, mode (`rvfi_trap`, `rvfi_intr`, `rvfi_mode`)** : `reqLdF`/`reqStF` pour les fautes de la PMP, `isP` de `wbNm` pour les traps précis (ecall, ebreak, instruction illégale, désalignement), registre `proc_m13_priv` pour le mode. Les modèles ISA de riscv-formal n'ont pas la plateforme privilégiée de ce cœur : ces retraits se marquent `rvfi_trap` et sortent des contrôles d'instruction.

**Obstacle nouveau : le chargement du programme au reset.** Le processeur recopie d'abord la mémoire externe dans sa mémoire d'instructions (règles `pgmInit*` de `ProcDec.v` et `ProcFetch.v`) : le premier retrait arrive au cycle 4 105 avec une mémoire programme de 2^12 mots (traces du Lab), après un nombre de cycles proportionnel à cette taille. Un contrôle borné de riscv-formal depuis le reset, d'une profondeur de quelques dizaines de cycles, n'atteindrait aucun retrait. Il faut une greffe de plus : partir d'un état où le chargement est fini (registres `pinit` et `pinitOfs` forcés), avec une mémoire d'instructions coupée en entrée libre, comme la mémoire programme l'était déjà pour le contrôle borné de C3 ([§2 ter de j2-synthese-ecp5.md](../j2-synthese-ecp5.md)). Cette greffe et le port RVFI s'ajoutent à ce qu'il faut croire (texte greffé sur la sortie de `bsc`).

**Estimation révisée.** Le décodage du paquet de l'étage d'exécution, deuxième raison du report en 2026-10-24, est fait par le banc du Lab. Restent la greffe (port RVFI, pc suivant, départ après le chargement), un banc de simulation qui compare le port RVFI à la trace du Lab avant tout contrôle formel, puis le harnais riscv-formal (contrôles d'instruction RV32IM, `pc_fwd`, `pc_bwd`, `reg`, `causal`, sans CSR ni traps). À faire **après la fusion d'isa-conf**, qui change les CSR et le Verilog, avec accord explicite avant le téléchargement de riscv-formal.
