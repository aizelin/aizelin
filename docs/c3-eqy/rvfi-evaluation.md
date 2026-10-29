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
