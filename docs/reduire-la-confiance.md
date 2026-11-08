# Réduire ce qui est admis : verdict par maillon (2026-11-08)

**Français** · [English](reduire-la-confiance.en.md)

Branche `trust-reduce`. Pour chaque maillon admis de [tcb.md](tcb.md), ce qu'on peut en faire, ce qui a été essayé, et un verdict : **réduit** (preuve ou test reproductible), **réductible** (plan chiffré) ou **irréductible** (raison précise). Rien n'est ici « prouvé » au sens de Rocq sauf mention ; aucune reproduction en clone neuf n'a été faite pour les deux scripts nouveaux (ils ne dépendent que du PDK épinglé et de `verif/formal/gen/`).

## Ce qui a été fait tourner

| Essai | Commande | Résultat |
|---|---|---|
| Fonction logique des cellules sky130 : Liberty ≡ transistors du SPICE | `python3 -I scripts/pdk-cell-check.py <sky130_fd_sc_hd.spice> <tt.lib> <ss.lib> <ff.lib> --cells <mkTop.pnl.v>` | **123 cellules combinatoires du cœur ASIC × 3 coins = 369 concordances, 0 écart** ([pdk-check.txt](trust-reduce/pdk-check.txt)). Ignorées, listées : `dfxtp_2/4` (séquentielles), `decap_3`, `conb_1`, `tapvpwrvgnd_1`. Contre-épreuve `--mutant` : 2 136 inversions nfet↔pfet refusées sur 2 152, au moins une par cellule ([pdk-mutant.txt](trust-reduce/pdk-mutant.txt)) ; les 16 acceptées sont des transistors en série hors de portée (ex. `clkinvlp_4`). |
| Caractériser l'écart de bascules RTL/netlist de C3 | `python3 -I scripts/t4-regmap.py verif/formal/gen/mkTop.v <bsc>/lib/Verilog <dossier>` (3 min 30 s) | RTL 2 989 bits de registre, netlist 2 835 ; **aucun bit de la netlist n'est absent du RTL** (les noms sont conservés) ; 154 bits du RTL disparaissent, tous dans trois registres : `proc_m13_stalled` (101), `proc_m4_rf` (32), `proc_m13_priv` (21) ([regmap-classes.txt](trust-reduce/regmap-classes.txt)). 35 disparaissent dès `opt -full` de Yosys, **119 seulement à la synthèse ECP5**. |
| Second vérificateur du noyau Coq : `rocqchk` sur `KHw` (arbre fini `final-main`) | `rocqchk -silent -o -m -Q … KHw` | **non terminé au moment de la rédaction** (plus de 11 min de calcul, 1,2 à 2,4 Go, aucune erreur). Voir l'état dans la dernière section. |

Le dénombrement ci-dessus (154) diffère du « 268 » de C3 : C3 comptait après aplatissement des FIFO et de `RegFile`, ce script compte les bits des registres de `mkTop` seul. Les deux ne se comparent pas.

## Verdicts

**bsc (BSV → Verilog) : réduit.** On ne fait plus confiance à `bsc` : les propriétés (ISA, M, traps, CSR, PMP, ordonnanceur, `system.v` ∘ `mkTop.v`) sont prouvées par SymbiYosys **sur le texte de `mkTop.v` lui-même**, et la fidélité de chacune des 24 règles à la règle de Kami est vérifiée règle par règle ([t3-fidelite-cadrage.md](t3-fidelite-cadrage.md) §5 ; sémantique SystemVerilog du texte en Rocq, palier 19). Il reste : l'imprimeur Kami → BSV (preuve Coq de l'évaluateur en cours, bloquée sur la paramétricité du PHOAS) et le front-end Verilog de Yosys qui lit `mkTop.v` pour SymbiYosys (recoupé avec la sémantique Rocq : 2 904 sorties, 0 écart).

**Yosys (RTL → netlist) : réductible, travail en cours ailleurs.** Le diagnostic ci-dessus montre que l'écart de C3 n'est pas un nom perdu : toute la netlist se retrouve dans le RTL, 154 bits n'ont pas de homologue, concentrés dans 3 registres. Les 150 contre-exemples d'`eqy` s'expliquent plus simplement par l'appariement de fils combinatoires de même nom ; la session `t4-regs` (worktree `RISC-V-t4`, non commité, donc **non compté ici**) a écrit un flux n'appariant que bascules et ports (`t4-equiv.sh`). Plan chiffré pour fermer T4 : (1) classer les 154 bits en constants/alias par induction dans le RTL seul (3 registres, 1 à 2 h) ; (2) équivalence combinatoire registres appariés + invariants (le seul vrai obstacle connu : le multiplieur 32×32 contre les 10 `MULT18X18D`, à traiter en prouvant d'abord l'identité de décomposition à part, ≈ 1 j) ; (3) ajouter les mémoires coupées au contrôle de `system.v`. Variante bon marché : synthétiser avec tous les registres conservés (`keep`, +154 bascules sur 2 835) ce qui rend l'appariement identité et l'équivalence purement combinatoire, au prix de changer le flux de production.

**nextpnr / flux binaire : réductible, en cours ailleurs.** Même session : équivalence netlist routée ↔ netlist de Yosys (`t5-equiv.sh`) et aller-retour `ecpunpack`/`ecppack` du flux binaire (`bit-roundtrip.sh`), non commités, non comptés. Limite irréductible une fois fait : la signification des bits de configuration vient de la base Project Trellis (rétro-ingénierie), qu'aucune preuve ne relie au silicium Lattice.

**PDK sky130 : réduit pour la fonction logique, réductible pour les temps.** Fait : le `.lib` utilisé par la synthèse et le SPICE utilisé par le LVS décrivent les mêmes fonctions logiques pour toutes les cellules combinatoires du cœur (voir tableau). Avec le LVS KLayout (déjà fait, [j9-asic.md](j9-asic.md) §9) la chaîne dessin ≡ SPICE ≡ Liberty ≡ netlist est fermée pour la logique. Réductible : les temps du `.lib` contre une simulation SPICE des cellules avec les modèles BSIM4 du PDK. Il faut ngspice, absent de la machine (téléchargement non fait, accord requis) ; ≈ 1 j pour les 10 cellules les plus utilisées, un coin. Non réductible : que les modèles BSIM4 décrivent les transistors fabriqués (voir fonderie).

**Fonderie : irréductible, par construction.** Ce qui est vérifiable : DRC (KLayout 0 violation sur le GDS complet ; Magic partielle), LVS (KLayout, variante allégée), STA. Ce qui ne l'est pas : (a) que les règles de dessin du PDK suffisent à fabriquer un circuit correct — c'est un fait statistique de rendement, sans énoncé formel ; (b) que le transistor réel suit le modèle ; (c) que le masque livré est le GDS fourni ; (d) que la puce n'a pas de logique ajoutée (le GDS fourni peut être relu au LVS, la puce ne peut pas l'être sans la détruire). Un énoncé de ce genre est une hypothèse physique, pas un théorème.

**Noyau de Rocq : réductible partiellement.** `rocqchk` est un second vérificateur du même projet : il revérifie les `.vo` avec un code de noyau séparé mais dérivé du même (même équipe, même langage, même conception ; pas d'élaboration, pas de tactiques). Il élimine donc les bogues de tactiques et d'élaboration, pas un bogue du noyau lui-même. Un vrai second noyau indépendant (MetaRocq, dont la version compatible avec Rocq 9.2 n'a pas été vérifiée ; export Dedukti, abandonné après 8.x) reste à évaluer : ≈ 1 semaine pour une version en miniature, davantage pour toute la pile bedrock2. Irréductible : OCaml, l'extraction (T1 reste hors périmètre).

## État de `rocqchk`

À la remise : calcul en cours, aucun verdict. Une sortie finale, quand elle existe, est dans `~/trust-rocqchk/chk-KHw.out` sous WSL (liste d'axiomes avec `-o`) ; elle doit être comparée à la liste de [tcb.md](tcb.md) (`propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq`). Tant qu'elle n'est pas lue, **ne rien conclure**.

## Écarts

Aucun axiome ajouté ; aucune ligne de `tcb.md` modifiée ; les deux scripts sont des contrôles (`pdk-cell-check.py` ne couvre ni les temps ni les séquentielles ; `t4-regmap.py` est un diagnostic approché, sans classement constant/alias).
