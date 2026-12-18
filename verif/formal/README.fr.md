# Vérification formelle de `system.v` (T6)

**Français** · [English](README.md)

Propriétés SymbiYosys du Verilog écrit à la main qui tient le rôle de la mémoire et des périphériques du processeur (RAM, décodage d'adresses, CLINT, émetteur série). Lancement : `scripts/formal-system.sh` ; description, résultats et limites : [docs/t6-system-formel.md](../../docs/t6-system-formel.md).

- `ram_props.v` — la RAM équivaut à la mémoire d'octets de Kami (`memStoreBytes`/`memLoadBytes`), pour toute adresse, alignée ou non ; insérée dans le module `ram`.
- `clint_props.v` — le CLINT suit la spécification de l'en-tête de `hw/rtl/clint.v` ; module `clint`.
- `system_props.v` — fenêtre RAM, registres MMIO connus, protocole de réponse ; module `system`.
- `uart_props.v` — trame 8N1, `DIV` cycles par bit, modèle indépendant ; module `uart_tx`.
- `mkTop_stub.v` — bouchon du processeur aux sorties libres (toute suite de requêtes).
- `system.sby` — dix tâches : sept preuves (induction k = 3 ou contrôle borné), trois contre-épreuves (`expect fail`).
- `fifo2_props.v` — `FIFO2.v` (bibliothèque de `bsc`, les files `rqs`/`rss` de `Top.bsv`) est une file de deux places en ordre ; gardes supposées sous `FIFO2_STANDALONE` seulement.
- `top_props.v` — le Verilog engendré `mkTop.v` respecte le protocole de `system.v` : jamais de file débordée, chargement initial en lectures RAM, une requête en vol ensuite, `mtip` ; `system.v` abstrait par trois hypothèses.
- `top_compose.v` — remplace les hypothèses sur `system.v` de `top_props.v` par des assertions pour la composition du vrai `system.v` avec le vrai `mkTop.v` (`full_prove`) ; relie le compteur « réponse en route » à l'histoire visible ; seule hypothèse : files vides à la mise sous tension.
- `top.sby` — vingt-neuf tâches par défaut (trente-cinq avec `LONG=1`) sur le Verilog engendré `mkTop.v` et la bibliothèque de `bsc`, pris dans `hw/rtl/generated` et `~/bsc-src` s'ils existent, sinon dans la copie figée `gen/` : quatre preuves dont la composition, une couverture, quatre contre-épreuves, puis les tâches des étages inlinés (T3, ci-dessous).
- `gen/` — copie figée de `mkTop.v`, `mkBramInst.v` (sortie de `scripts/regen-verilog.sh`, `PROVENANCE.txt`) et de `FIFO2.v`, `RegFile.v` (bibliothèque de `bsc`, BSD-3) : ce que la CI légère vérifie ; `formal-system.sh` échoue si elle diffère du Verilog engendré présent ([gen/README.fr.md](gen/README.fr.md)).

Extension M (écart T3, `scripts/formal-m.sh`, [docs/t3-m-formel.md](../../docs/t3-m-formel.md)) :

- `MCheck.bsv` — enveloppe Bluespec : la branche M de l'expression d'exécution de `Proc.bsv` avec les fonctions de `MulDiv.bsv` patché, compilée par `bsc` ; `m_props.v` — référence écrite d'après l'ISA, insérée dans le Verilog compilé (`formal-system.py --m`).
- `divdef.v` — la définition de la division signée de la référence égale les opérateurs signés de Verilog (8 et 12 bits).
- `MulDivW.bsv`, `muldiv_miter.v` — `MulDiv.bsv` patché ≡ d'origine (8 et 12 bits).
- `top_exec_props.v` — référence ISA de tout l'étage d'exécution (`lui`, `auipc`, `jal`/`jalr`, `op-imm`, `op` avec M) sur la copie inlinée dans `mkTop.v` (règle `execNm`, champs de d2e), tâches `top_exec_prove`/`top_exec_mut` de `top.sby` (sans `bsc`).
- `top_dec_props.v` — référence ISA du décodage (classe, destination, adresses I et S, octets de sb/sh/sw, opérandes du banc de registres) sur les règles `decodeLd`/`decodeSt`/`decodeNm` inlinées dans `mkTop.v`, tâches `top_dec_prove`/`top_dec_mut`.
- `top_mem_props.v` — étage mémoire inliné : requête émise (adresse, op, octets, donnée), mise en attente, valeur chargée étendue selon funct3, pc suivant de l'ISA à la réponse ; tâches `top_mem_prove` (199 s)/`top_mem_mut`.
- `top_fetch_props.v` — étage de fetch inliné : requête d'instruction à `pc[11:2]`, f2d {instruction, pc, prédiction du BTB, époque}, réponse ignorée après correction, correction du pc (w2d), époque, mise à jour du BTB ; tâches `top_fetch_prove`/`top_fetch_mut`.
- `top_ctl_props.v` — contrôle du pipeline inliné : passage direct des chargements/rangements, abandon des instructions d'époque périmée sans effet, règles de l'époque courante une par cycle, fautes sans requête ; tâches `top_ctl_prove`/`top_ctl_mut`.
- `top_wb_props.v` — retrait sans trap inliné (`wbNm`/`wbNmZ`) : registre de destination, pc suivant de l'ISA, correction ; conditions « sans trap » écrites d'après l'ISA (légalité, alignement, interruptions, PMP de fetch, les deux modes) ; tâches `top_wb_prove` (113 s)/`top_wb_mut`.
- `top_trap_props.v` — entrée en trap au retrait, contre la spécification privilégiée en Coq (`proofs/priv`) : interruptions, cible désalignée, `ecall`/`ebreak`, `mret`, illégale (`mepc`, `mcause`, `mtval`, `MIE`/`MPIE`/`MPP`, `mtvec`) ; tâches `top_trap_prove`/`top_trap_mut`.
- `top_csr_props.v` — instructions CSR au retrait, contre `CsrSpec`/`PmpSpec` et la carte des CSR existantes : lecture, écriture filtrée, permissions, pc + 4 ; tâches `top_csr_prove` (32 s)/`top_csr_mut`, et `top_csr_rf1..7` (ABC, `LONG=1`, une forme par tâche) pour « les autres registres ne changent pas ».
- `top_epoch_props.v` — invariant des époques par induction (avec `top_props.v`) : file de correction non vide ssi fEpoch ≠ eEpoch, f2d porte fEpoch, rien pendant le chargement ; tâches `top_epoch_prove`/`top_epoch_mut`.
- `top_pmpd_props.v` — PMP des données inlinée (`reqLd`/`reqSt`/`reqLdF`/`reqStF`) contre `PmpSpec.pmp_ok` : requête émise ssi fetch et accès permis, faute de cause 1/5/7 avec l'entrée en trap de la spécification, mode effectif MPRV (lot C) ; tâches `top_pmpd_prove`/`top_pmpd_mut` (MPRV ignoré).
- `fifo2_ns.v`, `bram_ns.v`, `sched.sby` — ordonnanceur de `bsc` ([docs/t3-ordonnanceur.md](../../docs/t3-ordonnanceur.md), `scripts/formal-sched-parts.sh`, une assertion par tâche, 91 au total) : fonctions d'état suivant de `FIFO2` et de la BRAM pour le miter que `scripts/formal-sched.py` engendre depuis `mkTop.v` (`mkTop_ns.v`, `sched_miter.v`) ; tâches `sched_prove`/`sched_mut` du miter entier (yices n'y conclut pas, gardées pour mémoire ; la preuve est celle de `formal-sched-parts.sh`) ; `gen/mkTop.order` est l'ordre logique de `bsc -show-schedule`.
- `m.sby` — six tâches : `m_prove`, `m_mut`, `m_divdef8`, `m_divdef12`, `m_patch8`, `m_patch12` (`LONG=1`).

Les blocs sont sous `` `ifdef FORMAL `` et insérés par `scripts/formal-system.py` avant le `endmodule` de chaque module du `system.v` composé ; le `initial $readmemh` de la RAM est retiré (contenu initial quelconque).

Lien avec le modèle Kami `sysMem` (`scripts/formal-t6.sh`, [docs/t6-lien-systemv.md](../../docs/t6-lien-systemv.md)) :

- `t6_top.v` — cœur libre contenant les deux `FIFO2` câblées comme dans `mkTop.v` ; `t6_link_props.v` — le miter, inséré dans `system` par `scripts/formal-t6.py` avec trois copies chaînées de la fonction d'état suivant du modèle Kami (`gen-t6/SysMem_<lg>.bsv` imprimés par `scripts/t6-gen.sh`, compilé par `bsc`, `scripts/t6-bsv-glue.py`, `scripts/t6-ns.py`) ; `t6.sby`, `t6_mut.sby` — deux tâches (induction, couverture) et dix-sept contre-épreuves ; tailles prouvées : 256, 512 et 1 024 octets de RAM, contre-épreuves à 256 seulement).
- `top_compose.v` porte aussi les deux hypothèses du miter sur le cœur, prouvées sur le vrai `mkTop.v` (`full_prove`).
