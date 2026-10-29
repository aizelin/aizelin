# Références : équivalence séquentielle non bornée RTL Bluespec vs netlist Yosys (ECP5)

**Français** · [English](references.en.md)

Recherche du 2026-10-23. Chaque entrée n'est listée que si la page a été effectivement ouverte (WebFetch) ; ce qui y a été lu est résumé, rien n'est tiré de la mémoire. Les limites de lecture sont signalées.

## 1. Documentation eqy / SBY (ce que l'on peut faire dès maintenant)

### 1.1 eqy, format de configuration (.eqy)
- URL (lue) : https://yosyshq.readthedocs.io/projects/eqy/en/latest/config.html
- Apport : liste les sections `[options]` (seule option documentée : `splitnets`), `[gold]`/`[gate]`/`[script]`, `[recode]` (table de ré-encodage d'états FSM, « les valeurs non listées ne doivent jamais être produites par le gold »), `[match]`, `[collect]`, `[partition]` (`amend`, `ramend`, `sticky`, `merge`, `path`, `final`) et `[strategy]`. La page ne documente AUCUNE option d'invariant ni d'assume ; le seul levier d'états inatteignables côté eqy est `[recode]` (FSM) et les commandes Yosys placées dans `[script]` (par exemple `chformal`, ajout d'assertions/assumes sur le gold ou le gate, non testé ici).
- `partition ... amend/ramend` : remplace la définition d'un signal dans les partitions consommatrices par celle du gold ; utile pour que la logique aval d'un registre apparié se base sur le même signal et supprime des contre-exemples qui viennent de l'état « libre » du point de coupe.

### 1.2 eqy, stratégies
- URL (lue) : https://yosyshq.readthedocs.io/projects/eqy/en/latest/strategies.html
- Apport : `sat` = `sat -tempinduct` (k-induction, `depth` défaut 5, pas de mémoires). `sby` = SBY en mode `prove` ; options `engine` (défaut `smtbmc`), `depth` (5), `timeout`, `xprop on|off` (défaut on), `option`. Exemples donnés : `engine smtbmc bitwuzla` (k-induction) et `engine abc pdr` (PDR/IC3). C'est donc le chemin direct pour passer de la k-induction par partition à PDR, sans quitter eqy.

### 1.3 eqy, équivalence et X-propagation
- URL (lue) : https://yosyshq.readthedocs.io/projects/eqy/en/latest/xprop.html
- Apport : eqy prouve un « safe replacement » (gate raffine gold), gold en logique 3 valeurs, gate en 2 valeurs. Si les flops ont des valeurs initiales fixes, la preuve est une propriété de sûreté sur miter. Pour les états initiaux : `setundef` et `sim -r` (simule une séquence de reset et réécrit l'état obtenu comme état initial) dans `[gold]/[gate]/[script]`, utile pour fixer les init Bluespec (reset synchrone).

### 1.4 eqy, quickstart
- URL (lue) : https://yosyshq.readthedocs.io/projects/eqy/en/latest/quickstart.html
- Apport : montre le flux partition par partition (44 partitions sur nerv), les directives `[collect]` (`group`, `join`) pour prouver ensemble un bloc (banc de registres plus logique), et la lecture d'un contre-exemple VCD. Ne dit rien sur les états inatteignables ; c'est une limite connue de la preuve par partition (chaque point de coupe est traité comme entrée libre).

### 1.5 SymbiYosys, référence
- URL (lue) : https://yosyshq.readthedocs.io/projects/sby/en/latest/reference.html
- Apport : en mode `prove`, moteurs disponibles : `smtbmc`, `abc pdr`, `aiger avy`, `aiger suprove`, `aiger rIC3`, `btor rIC3`. Profondeur de k-induction via l'option `prove` de `[options]` (défaut 20). `abc pdr --keep-going` donne un résultat par propriété. `multiclock on|off`. Donc un miter global écrit en SVA/assert peut être soumis à PDR, AVY ou rIC3 par simple changement de ligne `[engines]`.

### 1.6 Dépôt eqy
- URL (lue) : https://github.com/YosysHQ/eqy
- Apport : README minimal (« front-end driver for Yosys-based formal hardware verification flows ») qui renvoie à la doc ci-dessus. Aucune information sur la séquentialité ou l'appariement de registres.

## 2. Vérification formelle de CPU RISC-V

### 2.1 riscv-formal (dépôt)
- URL (lue) : https://github.com/YosysHQ/riscv-formal
- Apport : cadre de vérification (RVFI, bancs SVA, flux SBY) ; le README note que l'équivalence séquentielle peut prouver que les versions avec et sans RVFI se comportent pareil. Pertinent pour traiter RVFI comme un moniteur à retirer/ignorer côté netlist. Ne traite pas de bornes ni de pipelines en détail.

### 2.2 riscv-formal, procédure de vérification
- URL (lue) : https://yosyshq.readthedocs.io/projects/riscv-formal/en/latest/procedure.html
- Apport : checks `insn`, `pc_fwd/bwd`, `reg`, `causal`, `liveness`, `unique`, `ill`, `cover` ; profondeurs par check ; `mode bmc` (défaut) ou `prove` pour l'illimité. Utile pour savoir quelles propriétés ISA sont habituellement bornées et ce qu'un passage en `prove` suppose (invariants de pipeline à fournir).

### 2.3 riscv-formal, interface RVFI
- URL (lue le 2026-10-30) : https://github.com/YosysHQ/riscv-formal (`docs/source/rvfi.rst`)
- Apport : signaux `rvfi_*` et leurs conventions : `rvfi_order` unique et sans trou ; `rvfi_trap` pour une instruction indécodable, un accès mémoire interdit, un saut mal aligné ; `rvfi_intr` au premier retrait d'un gestionnaire (pc différent du `pc_wdata` précédent) ; `rd_addr` nul sans écriture, données nulles pour x0 ; mémoire : sans `RISCV_FORMAL_ALIGNED_MEM`, adresse de l'octet de poids faible et masques relatifs. Utilisé pour la greffe ([rvfi-evaluation.md](rvfi-evaluation.md), dernière section).

## 3. Model checking non borné (k-induction, IC3/PDR)

### 3.1 Bradley, IC3 (page non ouverte, voir section 6)

### 3.2 rIC3
- Titre : « The rIC3 Hardware Model Checker », Yuheng Su, Qiusong Yang, Yiwei Ci, Tianjun Bu, Ziyu Huang, 2025 (arXiv, v2 21 mai 2025).
- URL (lue) : https://arxiv.org/abs/2502.13605
- Apport : checker bit-level IC3, meilleur outil aux pistes bit-level et word-level (bit-blasting) de HWMCC'24 ; le résumé précise qu'il peut servir de backend SymbiYosys pour du RTL industriel. Candidat direct (`engine btor rIC3` / `aiger rIC3`) pour le miter global, avec ses prédicats sur signaux internes qui aident pour des invariants de pipeline.

### 3.3 rIC3, dépôt
- URL (lue) : https://github.com/gipsyh/rIC3
- Apport : accepte AIGER/BTOR, commandes `ric3 check <modèle> ic3` ou `portfolio` (16 threads) ; flux Yosys + Yosys-Slang via `ric3.toml` et outil de génération d'invariants assistée par LLM (CIll). Le README ne parle pas de k-induction ni de certificats ; à vérifier dans le code.

### 3.4 AVR : Abstractly Verifying Reachability
- Auteurs : Aman Goel, Karem Sakallah, TACAS 2020 (LNCS 12078, p. 413-422).
- URL (lue) : https://pmc.ncbi.nlm.nih.gov/articles/PMC7439738/
- Apport : IC3 au niveau mot avec abstraction-raffinement guidée par la syntaxe du RTL, et certificats vérifiables indépendamment. Intéressant si le bit-blasting du multiplieur fait exploser PDR bit-level (l'abstraction des données évite de raisonner bit à bit). Détails internes non lus dans la page.

### 3.5 Étude empirique IC3 sur RTL Verilog
- Titre : « Empirical Evaluation of IC3-Based Model Checking Techniques on Verilog RTL Designs », Aman Goel, Karem Sakallah, DATE 2019.
- URL (lue) : https://past.date-conference.com/proceedings-archive/2019/html/0498.html
- Apport : compare six checkers IC3 (quatre bit-level, deux avec abstraction) sur RTL ; le vérificateur word-level avec abstraction de données gagne surtout sur les grands designs industriels. Justifie de tester AVR en parallèle de rIC3/ABC pdr.

### 3.6 Sheeran, Singh, Stålmarck (k-induction)
- Page de résumé non lisible (certificat TLS rejeté), PDF illisible via l'outil : non retenue comme vérifiée, voir section 6.

## 4. Équivalence séquentielle avec registres fusionnés/supprimés/retimés

### 4.1 Certified Sequential Sweep Without Unrolling
- Auteurs : Tobias Seufert, Christoph Scholl, arXiv 2607.27498, soumis le 29 juillet 2026.
- URL (lue, résumé) : https://arxiv.org/abs/2607.27498
- Apport : méthode basée IC3 pour des circuits retimés puis resynthétisés séquentiellement ; retiming en prétraitement, simulation pour proposer des invariants candidats, production de certificats ; concurrentiel avec le checker d'équivalence d'ABC. Très proche du cas (registres supprimés/fusionnés par la synthèse), approche de type « signal correspondence » compatible avec des miters non bornés. Seul le résumé a été lu (le PDF était compressé).

### 4.2 ABC, page système
- URL (lue) : https://people.eecs.berkeley.edu/~alanmi/abc/abc.htm
- Apport : confirme `dsec` (SEC non borné avant/après synthèse séquentielle : retime, scl, lcorr, ssw), `dprove` (SEC non borné sur miter séquentiel), `sec` (borné), et `scleanup -l` (fusion de registres à drivers identiques, constantes). La page ne mentionne ni `scorr` ni `pdr` ; l'existence de `scorr`/`pdr`/`dprove` comme commandes a été confirmée seulement par la table d'enregistrement de `abc.c` (https://raw.githubusercontent.com/berkeley-abc/abc/master/src/base/abci/abc.c), sans options lues.

## 5. Multiplieurs / chemins de données

### 5.1 Datapath Verification via Word-Level E-Graph Rewriting
- Auteurs : Samuel Coward, Emiliano Morini, Bryan Tan, Theo Drane, George Constantinides, arXiv 2308.00431, 2023.
- URL (lue) : https://arxiv.org/abs/2308.00431
- Apport : réécriture e-graph dépendante des largeurs de bits qui produit une chaîne de réécritures vérifiable par un outil industriel ; réduit le temps de preuve jusqu'à 6 fois, là où l'outil seul ne convergeait pas en 24 h. Piste pour décomposer l'équivalence multiplieur RTL vs netlist, mais c'est un outil de recherche, pas un flux Yosys prêt à l'emploi.

Recommandation pratique ne venant pas d'une source : cloisonner le multiplieur (le cas échéant le traiter comme boîte noire ou fonction non interprétée identique des deux côtés dans le miter, après avoir prouvé combinatoirement l'équivalence du multiplieur séparément) pour que PDR ne l'explore pas bit à bit. Je n'ai pas trouvé de source ouverte spécifique à cette abstraction sous Yosys.

## 6. Cités par les résultats de recherche mais NON ouverts (à ne pas considérer comme vérifiés)
- Bradley, « SAT-Based Model Checking without Unrolling », VMCAI 2011 (la page Springer a redirigé vers une authentification).
- Eén, Mishchenko, Brayton, « Efficient Implementation of Property Directed Reachability », FMCAD 2011 (miroir utexas rejeté par TLS, IEEE Xplore sans contenu).
- Sheeran, Singh, Stålmarck, « Checking Safety Properties Using Induction and a SAT-Solver », FMCAD 2000 (PDF illisible).
- van Eijk, « Sequential Equivalence Checking without State Space Traversal », DATE 1998 (PDF compressé illisible, seul titre et auteur lus dans les métadonnées).
- Mishchenko, Case, Brayton, Jang, « Scalable and Scalably-Verifiable Sequential Synthesis » (la source de `scorr` dans ABC ; lieu de publication incertain entre sources).
- Baumgartner et al., ICCD 2006 (SEC scalable d'IBM) : TLS rejeté.
- Diapositives YosysHQ FSiC 2023 : PDF image, contenu non extractible.

## 7. Synthèse pour ce cas
1. Les contre-exemples eqy par partition viennent de ce que chaque point de coupe est libre : il faut soit des invariants (cohérence des bits de validité du pipeline), soit un miter global.
2. Chemin le moins coûteux : dans `.eqy`, stratégie `sby` avec `engine abc pdr` puis `engine btor rIC3` (documenté) ; k-induction avec `depth` grand n'aboutit pas si l'invariant manque.
3. Pour les registres supprimés/fusionnés/retimés : candidats invariants par simulation (approche 4.1) ou `dsec`/`dprove` d'ABC sur un miter AIGER.
4. Multiplieur : isoler (section 5), ou AVR (3.4) pour limiter le bit-blasting.
5. Initialisation : `sim -r` ou `setundef` (1.3) pour fixer l'état initial des flops Bluespec.
