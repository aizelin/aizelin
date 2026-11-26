# Temps constant du pipeline — cadrage (2026-11-26)

**Français** · [English](temps-constant-cadrage.en.md)

Projet 11 de la feuille de route : le temps d'exécution en cycles d'un programme ne dépend pas de ses données secrètes (anti-Spectre, pipeline `p4mm`). Cadrage seul : aucune preuve ; une mesure sous Verilator (§2).

## 1. Ce qui existe, ce qui manque
- **Valeurs, pas temps.** `KHwNI.hw_system_ni` / `KernelUserNI.user_phase_ni` : dans une phase utilisateur, registres, pc, journal ne dépendent pas de la mémoire hors région. La sémantique de Kami n'a pas d'horloge : aucun énoncé de temps n'y est écrivable.
- **Bornes supérieures seulement.** `KHwCycles.hw_char_cycles` : un caractère au plus `9 · 12 480` cycles, sous `Hgap_K` (≤ 8 cycles entre retraits, SymbiYosys) et `cyc` (T3/T6, hors Rocq). Une borne n'est pas une égalité de durée.
- **Technique voisine.** `scripts/formal-ni.sh` : deux copies de la fonction d'état suivant de `mkTop.v` (`formal-sched.py`), la donnée de la réponse à un rangement est ignorée (T6). Même schéma, étendu à toutes les données = la voie matérielle (§3).
- **Manque** : contrat de fuite, preuve sur le Verilog engendré, trace de fuite côté spécification, programmes.

## 2. Mesure (fait, `scripts/tc-mesure.sh`, `verif/temps-constant/`)
Système complet (`system.v` + `mkTop.v` figé), 48 répétitions entre deux rangements-marqueurs, 11 couples d'opérandes (0, 1, MIN, −1, MAX, diviseur 0, MIN/−1…) :
- **ALU, décalages, `mul*`, `div*`, `rem*`** : 101 cycles (indépendantes) ou 148 (chaîne dépendante), **identiques pour tous les couples**, division par zéro et MIN/−1 compris. Le diviseur est un opérateur combinatoire d'une règle (patch 0005) : le coût est dans la période d'horloge, pas dans le nombre de cycles.
- **Branches** (`beq bne blt bltu`, pris ou non) : 292 cycles dans les 24 cas. **Chargements/rangements en RAM** : 196 (4,1 cycles), 290 si dépendants ; indépendants de la donnée.
- **Écart trouvé** : durée fonction de l'**adresse** : RAM 196, MMIO (UART, CLINT) 148. Un `rd = x0` (nop) coûte 3,1 cycles contre 2,1 pour un `rd` ordinaire : fonction de l'instruction, pas de la donnée (cause non relevée).
- **Mauvais chemin** : un rangement placé après une branche prise n'atteint jamais le port mémoire (0 requête sur 48) ; pas d'effet à la Spectre observé, sans cache ni prédicteur.
- Limites : horloge d'un seul banc, rangements seuls vus au port, aucun lien avec le silicium.

## 3. Énoncé visé
Deux niveaux, jamais « tout programme est à temps constant » (faux : une branche sur un secret, un accès indexé, `ecall`) :
- **(H) matériel** : contrat de fuite = pc, adresse et sens des branches, adresses mémoire. Deux exécutions de `mkTop.v` + `system.v` qui coïncident sur le contrat (mêmes instructions, mêmes adresses) mais diffèrent sur les valeurs de registres et de mémoire ont à chaque cycle les mêmes règles tirées et la même requête mémoire (hors donnée écrite). SymbiYosys, induction sur deux copies ; l'invariant est l'égalité de l'état de contrôle (pipeline, époques, tableau de bord).
- **(S) programme** : dans la machine de spécification, une trace de fuite (pc, adresses) est définie sur `run1` ; les deux binaires ont une trace de fuite indépendante de la région secrète (par `user_ut`/`UCon`).
- (H)+(S) donnent : durée en cycles fonction de la trace de fuite seule ; l'étage (b) de `Hgap_K` (T3/T6, ouvert) est la même dette.
- Hors énoncé : temps entre processus (le noyau est coopératif, la durée d'un processus se voit dans l'ordonnancement de l'autre ; il faudrait des tranches fixes), timer, UART, silicium.

## 4. Estimation et risque
Estimation brute : (H) sur données seules 1 à 2 semaines ; (H) avec contrat de fuite 2 à 3 de plus ; (S) 2 à 3 semaines ; total 5 à 8 semaines. Calée sur l'écart passé (T14.2 : 1 jour pour 1 à 2 semaines estimées, formal-ni : deux copies en un jour), plutôt 2 à 4 semaines.
**Risque principal** : l'invariant d'induction sur deux copies de `mkTop.v` complet : états inatteignables incohérents (déjà vus en T3, T6) ; il faut l'invariant de contrôle écrit à la main. Second risque : la composition avec T3/T6 (Verilog ≠ Rocq) laisse un énoncé matériel hors du théorème Rocq.

## 5. Recommandation
1. Commencer par (H) restreint aux données : deux copies, contrat = pc/adresses/sens de branche posés en hypothèses, ensemble de règles et requêtes assertés égaux ; contre-épreuve : brancher le secret sur une adresse doit échouer.
2. Refaire la mesure avec des rangements MMIO et des programmes réels (producteur, consommateur) pour fixer la liste des classes.
3. (S) seulement si (H) passe. Le démarrage sécurisé (projet 12) n'en dépend pas : il vérifie des données publiques.

## 6. (H) restreint aux données : fait (`scripts/formal-tc.sh`, `scripts/formal-tc.py`)
Deux copies de la fonction d'état suivant de `mkTop.v` figé (`formal-sched.py`, état quelconque, un pas). Relation inductive : états égaux hors **champs de donnée** (banc de registres, adresse/`val1`/`val2`/`val` des étages d2e, e2w, donnée des files de requêtes et de réponses, `mtval`) ; mêmes entrées de contrôle. Hypothèses : mots d'instruction dans la classe, type d'opération conforme au mot, donnée de réponse libre après le chargement initial, **contrat de fuite** pour l'instruction de tête de e2w d'époque courante : même besoin de correction de pc et même pc suivant réel (donc mêmes sens de branche, cibles et issue de trap), même adresse si chargement ou rangement. Assertions : mêmes règles tirées, mêmes gardes, mêmes requêtes (hors donnée écrite), état suivant de nouveau égal hors donnée.
- `tc_alu` (ALU, `lui`, `auipc`, `jal`, `jalr`, branchements ; 17 s), `tc_alum` (+ `mul*`, `div*`, `rem*` ; 17 s), `tc_mem` (+ chargements et rangements, contrat d'adresse ; 23 s) : **prouvés** (profondeur 1, yices). `tc_cover` : exécutions à opérandes différents atteintes (non-vacuité).
- Contre-épreuves qui échouent : `tc_alu_nc` (sans contrat de pc : un branchement sur un secret change le contrôle), `tc_mem_na` (sans contrat d'adresse : un secret sur une adresse), `tc_alu_div`, `tc_mem_div` (un diviseur nul coûte un cycle de plus dans `execNm`).
- **`div`/`mulh` : pas d'écart.** Le diviseur est un opérateur combinatoire d'une seule règle ; le contrôle ne dépend ni du résultat ni des opérandes (les résultats des `*` `/` `%` sont des entrées libres propres à chaque copie). Le temps de réponse de l'opérateur est dans la période d'horloge (§2), hors de ce modèle.
- Limites : **un trap fait changer de mode sans changer la suite des pc** (cible désalignée = `mtvec`), d'où l'issue de trap dans le contrat ; `mtval` est une donnée ; CSR, `fence`, `ecall` hors classes ; l'invariant de contrôle n'a pas été écrit (états inatteignables : seuls l'accord type/mot et la classe ont suffi) ; **`system.v` non couvert** (latence RAM ou MMIO selon l'adresse, §2 : même minutage de réponses supposé dans les deux copies) ; Verilog ≠ théorème Rocq ; pas dans la CI légère (non vérifié avec Yosys 0.70). Reste (S).
