# PDK sky130 : les temps du `.lib` contre une simulation SPICE (2026-11-10)

**Français** · [English](pdk-temps.en.md)

Complète [reduire-la-confiance.md](reduire-la-confiance.md) (§ PDK sky130), où la **fonction logique** des cellules était contrôlée (`scripts/pdk-cell-check.py`) mais pas leurs **temps**. Ici : pour les dix cellules combinatoires les plus utilisées du cœur ASIC, le délai de propagation et la pente de sortie du `.lib` (coin `tt_025C_1v80`) sont comparés à une simulation ngspice du dessin extrait de la cellule avec les modèles BSIM4 du PDK. Aucun axiome ajouté ; aucune ligne de [tcb.md](tcb.md) modifiée (le `.lib` reste admis, le lien est mieux caractérisé).

## Verdict chiffré

**Le `.lib` tt est cohérent avec les modèles du PDK à 25 % près sur chacun des 624 points simulés (écart médian 2,2 %, moyen 3,8 %, maximal 24,0 %, 104,8 ps au plus)**, à condition de comparer à une cellule extraite du dessin *avec ses capacités et ses résistances parasites* ([pdk-timing.txt](trust-reduce/pdk-timing.txt)). Pris séparément : **délais** (312 points) maximum 14,4 %, médiane 1,2 % ; **pentes de sortie** (312 points) maximum 24,0 %, médiane 4,1 %. Aucune cellule hors tolérance ; les points sur les nœuds de la grille du `.lib` (312) et hors grille (312, interpolation bilinéaire comme en STA) donnent la même chose (maximum 24,0 % et 20,0 %, médianes 2,0 % et 2,5 %).

| Cellule | Instances | Points | Écart max | Écart médian |
|---|---:|---:|---:|---:|
| `clkdlybuf4s25_1` | 4 347 | 24 | 12,6 % | 2,0 % |
| `or2_2` | 3 493 | 48 | 15,0 % | 2,7 % |
| `nand2_2` | 3 185 | 48 | **24,0 %** | 6,3 % |
| `nor2_2` | 2 861 | 48 | 20,5 % | 5,7 % |
| `a22o_2` | 2 706 | 96 | 11,2 % | 0,0 % |
| `buf_4` | 2 604 | 24 | 13,6 % | 4,1 % |
| `o211a_2` | 2 269 | 96 | 8,5 % | 1,6 % |
| `xnor2_2` | 2 209 | 96 | 18,2 % | 5,4 % |
| `clkbuf_4` | 1 965 | 24 | 11,5 % | 2,5 % |
| `a221o_2` | 1 894 | 120 | 5,8 % | 0,0 % |

Ces dix types font **27 533 des 49 808 instances combinatoires (55,3 %)** de `mkTop.pnl.v` (routage final de l'étude J9, `core12`) ; le classement complet est en tête de [pdk-timing.txt](trust-reduce/pdk-timing.txt). Les 796 930 autres instances sont du remplissage, du découplage et des prises (`decap_3`, `tapvpwrvgnd_1`, `fill_1/2`), 2 843 bascules (`dfxtp_2/4`), 1 793 diodes et 40 `conb_1`, hors de ce contrôle.

Biais signé (écart `lib − spice`, médiane) : délais, front de sortie descendant 0,0 %, montant −1,4 % ; pentes de sortie, descendant 0,0 %, **montant −5,6 %** (le `.lib` est plus *rapide* que le SPICE, jusqu'à −24 % sur `nand2_2`, `nor2_2`, `or2_2`). L'écart n'est pas nul mais il est du même ordre pour tous, sans cellule aberrante.

### Pourquoi la référence est le dessin extrait avec R et C

Le même contrôle, mêmes points, contre trois SPICE de la même cellule :

| SPICE de la cellule | Écart max | Écart médian | Signe | Fichier |
|---|---:|---:|---|---|
| `sky130_fd_sc_hd.spice` (schéma, sans parasites) | 118,6 % | 26,3 % | `.lib` plus lent partout | [pdk-timing-schema.txt](trust-reduce/pdk-timing-schema.txt) |
| extraction Magic, **capacités seules** | 50,1 % | 7,8 % | `.lib` plus lent (`xnor2_2` descendant : médiane +26,5 %) | [pdk-timing-capa.txt](trust-reduce/pdk-timing-capa.txt) |
| extraction Magic, **capacités et résistances** | **24,0 %** | **2,2 %** | ± (plus rapide en pente montante) | [pdk-timing.txt](trust-reduce/pdk-timing.txt) |

Le SPICE de schéma du PDK (celui qu'utilise le LVS) n'a ni diffusions ni câblage : il va 26 % plus vite que le `.lib` en médiane. Ce n'est donc pas la bonne référence pour les temps, et c'est ce que montre l'expérience : le `.lib` a été caractérisé sur un dessin extrait avec résistances. Les dix `.spice` extraits sont dans [trust-reduce/pdk-timing-pex/](trust-reduce/pdk-timing-pex/) pour rejouer le contrôle sans Magic.

### Les coins `ss` et `ff` contre leurs propres modèles

Même contrôle, mêmes cellules et mêmes points, avec `--corner ss --temp 100 --vdd 1.6` contre `sky130_fd_sc_hd__ss_100C_1v60.lib` et `--corner ff --temp -40 --vdd 1.95` contre `ff_n40C_1v95.lib` (le dessin extrait est le même) :

| Coin | Points | Écart max | Écart médian | Biais signé (médiane) | Hors tolérance | Fichier |
|---|---:|---:|---:|---:|---:|---|
| `ss_100C_1v60` | 624 | 22,9 % (337,7 ps) | 2,8 % | 0,0 % | 0 | [pdk-timing-coin-ss.txt](trust-reduce/pdk-timing-coin-ss.txt) |
| `ff_n40C_1v95` | 624 | 23,4 % (99,4 ps) | 4,9 % | −4,9 % (`.lib` plus rapide) | 0 | [pdk-timing-coin-ff.txt](trust-reduce/pdk-timing-coin-ff.txt) |

Trois des neuf coins de la STA de J9 sont donc contrôlés (`tt_025C_1v80`, `ss_100C_1v60`, `ff_n40C_1v95`) ; les six autres (`ss_n40C_1v76`, `ff_100C_1v95`, `tt_100C_1v80`…) ne le sont pas, de même que les modèles `sf`/`fs` (coins de transistors croisés) éventuels.

## Ce qui a tourné

Dans WSL, ngspice 42 (installé sans droits d'administration dans `~/ext/ngspice`), modèles `sky130.lib.spice` coin `tt`, `.temp 25`, 1,8 V, `scale=1e-6` ; une demi-heure pour dix cellules avec trois ngspice en parallèle (1,5 Go chacun).

```bash
# 1. extraction du dessin des cellules (Magic de LibreLane, ~/asic-tools) : capacités ET résistances
bash scripts/pdk-timing-pex.sh ~/pdk-timing-pex clkdlybuf4s25_1 or2_2 nand2_2 nor2_2 a22o_2 buf_4 o211a_2 xnor2_2 clkbuf_4 a221o_2
# 2. simulation et comparaison (code de sortie 0 si tous les points sont dans la tolérance)
P=~/asic-tools/pdk/ciel/sky130/versions/*/sky130B
LD_LIBRARY_PATH=$(ls -d ~/ext/ngspice/usr/lib/*-linux-gnu) python3 -I scripts/pdk-timing-check.py \
  --spice ~/pdk-timing-pex --lib $P/libs.ref/sky130_fd_sc_hd/lib/sky130_fd_sc_hd__tt_025C_1v80.lib \
  --models $P/libs.tech/ngspice/sky130.lib.spice --corner tt --ngspice ~/ext/ngspice/usr/bin/ngspice \
  --ngspice-lib "$LD_LIBRARY_PATH" --cells <mkTop.pnl.v> --top 10 --jobs 3 --work ~/pdk-timing-work
```

Méthode, point par point :

- **Cellules** : les dix types combinatoires ayant des arcs de délai les plus nombreux dans `mkTop.pnl.v` (comptés par le script, classement imprimé).
- **Points** (par arc, par état) : six couples (pente d'entrée 20-80 %, charge). Trois **sur des nœuds de la grille** du `.lib` (indices 1, 3, 5 des deux axes) et trois **hors grille** : pentes 0,03, 0,12 et 0,45 ns, charge au milieu géométrique de deux nœuds de charge (cas où l'interpolation bilinéaire du `.lib` est la plus sollicitée).
- **Entrée** : rampe linéaire de 0 à 1,8 V dont la pente 20-80 % vaut la pente demandée ; front montant puis descendant dans la même simulation. **Sortie** : capacité de la charge. **Mesures** comme les définit le `.lib` : délai de 50 % de l'entrée à 50 % de la sortie, pente de sortie de 20 % à 80 %.
- **États des autres entrées** : tous ceux qui sensibilisent l'arc (la sortie change avec l'entrée d'après la fonction du `.lib`), restreints à la condition `when` du groupe `timing` s'il en a une et au sens `positive_unate`/`negative_unate` du groupe (`xnor2`, `mux` : un groupe par sens) ; au plus quatre états régulièrement répartis par arc. Quand le groupe n'a pas de `when`, le `.lib` ne donne qu'une valeur pour tous ces états : elle est comparée à l'enveloppe [min, max] des états simulés (écart à la borne la plus proche). **C'est plus faible qu'une comparaison état par état** : une valeur du `.lib` n'importe où dans l'enveloppe passe.
- **Comparaison** : la valeur du `.lib` est interpolée aux mêmes points (bilinéaire). Tolérance : écart ≤ max(25 % × SPICE, 10 ps) ; le plancher de 10 ps évite de juger en pourcentage des valeurs de l'ordre de la précision de mesure.

### Justification de la tolérance (25 %)

Elle est choisie comme un seuil de **séparation**, pas comme une précision. Le même `.lib` d'un autre coin est un défaut réaliste (mauvais fichier) : testé aux mêmes expériences contre le SPICE tt, `ss_100C_1v60` s'écarte de 66 % en médiane et `ff_n40C_1v95` de 33 % ([pdk-timing-coins.txt](trust-reduce/pdk-timing-coins.txt)). Un seuil de 25 % tombe sous le second et au-dessus de l'écart du coin tt (24,0 % au plus). **Honnêteté : le seuil a été fixé après avoir vu les résultats de deux cellules (`nand2_2`, `xnor2_2`, maximum 24 %) ; la marge au maximum observé est d'un point.** Il faut lire les médianes (délais 1,2 %, pentes 4,1 %) comme la précision de l'accord, et le 25 % comme « pas un autre coin, pas un `.lib` faux d'un quart ».

## Contre-épreuves (le contrôle doit refuser un `.lib` faux)

Sur les mêmes simulations ([pdk-timing-mutants.txt](trust-reduce/pdk-timing-mutants.txt), [pdk-timing-coins.txt](trust-reduce/pdk-timing-coins.txt)) :

| `.lib` faussé | Résultat |
|---|---|
| toutes les valeurs × 1,5 ou × 0,6 | **10 cellules sur 10 refusées** (119/120 et 114/120 points refusés pour `a221o_2`) |
| toutes les valeurs × 1,3 ou × 0,77 | **10 sur 10 refusées** (de 8/24 à 62/96 points refusés par cellule) |
| coin `ss_100C_1v60` à la place de `tt` | refusé : écart médian 66,0 %, maximal 127,7 %, les 10 cellules hors tolérance |
| coin `ff_n40C_1v95` à la place de `tt` | refusé : écart médian 32,8 %, maximal 50,9 %, les 10 cellules hors tolérance |

Un écart de 30 % sur tout le `.lib` est donc vu cellule par cellule. Une erreur isolée plus petite que 25 % sur un seul arc ne le serait pas.

## Ce que cela établit, ce que cela n'établit pas

**Établit.** Pour 55 % des cellules combinatoires du cœur, les temps du `.lib` aux coins tt, ss et ff cités (le texte qui suit détaille tt ; ss et ff donnent 22,9 % et 23,4 % au plus) (délai et pente de sortie, sur la plage de pentes et de charges de la table, pentes d'entrée de 0,02 à 0,65 ns, charges de 1 fF à 0,3 pF selon la cellule) ne sont pas des nombres arbitraires : une simulation indépendante des transistors, avec les modèles BSIM4 que livre le PDK et le dessin de la cellule, redonne les mêmes valeurs à 25 % près (2 % en médiane). Avec la fonction logique ([reduire-la-confiance.md](reduire-la-confiance.md)), la cohérence `.lib` ↔ modèles du PDK est donc contrôlée pour ces cellules à ce coin.

**N'établit pas.**
- Que les modèles BSIM4 décrivent les transistors fabriqués (ni que le dessin est fabricable) : irréductible, voir « Fonderie » dans [reduire-la-confiance.md](reduire-la-confiance.md). Un accord `.lib` ↔ modèles ne dit rien d'un écart modèles ↔ silicium.
- Les 112 autres types de cellules combinatoires (44,7 % des instances), les **bascules** (`dfxtp_2/4`, 2 843 instances : horloge→sortie, temps d'établissement et de maintien non contrôlés) et les cellules d'horloge spéciales.
- Les autres coins et conditions : seuls `tt_025C_1v80`, `ss_100C_1v60` et `ff_n40C_1v95` sont comparés à un SPICE de même coin ; les autres `.lib` de la STA de J9 (neuf coins) ne le sont pas (≈ 30 min de calcul par coin).
- Le câblage entre cellules (les résistances et capacités d'interconnexion sont ajoutées par l'outil de STA, pas par le `.lib`) ni les formes d'onde réelles (rampe linéaire ici, charge capacitive pure).
- Que l'extraction de Magic soit celle qui a servi à caractériser le `.lib` : elle y ressemble beaucoup mieux que le schéma (écart médian de 26 % à 2,2 %), mais l'outil et ses réglages d'origine ne sont pas connus ici. Les 24 % maximaux sur les pentes montantes de `nand2_2`/`nor2_2`/`or2_2` peuvent venir de là ou de la version de ngspice contre l'outil d'origine : non départagé.
- Une erreur isolée (un arc, un point) de moins de 25 %, ni la comparaison état par état quand le `.lib` n'a pas de condition `when` (enveloppe seulement).

## Fichiers

- `scripts/pdk-timing-check.py` (lancé avec `python3 -I`, bibliothèque standard seule) ; `scripts/pdk-timing-pex.sh` (extraction R+C par Magic).
- [trust-reduce/pdk-timing.txt](trust-reduce/pdk-timing.txt) : sortie brute de la référence (R+C), 624 points, classement des cellules en tête. [pdk-timing-capa.txt](trust-reduce/pdk-timing-capa.txt), [pdk-timing-schema.txt](trust-reduce/pdk-timing-schema.txt) : mêmes expériences, autres SPICE. [pdk-timing-mutants.txt](trust-reduce/pdk-timing-mutants.txt), [pdk-timing-coins.txt](trust-reduce/pdk-timing-coins.txt) : contre-épreuves ; [pdk-timing-coin-ss.txt](trust-reduce/pdk-timing-coin-ss.txt), [pdk-timing-coin-ff.txt](trust-reduce/pdk-timing-coin-ff.txt) : coins ss et ff contre leurs modèles. [trust-reduce/pdk-timing-pex/](trust-reduce/pdk-timing-pex/) : les dix cellules extraites.
- Pièges : Magic demande `PDK_ROOT` = dossier de la version de ciel et `PDK=sky130B` ; `sky130B.tech` introuvable sinon. Le SPICE de schéma exprime `w`/`l` en `1e+06u` : il faut `.option scale=1.0e-6`. Les `.subckt` extraits ne listent pas leurs ports dans l'ordre du SPICE de schéma : le script les relie par nom. ngspice 42 charge les modèles en une trentaine de secondes : un seul deck par cellule, une copie de la cellule par expérience.
