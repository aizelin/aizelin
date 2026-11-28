# N processus — variante relais (producteur → relais → consommateur)

**Français** · [English](n-processus-relais.en.md)

Suite du [cadrage](n-processus-cadrage.md) (§4 : « un relais vient ensuite, séparément »). Le troisième processus ne cède plus seulement la main : il transporte le message du producteur au consommateur.

## Conception
- **Aucune file ni aucune table nouvelle.** Les deux endpoints existants changent de rôle : endpoint 0 = producteur (domaine 0) → relais (domaine 2), endpoint 1 = relais → consommateur (domaine 1). Tables `TSRC = [0, 2]`, `TDST = [2, 1]` (au lieu de `[0, 1]`, `[1, 0]`).
- **Producteur inchangé.** Le consommateur reçoit sur l'endpoint 1 : `sw/user/consumer-relais.c`, compilé par CompCert, ne diffère du binaire actuel que par une instruction (0x3028 : `li a0,0` → `li a0,1`), contrôlé par `relais-step0.sh` (`consumer.diff`).
- **Relais en assembleur, sans mémoire** (`sw/user/relay.s`, 10 instructions à 0x1C00) : `recv(0)` avec la sentinelle 0xFFFFFFFF dans a1, puis `send(1, a1)` si un message est arrivé. Ni pile, ni chargement, ni rangement : la PMP du processus 2 (`cfgP2`, R-X sur [0x1C00, 0x1E00)) et `OwnSt cfgP2` vide restent valables. Deux sites `ecall` (0x1C0C, 0x1C20), reprises 0x1C10 et 0x1C24.
- **Débit.** Chaque `ecall` rend la main. Le producteur fournit un caractère tous les deux de ses tours (`send`, `yield`), le consommateur en lit un tous les deux tours (`recv`, `yield`). Le relais n'a pas de `yield` : un `recv` sur file vide en tient lieu, d'où un caractère tous les deux tours lui aussi. Une première version avec `yield` (trois tours par caractère) remplissait la file 0 (capacité 4) : envois refusés, caractères perdus (contrôle D en échec).

## Étape 0 : contrôles sans preuve (`scripts/relais-step0.sh`)
Compile `consumer.c` et `consumer-relais.c` (`build-user.sh`, `PROGS`), assemble le relais, construit l'image par `mk-image.py --relais` à partir du `KImageWords.v` à trois processus (la région du consommateur doit contenir le binaire actuel), puis :
- `nproc-check.py --relais` (interpréteur, 600 000 instructions) : A (PMP statique, 0 écart pour les trois processus), B (aucun accès mémoire du relais ; tous les accès dans la région de leur processus), C (tourniquet 0, 1, 2 sur 1 984 `ecall`), D (329 caractères, message répété), R (le producteur n'envoie que sur 0, le consommateur ne reçoit que sur 1, le relais reçoit sur 0 et n'envoie que sur 1 ; ses 330 envois sont le message dans l'ordre) : OK.
- `nproc-sim.sh` (Verilator, RTL d'`isa-conf2`, 3 M cycles) : 456 caractères, « Hello from CompCert » répété sans écart (490 avec la boucle idle).

## Pour les preuves (étapes suivantes)
1. Image : `KImageWords.v` régénéré (`hex-to-coq.py`), segments du consommateur et du processus 2 dans `KImageHex`/`KImageHex2`, tables `TSRC`/`TDST` dans `KImageStat`, longueur du code du processus 2 (10 mots au lieu de 5).
2. `UT` du relais (remplace `KernelUIdle`) : deux points d'arrêt, la valeur reçue en a1 est quelconque (branchement `beq` sur la sentinelle) ; aucune règle mémoire.
3. `UT` du consommateur : une immédiate change (`a0 = 1`), les preuves de `KernelUCons*` se rejouent sur le nouveau binaire.
4. Sortie (`KOut`) : le caractère passe par deux files ; l'automate et la mesure `mu` suivent la file 0 puis la file 1, et le relais devient une phase avec action (`Recv 0`, `Send 1`).
5. T8 : le consommateur reçoit sur l'endpoint 1 (`T8ConsMsg*`), `T8MsgQueue.phase2_mbox0` ne vaut plus (le relais vide la file 0).
6. Isolation (`KIsoMem`, `KHwIso`, `KHwNI`) : inchangée sur la mémoire (le relais ne range rien) ; la non-interférence doit admettre le flux 0 → 2 → 1 de la politique.

## Reprise
Base de calcul : `~/main-neuf2` (2d559e0) et `~/main-neuf2-out/kb` sur pc2, copiés dans `~/relais-w/{proc,kb}` ; `~/relais-w/mk.sh` (Makefile généré par `rocq dep`, fichiers de `proc/` pour `proofs/priv`, de `kb/` pour `proofs/kernel`). Piège : les dépendances entre fichiers de `kb/` ne sont pas toutes vues par `rocq dep` (un `KChain4.vo` périmé reste « à jour ») : après un changement de `KernelProgs`, effacer `kb/*.vo` et tout reconstruire.
- **Lot 1 (image) fait.** `idle_prog` (nom conservé) = les 10 mots du relais (`KernelProgs`), `KImageWords.v` régénéré par `hex-to-coq.py` depuis `relais-step0` (6 lignes de données changées), `len_idle = 10`, `KernelUProd` (`XAt … 10`, `FarCode … 10`), `KImageEx`/`KHwIrq` (7168..7208), `KChain8`, `KImageHex` (segment 0x1C28).
- **Lot 2 (`UT` du relais) fait.** `KernelUIdle` : `iphase_start` (0x1C00 → `ecall` 0x1C0C, `RelRecvRp` : a7 = 2, a0 = 0, a1 = −1), `iphase_resume` (0x1C10 → `RelAfter (a1)` : a1 = −1 → 0x1C0C, sinon `ecall` 0x1C20, `RelSendRp a1` : a7 = 1, a0 = 1, a1 = message), `iphase_resume2` (0x1C24 → 0x1C0C) ; `KernelUIdleN` (4, 6 et 5 instructions) ; `KernelUSys` (`USt3` : 0x1C00, 0x1C10, 0x1C24 ; `TrapSite`) ; `KernelUSysN` ; `KernelUSysR` (`ValsAt`, `valsJt`/`valsJf`).
- **Lot 3 (consommateur) fait côté image et phases** : `cons_prog`/`cons_words` (0x3028 : `li a0,1`), `RecvV` (a0 = 1), tables `TSRC = [0, 2]`, `TDST = [2, 1]` dans `KImageEx`, `KImageHex`, `KImageHex2`, `KImageStat`, `KSafeImg`. Compilé sur pc2 (`~/relais-w`, `serial.sh` : ordre de `kernel-build.sh`, un fichier à la fois) : tout jusqu'à `KFinalC`, `KHw`, `KHwIso`, `KHwNI` inclus ; échecs attendus : `KOut` et dépendants (`KTwoRun`, `KHwOut`, `KLive`, `KHwLive`, `KHwProg`, `KSpecRun`, `KHwSysOut`, `KBoundSys`, `KBoundDischarge`, `KSafeN`, `KHwSimN`, `KHwCycles`, `KResetN`, `KServed`). Axiomes (8 `Print Assumptions`, dont `system_from_reset_C`, `hw_system`, `hw_system_iso`, `hw_system_ni`) : `propositional_extensionality` et `functional_extensionality_dep` seulement.
- **Lot 4 (sortie) fait** : `KOut` réécrit (automate à 11 états A, B, GB, T4, T5, S6, S1–S5 sur les files 0 et 1, mesure `mu k rg pc` de 1 à 12, `goodO_step_m` : `muS k s' < muS k s` ou `GoodO (S k)`), `KTwoRun.canon_regs` sur 9 pc (relais 0x1C00, 0x1C10, 0x1C24), borne `6 * (17 + …)` devenue `12 * (17 + …)` (`KLive`, `KBoundSys`, `KBoundDischarge`, `KSafeN`, `KHwCycles`). Compilé sur pc2 jusqu'à `KServed` ; aucun `Admitted`.
- **À faire ensuite** : T8 (`T8ConsMsg*`, `phase2_mbox0`) et non-interférence. `KUConImg` : motifs de `TrapSite` à 6 disjonctions (fait). Piège : `rocq dep` ne donne pas l'ordre entre fichiers de `kb/`, d'où `serial.sh`.
