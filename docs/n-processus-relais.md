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

## Reprise (preuves : rien de compilé encore)
Inventaire relevé sur `baaf9d1` (processus 2 = `idle_prog`, 5 mots) ; base de calcul : `~/main-neuf` sur pc2 (processor construit, `KernelUIdle*.vo` présents), en compilant les fichiers modifiés avec `-Q <dossier> processor` en plus.
- **Mots du relais** (`relay_words`, 10) : `0xfff00593 0x00000513 0x00200893 0x00000073 0xfff00293 0xfe5586e3 0x00100513 0x00100893 0x00000073 0xfddff06f` ; `Addi 11 0 (-1)`, `Addi 10 0 0`, `Addi 17 0 2`, `Ecall`, `Addi 5 0 (-1)`, `Beq 11 5 (-20)`, `Addi 10 0 1`, `Addi 17 0 1`, `Ecall`, `Jal 0 (-36)`.
- **À changer pour l'image** (5 → 10 mots, fin du code 0x1C14 → 0x1C28) : `KernelProgs` (`idle_prog`, `idle_words`), `KernelUProd:268` (`XAt xa 0x1C00 5`), `KImageMem` (`len_idle`), `KImageEx` (7168..7188 → 7208, 5 occurrences), `KHwIrq:47`, `KImageHex` (segments 0x1C14, lignes 105, 332, 403), `KImageHex2`, `KImageLayout`, `KChain2:85`, `KChain8` (`Hlen`), `KSafeImg`, `KImageWords.v` (régénéré depuis `relais-step0`), `mk-priv-bridge.sh` si fichier neuf.
- **`UT` du relais** (remplace `KernelUIdle`/`N`, `iphase_*`) : départ 0x1C00 → `ecall` 0x1C0C avec `a7 = 2`, `a0 = 0`, `a1 = -1` ; reprise 0x1C10 : `a1 = -1` (beq pris) → départ, sinon `ecall` 0x1C20 avec `a7 = 1`, `a0 = 1`, `a1` inchangé ; reprise 0x1C24 : `j` → départ. Outils : `UT_beq_taken`/`UT_beq_not` (modèle : `cphase_after_recv`, `KernelUCons`), `OwnSt cfgP2` vide inchangé.
- **Suites dans `KernelUSys`** : `USt3` (0x1C00, 0x1C10, 0x1C24), `TrapSite` (0x1C0C recv, 0x1C20 send), `user_UT`, `KernelUSysN`, `KernelUSysR` (`iphase_*` lignes 368–507), `KOut` (GB/GD/GF : reprises 0x1C00/0x1C10/0x1C24, le relais devient phase avec action : 6 → 8 phases environ ; mesure `mu`).
- Aucun des deux lots (image, `UT`) n'est fini : ils ne compilent qu'ensemble (le changement de `idle_prog` casse `KernelUSys` tant que `iphase_*` n'est pas réécrit).
