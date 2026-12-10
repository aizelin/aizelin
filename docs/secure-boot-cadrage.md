# Démarrage sécurisé Ed25519 + SHA-512 — cadrage (2026-11-26)

**Français** · [English](secure-boot-cadrage.en.md)

Projet 12 (le cadrage voie bedrock2 d'Ed25519 seul : [secure-boot-bedrock2-cadrage.md](secure-boot-bedrock2-cadrage.md)).  Cadrage seul : aucune preuve ni aucun code touchés. Relevé sur `main` (baaf9d1), dans le clone WSL `~/iso-clone-fc856d8/deps/bedrock2` et le dépôt ; rien téléchargé.

## 1. Ce qui existe
- bedrock2 (sous-module) : `bedrock2Examples` contient `chacha20`, `cswap`, `ct`, `full_add/sub/mul`, `u320_add`, `memequal`, `kyberslash`, mais **ni SHA-256/512 ni Ed25519**. `fiat-crypto-bedrock2` n'est pas dans le dépôt. D'après la mémoire de l'auteur, non vérifié hors ligne : il fournit l'arithmétique de corps de Curve25519 en bedrock2 et X25519, pas la vérification Ed25519 (arithmétique d'Edwards, SHA-512, décodage des points).
- opam, interrupteur `riscv-verified` : Rocq 9.2, sans `fiat-crypto` (`fiat-p256` et `mirage-crypto-ec` n'existent que dans l'interrupteur par défaut, en OCaml, hors preuve).
- Aizelin : programmes utilisateur en C compilés par CompCert (`build-user.sh`, `-fno-fpu`), noyau et théorèmes finaux à N = 3, PMP par processus, code immuable en mode U (C4c), RAM de 32 Kio.

## 2. Disposition proposée
- Clé publique (32 octets) : constante du segment R-X du vérifieur, donc dans `KImageWords.v` et dans le théorème. Signature (64 octets) : en tête de la charge, même région R-X.
- Vérifieur : un processus utilisateur (code + pile propres, RW sur son seul mot de verdict à une adresse fixe), qui hache la charge, vérifie la signature, écrit le mot `OK`.
- Porte : la routine PMP de la charge (`KernelPmpSnip`, 15 mots, déjà prouvée) lit le mot de verdict et n'accorde le droit X sur la charge que s'il vaut `OK`. Sinon le fetch est une faute (cause 1/12 déjà traitée). Le noyau ne change pas.
- Immuabilité : le code d'un processus n'est écrit par personne en mode U (isolation déjà démontrée) ; le verdict sur les octets du reset vaut donc pour les octets exécutés.

## 3. Théorème visé
Depuis le reset, pour tout instant `t` : si le matériel exécute en mode U une instruction à une adresse de la charge, alors le mot de verdict valait `OK`, écrit par le vérifieur, et `Ed25519.verify(pk, sig, octets_de_la_charge)` = vrai, pour la spécification RFC 8032 écrite en Rocq. « Code non signé jamais exécuté ». Il ne dit **pas** que la signature est infalsifiable (hypothèse cryptographique, hors preuve) ni que la clé n'a pas fuité.

## 4. Étapes (jours de travail ; travail parallèle en parallèle ≈ ×0,6)
1. Sans preuve : vérifieur en C (SHA-512 sur paires de mots, Ed25519 par double-et-ajoute), compilé par CompCert, comparé à `openssl pkeyutl` (signatures valides, une par octet altéré) en `image-emu.py` et en Verilator ; porte en assembleur dans la routine. 5–8 j.
2. Périmètre minimal (voir §6) : porte + empreinte épinglée, théorème « charge exécutée ⇒ verdict OK » : 10–15 j.
3. SHA-512 en bedrock2 avec preuve contre la spécification FIPS 180-4 en Rocq : 15–25 j.
4. Arithmétique du corps 2²⁵⁵−19 et courbe d'Edwards en bedrock2, lien avec la spécification de la courbe : 40–80 j ; calcul de Fiat Crypto réutilisable ou non, à établir.
5. Enchaînement avec `hw_system`, `tcb.md`, vérification en clone neuf : 8–12 j.
Total, preuve complète : 80–140 j, soit 4–7 mois. Seule l'étape 1 est certaine.

## 5. Risques
- **Principal : la preuve de la vérification Ed25519** (étape 4) n'a pas de point de départ dans le dépôt ni, à ma connaissance, dans bedrock2 : c'est un projet de recherche à part entière.
- RAM : un vérifieur de 10–20 Kio (code, constantes, pile de l'arithmétique) ne tient pas dans les 32 Kio avec les deux programmes actuels : il faut une image dédiée sans producteur/consommateur ou une RAM plus grande (T6, `system.v`).
- Trois processus utilisés (N = 3) : vérifieur + charge + oisif (ou N = 4 : refaire l'étape « identité par table »).
- Temps : sans table précalculée, des dizaines de millions de cycles à 7,3 MHz (ASIC) ; pas gênant au démarrage.

## 6. Ce qui se teste sans preuve, et départ recommandé
Tests : étape 1 en entier (vecteurs RFC 8032 et signatures `openssl`, charge falsifiée refusée, faute de fetch observée dans le RTL), sans toucher à Rocq.
Départ : **épingler l'empreinte SHA-512** de la charge dans l'image (pas de signature), vérifieur + porte, théorème « charge exécutée ⇒ le hachage calculé égale l'empreinte épinglée », SHA-512 prouvé contre FIPS 180-4. Cela fixe l'architecture (porte, verdict, immuabilité) et le coût de la preuve de hachage ; Ed25519 vient ensuite, seulement si la vérification de la courbe est jugée à portée.

## 7. Résultat de l'étape 1 SHA-512 (sans preuve)
- `sw/sha512/` : SHA-512 en C sans libc, sur paires de mots de 32 bits, compilé par CompCert (`-O1 -fno-fpu`, gardes flottant/gp/tp de `build-user.sh` rejouées) ; empreinte épinglée dans le rodata (`pinned`), verdict écrit à 0x3FF0 et sur le port.
- `scripts/sha512-test.sh` + `sha512-emu.py` (interpréteur d'`image-emu.py`) : 17 cas passent, dont les trois vecteurs FIPS 180-4 (« abc », vide, 112 octets) et les frontières de bloc ; empreinte ou charge altérée d'un bit : refusée.
- Taille : 2 608 octets (code 1 768 + constantes 768, dont 640 de `K`) ; pile ≈ 1,2 Kio (états, 160 mots de calendrier, tampon de 256). Tient dans une partition de 4 Kio.
- Coût : ≈ 14 900 instructions par bloc de 128 octets (15,6 k pour la chaîne vide, 466 776 pour 4 Kio, ≈ 114 par octet) ; borne en cycles ×9 (un retrait au moins tous les 9 cycles, T14) : ≈ 134 k cycles par bloc, soit 18 ms à 7,3 MHz. Non mesuré en Verilator (image dédiée non construite) ni intégré à l'image ni à la porte.

## 8. Image de test avec porte (sans preuve)
- `scripts/boot-porte-test.sh` : vérifieur de §7 compilé avec `-DGATE` (`sw/sha512/`) + charge de test (`sw/boot-porte/`, 124 octets, écrit « Hello payload »). Le vérifieur écrit `Y`/`N` sur le port ; si le hachage égale l'empreinte épinglée il saute à `DESC[0]`, sinon il s'arrête (`for (;;)`). Ce n'est pas l'image de production.
- Disposition (RAM 32 Kio) : vérifieur et constantes 0x0000–0x0FFF (2 584 octets), charge 0x2000–0x2FFF, pile sous 0x3F00, descripteur 0x3F00, empreinte calculée 0x3F80, verdict 0x3FF0. **La charge doit être sous 0x4000** : la mémoire d'instructions du RTL (2¹² mots) renvoie tout fetch plus haut à 0x0000 (une première charge à 0x4000 relançait le vérifieur ; trouvé en Verilator, invisible à l'interpréteur).
- Interpréteur (`boot-porte-emu.py`) : charge valide → `Y` puis le message ; 125 falsifications (chaque octet de la charge changé d'un bit, empreinte changée) → `N` seul, **aucun pc dans la charge à aucun pas**.
- Verilator (`nproc-sim.sh` sur `…/hex/valide` et `…/falsifiee`, 400 000 cycles) : valide → `YHello payload` ; falsifiée (un bit) → `N` seul. Le banc n'observe que le port : l'absence d'exécution de la charge y vaut par l'absence de son message, pas par une trace de retrait.
- Coût : 30 889 instructions avant le saut (124 octets : 2 blocs ; ≈ 15 k par bloc), borne 9 cycles/instruction : 278 k cycles ; mesuré en RTL : `Y` au cycle 86 263 (≈ 2,8 cycles/instruction), soit ≈ 12 ms à 7,3 MHz.

## 9. Cadrage de la preuve « charge exécutée ⇒ hachage = empreinte » (cadrage seul, aucun code ni preuve touchés)
**Énoncé visé (P).** Pour l'image de porte `I` (vérifieur `V`, empreinte `H0` dans son rodata, charge à 0x2000, §8) : dans toute exécution depuis le reset, si le pc atteint la zone de charge, alors, au premier pas `t0` où c'est le cas, `SHA512_spec(octets de la charge en mémoire à t0) = H0`, la charge n'ayant pas été écrite entre le calcul du hachage et `t0`. Le premier pas suffit : après le saut la charge fait ce qu'elle veut.

**Obligations.**
1. *Spécification.* `SHA512_spec` en Rocq d'après FIPS 180-4 (rembourrage, 80 tours, constantes `K`), sur listes d'octets, recoupée par les trois vecteurs de §7. À écrire ; rien de réutilisable retrouvé (aucune preuve SHA-512 en Rocq, voir le cadrage Ed25519).
2. *Correction fonctionnelle du code machine* : à la sortie du vérifieur, les 64 octets à 0x3F80 valent `SHA512_spec` de la charge. C'est le gros du travail (arithmétique 64 bits en paires de mots de 32, boucles à invariants, 1 768 octets de code). Trois voies : (A) binaire CompCert actuel : exige le pont T8, non fermé (dix axiomes) et à refaire pour ce binaire ; (B) réécriture en bedrock2, compilée par `compiler_correct_wp` comme le noyau : sans axiome nouveau, voie recommandée ; (C) assembleur écrit à la main et prouvé directement contre riscv-coq (comme `boot.s`) : même garantie, plus de travail par instruction. Le binaire CompCert de §7–8 ne sert alors que de témoin de test.
3. *Sûreté du saut* : le seul chemin vers la charge est le saut indirect de la porte, gardé par `diff == 0`, et `diff == 0` ⇔ les 64 octets calculés égalent ceux de `H0`. À démontrer sur le code machine : aucun autre saut indirect, retour ni pointeur de fonction n'y mène (contrôlé aujourd'hui par simulation seulement : 125 falsifications, §8).
4. *Immuabilité (TOCTOU)* : entre la fin du hachage et le saut, la charge est inchangée. Il faut montrer que les écritures de `V` restent dans la pile, le tampon, 0x3F80 et 0x3FF0 (en mode M il n'y a pas de PMP : preuve d'adresses, débordement de pile compris), qu'aucune interruption n'est prise (mise sous tension : `mstatus.MIE` = 0, `hw_ok`) et qu'aucun autre écrivain ne touche la RAM (seul le cœur écrit sur le bus de `system.v`, vérifié par T6).
5. *Niveau du théorème.* `hw_system` et `system_from_reset` portent sur l'image du noyau (`imgP`), pas sur `I` : ils ne se transportent pas tels quels. À vérifier d'abord si `kamiStep_priv_sound` (processeur ⇒ spécification privilégiée) et `exec_step` (`SpecExec.v`) s'appliquent à toute image : si oui, P s'énonce sur la spécification ISA puis se reporte au processeur pipeliné ; sinon il faut généraliser ces énoncés. Pas de vivacité : P ne dit pas que la charge est atteinte, seulement ce qui vaut si elle l'est (la borne de §8 vient de T14, 9 cycles par retrait).
6. *Intégration au noyau* : si la charge est l'image du noyau, il faut l'état de `system_from_reset` à son entrée ; or `V` occupe 0x0000, où le noyau veut son code de reset (`boot.s`). Copie en 0x0000 ou recouvrement : non tranché, touche la disposition de l'image et `KImageWords.v`.

**Ce que P ne dit pas.** Que la charge est authentique (l'empreinte vient du constructeur et figure dans les octets prouvés) ; qu'aucune autre charge n'a le même hachage (résistance aux collisions de SHA-512 : hypothèse cryptographique, hors preuve) ; rien de l'exécution de la charge ; ni la durée.

**Jalons (jours, voie B).** (1) spécification FIPS + vecteurs : 3–4 ; (2) SHA-512 en bedrock2 et correction fonctionnelle : 12–18 ; (3) porte, sûreté du saut et immuabilité sur le binaire compilé : 5–8 ; (4) niveau du théorème et composition avec le reset : 4–8 ; (5) `Print Assumptions`, `tcb.md`, clone neuf : 3–4. Total 27–42 j (estimation non mesurée), à comparer à l'étape 3 du cadrage Ed25519. Point de décision après (1)–(2) : le code bedrock2 tient-il dans 4 Kio et dans la borne de cycles de §7 ?
