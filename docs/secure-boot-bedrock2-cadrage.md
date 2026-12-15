# Démarrage sécurisé Ed25519 — cadrage (2026-11-26)

**Français** · [English](secure-boot-bedrock2-cadrage.en.md)

Projet 6 de la feuille de route : un démarrage qui ne charge le noyau que si la signature Ed25519 de l'image vérifie, vérificateur exécuté sur Aizelin. Cadrage seul : aucune preuve ni installation. Les points marqués « à confirmer » viennent d'une recherche web sans résultat décisif.

## 1. Ce qu'il faut prouver
- **Existant.** `KReset.system_from_reset` : depuis le reset (pc 0, mode M), mémoire = octets de l'image `.hex` (`img_mem`), `boot.s` puis le noyau tournent, autant de phases que l'on veut (`Live imgP n`). `KHw.hw_system` le reporte sur `p4mm`. L'image est un fait : le théorème ne dit pas d'où elle vient.
- **Énoncé visé.** Pour tout contenu `blob` placé en mémoire de charge (zone hors image prouvée) : si `verify(pk, blob.msg, blob.sig)` vaut vrai, l'exécution depuis le reset atteint l'état de `system_from_reset` pour l'image portée par `blob.msg` ; sinon le vérificateur s'arrête (état de refus, pc borné) sans avoir sauté vers `blob` ni écrit hors de sa zone.
- **Trois obligations.** (1) Fonctionnelle : le code machine du vérificateur calcule le `verify` de la spécification RFC 8032 (SHA-512, arithmétique de Curve25519, décodage, équation de groupe). (2) Sûreté du saut : le saut vers le noyau n'a lieu que sur la branche « vrai ». (3) Composition : la mémoire au saut est l'image de `system_from_reset` (copie ou chargement en place, octet par octet), avec les registres et CSR qu'il suppose (`hw_okM`, registres définis).
- **Hors énoncé.** Authenticité de la clé publique (gravée dans l'image de l'étage 0, donc dans les octets prouvés) ; rollback ; révocation ; canaux auxiliaires (§4). L'étage 0 est le premier code exécuté : il remplace `boot.s` comme point d'entrée et sert de racine de confiance logicielle.

## 2. État de l'art et outils
| Brique | Existant | Compatibilité avec Aizelin |
|---|---|---|
| Arithmétique du corps 2^255−19 | Fiat Cryptography (MIT-PLV) : générateur prouvé en Rocq, sortie C ou bedrock2 (README : backend C de bedrock2, cible `make bedrock2-files`) ; utilisé dans BoringSSL et la fourche fiat de curve25519-dalek | Sortie bedrock2 : même langage et même compilateur (`compiler_correct_wp`) que le noyau, sans CompCert. Version de Rocq prise en charge par la branche courante : **à confirmer** (le README retrouvé exige Coq ≥ 8.13) ; le dépôt épingle Rocq 9.2.0, OCaml 4.14.2, bedrock2 `f3d6551` (`env/versions.env`) |
| Courbe d'Edwards, Ed25519 | Fiat Crypto formalise les courbes d'Edwards et une spécification RFC 8032 (de mémoire, **à confirmer**) ; pas de `verify` complet exécutable prouvé retrouvé | À écrire en bedrock2 (addition, doublement, multiplication double base, décodage de point, comparaison) et à prouver contre la spécification |
| SHA-512 | Aucune preuve Rocq/VST de SHA-512 retrouvée (VST : SHA-256, HMAC) ; HACL* (F*) vérifie SHA-512 et Ed25519, hors Rocq | À écrire en bedrock2 et à prouver contre une spécification FIPS 180-4 écrite en Rocq ; HACL* ne sert que de vecteurs d'essai |
| Démarrage vérifié RISC-V | OpenTitan (RSA, Dafny/Vale) ; Ed25519 + bedrock2 + processeur prouvé : rien retrouvé | Créneau libre |

Deux voies pour le code. **(A)** C compilé par CompCert 3.18 : exige le pont T8 pour toute valeur prouvée, et T8 n'est pas fermé (dix axiomes). **(B)** bedrock2 de bout en bout, compilé par `compiler_correct_wp` comme le noyau : seule voie qui garde le théorème sans axiome nouveau. Recommandation : B ; Fiat Crypto ne produit que l'arithmétique du corps (sortie bedrock2).
Les tests croisés (vecteurs RFC 8032, signatures corrompues, comparaison avec `ed25519-dalek` et HACL*) s'exécutent sans preuve, sur `SpecExec` et Verilator.

## 3. Jalons (jours de travail ; total 4–6 semaines)
| # | Jalon | Jours |
|---|---|---|
| 0 | Dépôt `aizelin-secure-boot`, épinglage d'un tag d'Aizelin, CI de reproduction, mesure de taille, choix voie A/B | 2 |
| 1 | Spécification Rocq de `verify` (RFC 8032 : SHA-512, corps, Edwards, décodage), recoupée par les vecteurs RFC | 4–5 |
| 2 | SHA-512 en bedrock2, prouvé contre la spécification | 4–5 |
| 3 | Arithmétique du corps : sortie Fiat (bedrock2) adaptée à RV32IM (pas de 64 bits natifs), branchée à la spécification | 4–6 |
| 4 | Points d'Edwards, multiplication double base, décodage, réduction mod ℓ, preuve contre la spécification | 6–8 |
| 5 | `verify` complet en bedrock2, correction fonctionnelle, tests croisés | 3–4 |
| 6 | Étage 0 : `boot0.s`, plan mémoire (clé, signature, image), saut gardé, preuve de sûreté du saut | 3–4 |
| 7 | Composition avec `system_from_reset` et l'image réelle ; `Print Assumptions` ; clone neuf | 4–6 |
| 8 | Co-simulation RTL (Verilator, durée en cycles), `tcb.md`, documentation | 2–3 |

Total 32–43 jours, 4–6 semaines avec des sessions en parallèle. Parallélisables : 1, 2, 3 ; 4 attend 3 ; 6 attend l'énoncé du jalon 1. Point de décision après le jalon 3 : taille et vitesse tenues ?

## 4. Risques
- **Taille mémoire.** La RAM est de 32 Kio ; noyau, programmes et piles en occupent déjà jusqu'à 0x8000 à N = 3 ([n-processus-cadrage.md](n-processus-cadrage.md)). SHA-512 + Ed25519 en RV32IM : de l'ordre de 10 à 20 Kio de code (estimation non mesurée) plus des tables. Il n'y a pas de ROM : l'étage 0 fait partie de l'image mémoire du reset. Options : étage 0 recouvrant puis cédant la place au noyau, ou RAM élargie (touche T6 et `system.v`, donc des preuves). À trancher au jalon 0 par une mesure sur la sortie Fiat et une première version non prouvée.
- **Chargement.** Le théorème de boot suppose l'image présente au reset. Une copie depuis un support externe (UART, flash) sort du modèle matériel prouvé : étendre T6 (périphériques) ou nommer l'écart dans `tcb.md`.
- **Preuve sur grandes mémoires.** `vm_compute` et l'unification sur des cartes de 32 768 octets débordent déjà : la vérification de l'image reste structurelle (modèle de `KImageHex*`).
- **Vitesse.** Cœur à 5,8 MHz (FPGA), 7,3 MHz (ASIC typique). Une multiplication double base coûte de l'ordre de 10^7 à 10^8 cycles (estimation), soit plusieurs secondes de démarrage ; à mesurer en simulation.
- **Temps constant.** `verify` n'a aucun secret (clé, signature, message publics) : le temps constant n'est pas requis pour la vérification. Il le serait pour une signature (hors périmètre). Le projet 17 (non-interférence du pipeline) reste indépendant.
- **Axiomes.** Voie B : aucun axiome au-delà des trois standard (`propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq`). Voie A : hérite de T8. Fiat Crypto en bibliothèque : `Print Assumptions` sur chaque lemme repris.
- **Confiance.** La spécification de `verify` écrite ici est crue conforme à la RFC 8032 (recoupée par vecteurs, comme T2 pour l'ISA). Une branche de Fiat Crypto non compatible avec Rocq 9.2 forcerait un épinglage de commit ou un portage.

## 5. Dépôt `aizelin-secure-boot` (proposé)
```
aizelin-secure-boot/
  README.md, README.en.md        état, énoncé, limites
  AIZELIN_TAG                    tag épinglé d'aizelin/aizelin-riscv
  env/versions.env               Rocq, OCaml, Fiat Crypto (commit), repris d'Aizelin
  deps/aizelin/                  sous-module au tag
  deps/fiat-crypto/              sous-module au commit
  spec/                          Ed25519.v, Sha512.v (RFC 8032, FIPS 180-4), vecteurs
  src/boot0/                     boot0.s, plan mémoire, clé publique
  src/verify/                    sha512, field, edwards, verify (bedrock2)
  proofs/                        corrections, ComposeBoot.v (lien avec KReset)
  tools/                         sign.py, mk-signed-image.py, tests croisés
  scripts/                       build, reproduction en clone neuf, check-docs
  docs/                          tcb-boot.md, etat.md (bilingues)
```
Aizelin n'est pas modifié depuis ce dépôt : si la composition exige de changer l'image ou le noyau (taille de RAM, point d'entrée), ce changement va dans `aizelin/aizelin-riscv` et le tag avance.

Sources : [README Fiat Crypto](https://github.com/mit-plv/fiat-crypto/blob/50cfe5014c6608955358cc56578a37c993d718ee/README.md), [HACL*](https://github.com/project-everest/hacl-star), [Rocq 9.2.0](https://rocq-prover.org/changelog/2026-03-30-rocq-9.2.0).

## 6. Points ouverts après le jalon 3 (2026-11-27)
- **Un seul arbre bedrock2 pour SHA-512 et le corps.** Les preuves SHA-512 (jalon 2) sont compilées contre le bedrock2 patché de l’Aizelin (`~/risc-v/deps/bedrock2`) ; celles du corps (jalon 3) contre un bedrock2 non patché de même source (`f3d6551`) compilé dans l’arbre de fiat-crypto (`~/sb3/fiat`). Les termes ne se mélangent pas tant que les deux arbres diffèrent : le jalon 4 doit recompiler fiat-crypto (`Field25519`, `AdditionChains`) contre l’arbre de l’Aizelin, ou l’inverse, avant d’assembler la table `functions` de `verify`. Ne pas faire pointer `rupicola/bedrock2` de fiat vers l’arbre de l’Aizelin par lien symbolique : le `make` de fiat y recompile en place (incident du 2026-11-27).
- **Taille.** Le corps seul pèse 18 600 octets en RV32IM (16 732 sans `carry_add` et `carry_sub`) ; SHA-512 4 476 octets. Ces tailles sont gardées pour l’instant ; la réduction (retirer les `carry_*`, partager ou dérouler moins `mul`/`square`, 7 112 et 4 160 octets) se décide une fois tout `verify` mesuré, avec la RAM de 32 Kio et le plan mémoire du jalon 6.
- Détail : `aizelin-secure-boot/docs/field25519.md`.
