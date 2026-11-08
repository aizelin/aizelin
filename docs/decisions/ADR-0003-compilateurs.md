# ADR-0003 — Compilateurs : bedrock2 pour le noyau, CompCert pour le reste

**Français** · [English](ADR-0003-compilateurs.en.md)

- Statut : accepté
- Date : 2026-10-09

## Contexte
- bedrock2 → RISC-V est déjà relié par preuve à riscv-coq, mais bedrock2 est un langage bas niveau, pas du C standard.
- CompCert (3.18 au moment de la rédaction) compile le C vers RISC-V avec preuve de préservation sémantique, mais sa sémantique `Asm` n'est pas reliée à riscv-coq. Il suppose RV IMFD et l'ABI hard-float (ILP32D), sans libc. Sa version libre est limitée aux usages non commerciaux.

## Décision
- Le **noyau** est écrit en bedrock2 (théorème de compilateur déjà branché sur la spec ISA).
- Les **programmes utilisateur** sont du C freestanding compilé par CompCert.
- Le pont CompCert Asm ↔ riscv-coq est traité en deux temps : un **validateur de traduction** par programme en J6 (un décodeur Coq de riscv-coq compare le binaire final au `.s` de CompCert), puis un théorème général en J7 si le coût est raisonnable.
- Jusqu'à fermeture, l'écart figure dans `docs/tcb.md` (T7, T8, T9).

## Conséquences
- (+) Un théorème de bout en bout pour le noyau sans attendre le pont CompCert.
- (+) Du C standard pour écrire les programmes utilisateur.
- (−) Deux chaînes de compilation à maintenir, deux conventions d'appel à réconcilier (T9).
- (−) Le CPU n'a pas F/D alors que CompCert suppose ILP32D : programmes entiers uniquement.
- (−) Contrainte de licence pour tout usage commercial.

## Alternatives écartées
- **CompCert partout** : oblige à faire le pont avant tout théorème de bout en bout.
- **bedrock2 seul** : aucun écart sémantique, mais pas de compilateur « grand public ».

## Addendum (2026-11-08)

La conséquence « deux conventions d'appel à réconcilier (T9) » est sans objet : les deux conventions ne se rencontrent jamais par un appel de fonction. Le noyau (bedrock2) n'est appelé que par `ecall`, protocole défini par les trois fonctions de `sw/user/sys.s`. T9 se réduit au contrat de ces fonctions avec l'ABI de CompCert, vérifié en Rocq côté registres, et au lien C → binaire (T8) ; voir [t9-abi.md](../t9-abi.md). Le corps de cette décision (acceptée le 2026-10-09) n'est pas modifié.
