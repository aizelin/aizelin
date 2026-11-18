# T8 L6 : clôture

**Français** · [English](t8-cloture.en.md)

État de la branche `t8-compcert-riscv-coq` (rien dans `main`). Dernier rejeu complet vert : tête `6999e2a` (pc2, 2026-11-18) ; les ajouts de `2a3c64b` (`T8ProdQueue3`, `T8ConsSimEnd`) sont compilés en local, leur rejeu est suivi dans [t8-plan.md](t8-plan.md) (« Dernier rejeu »). Audit des axiomes et décompte par nom : même fichier.

## Énoncés finaux

| Énoncé | Contenu | Hypothèses |
|---|---|---|
| `T8Validate` et `T8Producer`/`T8Consumer` (449 théorèmes) | l’AST CompCert de `main` de chaque programme se relit dans le binaire livré (octets du `.elf`) ; toute altération d’un bit est refusée ; texte `.s` imprimé ≡ AST | aucune hors axiomes |
| `T8ProdSimEnd.producer_end_to_end` | depuis l’état après reset (`DynBoot`, `UHi`, `hw_okM`, `StRet` de `boot_head`), le noyau installe le producteur et, pour tout `n`, après `6 + 15 n` pas CompCert la simulation `SIMS` avec l’exécution riscv-coq tient à chaque reprise d’`ecall` | `Hp`, `Hm0`, `Hinst`, état de départ |
| `T8ConsSimEnd.consumer_end_to_end` | même chose pour le consommateur, **sur le chemin sans message** (`PRSC`, `NM`, `SIMX`) | `Hp`, `Hm0`, `Hinst`, état de départ, **`Hq` (fausse)** |
| `T8ProdQueue2.producer_queue2` | pour `n <= 3`, après `n` tours de l’exécution de `producer_end_to_end`, le journal des octets entrés dans la file 0 du noyau est `sentb n` (octet `i` de `msg`, `n+1` envois) et `SIMS` tient | celles de `producer_end_to_end` |
| `T8ProdQueue3.producer_queue_sub` | pour tout `n`, la file 0 est une sous-suite des envois | idem |

## Hypothèses nommées : vraie ou fausse dans l’exécution réelle

| Nom | Contenu | Dans l’exécution réelle |
|---|---|---|
| `Hp : Archi.ptr64 = false` | paramètre abstrait de CompCert fixé à la cible 32 bits | vraie (RV32) |
| `Hm0 : Genv.init_mem prog = Some m0` | l’initialisation de la mémoire de l’AST réussit | vraie par calcul sur l’AST ; pas rejouée comme théorème de T8 : à vérifier à la relecture |
| `Hinst : external_functions_sem = T8Sem.sys_sem` | sémantique choisie des appels externes (`sys_send`, `sys_recv`, `sys_yield`) = contrat de l’`ecall` ; `sys_sem_properties` est démontré, donc compatible avec `external_functions_properties` de CompCert | choix de modélisation, pas un fait de l’exécution : le théorème vaut pour cette sémantique |
| état de départ (`hw_okM`, `DynBoot`, `UHi`, `StRet`) | état de la machine après le reset et `boot_head` | établi pour l’image réelle par les preuves d’A2 (`boot_RT`, `system_from_reset`) ; non recomposé dans T8 |
| **`Hq`** | chaque `sys_recv` du consommateur rend `0xFFFFFFFF` | **fausse** dès qu’un message est en file ; le consommateur n’est couvert que sur le chemin sans message |
| chemin avec message | le consommateur écrit l’octet reçu par `sw` d’une adresse entière vers `0x1001200c` : pas de sémantique CompCert (`T8Cons.sw_vint_stuck`, `consumer_msg_prefix`) | **non couvert** ; ce n’est pas une hypothèse mais un trou |
| file non pleine, `n > 3` | la file a pour capacité 4 ; sur file pleine le noyau écarte l’envoi sans code de retour et le producteur ne teste pas | `producer_queue2` n’est prouvé que pour `n <= 3` ; pour `n > 3` seule la sous-suite est prouvée (la perte est possible, non établie, non exclue) |

`RoundJoint` et `StartLog` (hypothèses de `T8ProdQueue.producer_queue`) sont démontrées (`T8ProdQueueS`, `T8ProdQueue2`) ; l’ancien énoncé reste en place.

## Axiomes

Relevés `Print Assumptions` du rejeu de `6999e2a` : `Archi.ptr64`, `Asm.high_half`, `Asm.low_half`, `Events.external_functions_sem`, `Events.inline_assembly_sem` (paramètres de CompCert), `functional_extensionality_dep`, `classic`, `propositional_extensionality`, `sig_not_dec`, `sig_forall_dec` (classiques ; les deux derniers viennent de Flocq) ; aucun autre. Le détail (qui entre où, effet sur le théorème) est dans la section « Axiomes Rocq » de [tcb.md](tcb.md). `rocqchk` (tête `016b1b0`) : `rc=0` ; il liste en plus le contexte chargé (primitives `Int63`, `proof_irrelevance`, axiomes de bedrock2 et riscv-coq) sans que la correspondance avec les théorèmes de T8 soit vérifiée.

## Ce que T8 ne couvre pas

- Le port de sortie `0x1001200c` (option A de L5, décision du propriétaire du projet, 2026-11-12) : seul le contrôle d’octets (`T8Validate`) l’atteint ; l’option B ne le fermerait pas non plus ([t8-l5-port-de-sortie.md](t8-l5-port-de-sortie.md)).
- Le chemin avec message du consommateur, donc le lien entre ce que le noyau met dans la file et ce que le consommateur lit.
- L’absence de perte de messages pour `n > 3`.
- Seule `main` de chaque programme est simulée (les stubs `sys_*` ne sont pas du C compilé) ; `Ploadsymbol_high` n’est pas simulée ; l’absence d’assembleur en ligne n’est pas rejouée par un théorème ; la fidélité du dumper (patch Aizelin de `ccomp -sdump`) n’est contrôlée que par le recoupement AST/`.s` et les 42 compilations.
- La vivacité (le programme avance) et le temps : T8 ne parle que de l’équivalence des pas.

## Lignes à reporter à la fusion

- `tcb.md`, ligne T8 : reprendre les deux tableaux ; ne pas écrire « fermé » tant que `Hq` et le chemin avec message ne sont pas levés.
- `README.md`, limites : « le sens du C des programmes utilisateur est relié à riscv-coq pour le producteur ; le consommateur ne l’est que sur le chemin sans message ».
