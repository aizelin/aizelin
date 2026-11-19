# T8 L6 : clôture

**Français** · [English](t8-cloture.en.md)

État de la branche `t8-compcert-riscv-coq` (rien dans `main`). Dernier rejeu complet vert : tête `3c4a99b` (PC principal, clone neuf, 2026-11-19, `T8ProdReset`, `T8KernelQ`, `T8ConsQ` et `T8ConsEmpty` compris), voir [t8-plan.md](t8-plan.md) (« Dernier rejeu »). Depuis `6999e2a` : `T8ProdQueue3` et `T8ConsSimEnd` sont ajoutés ; `T8ConsSimRounds`, `T8EcallFirstCons`, `T8EcallFirstConsFull`, `T8LinkConsC1`, `T8LinkConsC2` et `T8LinkConsC3` sont modifiés (`segment_main_cons` exporte `s'`). Audit des axiomes et décompte par nom : même fichier.

## Énoncés finaux

| Énoncé | Contenu | Hypothèses |
|---|---|---|
| `T8Validate` et `T8Producer`/`T8Consumer` (449 théorèmes) | l’AST CompCert de `main` de chaque programme se relit dans le binaire livré (octets du `.elf`) ; toute altération d’un bit est refusée ; texte `.s` imprimé ≡ AST | aucune hors axiomes |
| `T8ProdSimEnd.producer_end_to_end` | depuis l’état après reset (`DynBoot`, `UHi`, `hw_okM`, `StRet` de `boot_head`), le noyau installe le producteur et, pour tout `n`, après `6 + 15 n` pas CompCert la simulation `SIMS` avec l’exécution riscv-coq tient à chaque reprise d’`ecall` | `Hp`, `Hm0`, `Hinst`, état de départ |
| `T8ConsSimEnd.consumer_end_to_end` | démarrage et rondes du consommateur (`PRSC`, `NM`, `SIMX`), **conditionnel à `Hq`** : `Hq` est universelle sur les états `ECONC` et fausse dès la première reprise réelle (`T8ConsQ.consumer_first_recv_not_nm`) ; l’énoncé est vrai ex falso (`T8ConsEmpty.consumer_Hq_vide` : sous `Hq`, le démarrage réel atteint `False`). **Il n’établit rien sur l’exécution du consommateur de l’image ; restreindre `Hq` ne le sauve pas** ; ce n’est pas un « consommateur de bout en bout » | `Hp`, `Hm0`, `Hinst`, état de départ, **`Hq` (universelle, fausse comme proposition)** |
| `T8ProdQueue2.producer_queue2` | pour `n <= 3`, après `n` tours de l’exécution de `producer_end_to_end`, le journal des octets entrés dans la file 0 du noyau est `sentb n` (octet `i` de `msg`, `n+1` envois) et `SIMS` tient | celles de `producer_end_to_end` |
| `T8ProdQueue3.producer_queue_sub` | pour tout `n`, la file 0 est une sous-suite des envois : énoncé **faible** (`SubL [] l` est vrai), il n’exclut pas la perte de tous les messages ; le résultat exact est `producer_queue2`, `n <= 3` | idem |

## Hypothèses nommées : vraie ou fausse dans l’exécution réelle

| Nom | Contenu | Dans l’exécution réelle |
|---|---|---|
| `Hp : Archi.ptr64 = false` | paramètre abstrait de CompCert fixé à la cible 32 bits | vraie (RV32) |
| `Hm0 : Genv.init_mem prog = Some m0` | l’initialisation de la mémoire de l’AST réussit | vraie, **démontrée** : `T8Prod.init_mem_ex`, `T8Cons.init_mem_ex` (`Genv.init_mem_exists`) |
| `Hinst : external_functions_sem = T8Sem.sys_sem` | sémantique choisie des appels externes (`sys_send`, `sys_recv`, `sys_yield`) = contrat de l’`ecall` ; `sys_sem_properties` est démontré, donc compatible avec `external_functions_properties` de CompCert | choix de modélisation, pas un fait de l’exécution : le théorème vaut pour cette sémantique |
| état de départ (`hw_okM`, `DynBoot`, `UHi`, `StRet`) | état de la machine après le reset et `boot_head` | établi pour l’image réelle par `KReset.dynboot_hex2` (`DynBoot`, `UHi`, `KImageHex.R_img`) ; `StRet … s0` a la même forme que dans `KFinalC.system_runs_hex_C` (`boot_RT` donne le `StRet`) ; aucun corollaire de T8 « depuis le reset » ne l’instancie (voir le plan) |
| **`Hq`** | chaque `sys_recv` du consommateur rend `0xFFFFFFFF` | **fausse** dès qu’un message est en file ; seuls le démarrage et les segments du consommateur sont établis sans `Hq` ; ses rondes sont sous `Hq` |
| chemin avec message | le consommateur écrit l’octet reçu par `sw` d’une adresse entière vers `0x1001200c` : pas de sémantique CompCert (`T8Cons.sw_vint_stuck`, `consumer_msg_prefix`) | **non couvert** ; ce n’est pas une hypothèse mais un trou |
| file non pleine, `n > 3` | la file a pour capacité 4 ; sur file pleine le noyau écarte l’envoi sans code de retour et le producteur ne teste pas | `producer_queue2` n’est prouvé que pour `n <= 3` ; pour `n > 3` seule la sous-suite est prouvée (la perte est possible, non établie, non exclue) |

`StartLog` est le cas `n = 0` de `producer_queue2`. `RoundJoint`, sans garde de capacité, est fausse pour une file pleine (`round_joint`, `T8ProdQueue2`, exige `length lg < 4`) : elle et l’ancien énoncé `producer_queue` sont **retirés** du code.

`T8ProdReset.producer_end_to_end_reset` : `producer_end_to_end` depuis le reset de l’image (`KReset.mach_img2 regs`). Précondition exacte : `hw_okM h`, `regs_initialized regs`, `StRet … s0` sur `img_mem` (celle de `KFinalC.system_runs_hex_C`), `Hp`, `Hm0`, `Hinst` ; `DynBoot` et `UHi` viennent de `KReset.dynboot_hex2`. Mêmes dix axiomes. Compilé par la sous-session, rejoué en entier (tête `3c4a99b`).

## Axiomes

Relevés `Print Assumptions` du rejeu de `3c4a99b` : `Archi.ptr64`, `Asm.high_half`, `Asm.low_half`, `Events.external_functions_sem`, `Events.inline_assembly_sem` (paramètres de CompCert), `functional_extensionality_dep`, `classic`, `propositional_extensionality`, `sig_not_dec`, `sig_forall_dec` (classiques ; les deux derniers viennent de Flocq) ; aucun autre. Le détail (qui entre où, effet sur le théorème) est dans la section « Axiomes Rocq » de [tcb.md](tcb.md). `rocqchk` (tête `016b1b0`) : `rc=0` ; il liste en plus le contexte chargé (primitives `Int63`, `proof_irrelevance`, axiomes de bedrock2 et riscv-coq) sans que la correspondance avec les théorèmes de T8 soit vérifiée.

## Ce que T8 ne couvre pas

- Le port de sortie `0x1001200c` (option A de L5, décision du propriétaire du projet, 2026-11-12) : seul le contrôle d’octets (`T8Validate`) l’atteint ; l’option B ne le fermerait pas non plus ([t8-l5-port-de-sortie.md](t8-l5-port-de-sortie.md)).
- L’exécution réelle du consommateur au-delà du démarrage (`Hq`, ci-dessus), et son chemin avec message, donc le lien entre ce que le noyau met dans la file et ce que le consommateur lit.
- L’absence de perte de messages pour `n > 3`.
- Seule `main` de chaque programme est simulée (les stubs `sys_*` ne sont pas du C compilé) ; `Ploadsymbol_high` n’est pas simulée ; l’absence d’assembleur en ligne n’est pas rejouée par un théorème ; la fidélité du dumper (patch Aizelin de `ccomp -sdump`) n’est contrôlée que par le recoupement AST/`.s` et les 42 compilations.
- La vivacité (le programme avance) et le temps : T8 ne parle que de l’équivalence des pas.

## Lignes à reporter à la fusion

- `tcb.md`, ligne T8 : reprendre les deux tableaux ; ne pas écrire « fermé » tant que `Hq` et le chemin avec message ne sont pas levés.
- `README.md`, limites : « le sens du C des programmes utilisateur est relié à riscv-coq pour le producteur ; pour le consommateur, seuls le démarrage et les segments le sont ; ses rondes sont sous `Hq` ».

**Consommateur : `Hq` fausse dès la première reprise (2026-11-19).**`T8ConsQ.consumer_first_recv_not_nm` (avec `T8KernelQ.kernel_switch_first_user_q`, file 0 = `[msgw 0]` au premier état utilisateur du consommateur) : de l'état de départ de l'image (`hw_okM`, `DynBoot`, `UHi`, `StRet`), toute exécution atteint la première reprise du consommateur (`PRSC … 0x3068 0x3030`, `ECONC 0x3064 0x3030`) avec `~ NM` (le premier `sys_recv` rend `msgw 0`, différent de `0xFFFFFFFF`). **Conséquence : `Hq` est fausse dès la première reprise réelle, donc `consumer_end_to_end` est vide pour toute exécution réelle** (vrai ex falso : ses hypothèses se contredisent). Il n'établit rien au-delà du démarrage ; restreindre `Hq` aux reprises atteintes ne sauve pas l'énoncé, puisque la première est déjà atteinte avec `~ NM`. Le consommateur réel n'est donc relié à CompCert que jusqu'à son premier `sys_recv` (segments, `PRSC`, `ECONC`) ; le chemin avec message reste hors périmètre. Compilé (sous-session et en local ; six axiomes standard, sans les paramètres de CompCert), rejoué en entier (tête `3c4a99b`).

**Témoin de `StRet … s0`.** `forall s0, StRet …` n'a pas de témoin dans T8 : `producer_end_to_end_reset` ne montre pas qu'un `s0` existe. Le témoin est du côté noyau : `KFinalC.system_runs_hex_C` (appuyé sur `boot_RT`) obtient `StRet … s0` de l'exécution de `boot_head` depuis `mach_img2 regs` ; aucun énoncé de T8 ne le recompose, et nous ne l'avons pas relu pour l'affirmer tel quel applicable. L'énoncé est donc conditionnel à ce `s0`.

**Consommateur : chemin avec message, première réception (`n = 0`) (2026-11-20, branche `t8-cons-msg`).** `T8ConsMsgFinalL.consumer_msg_final_log` : sous `Hp`, `Hm0`, `hw_okM h`, `DynBoot`, `UHi`, journal de départ vide (`getLog mb = []`) et `StRet … s0` (sans témoin dans T8, voir plus haut), toute exécution depuis `s0` atteint la reprise `0x3068` qui suit le premier `sys_recv`, avec `a1 = msgw 0 = kb 0` (différent de `0xFFFFFFFF`) : `PRSC`, `SIMSCm` (l'état de CompCert, `T8ConsMsgSim`) et `PostCm` au `sw` (CompCert exécute le consommateur jusqu'à juste avant le `sw` vers `0x1001200c`, où il est bloqué : `sw_vint_stuck`), `x12 = kb 0 << 16` ; le journal de la machine à cette reprise est `outlog 0` (`T8ConsMsgLog`, `T8ConsMsgLogR` : le tour d'`ecall` et la phase utilisateur conservent le journal) ; l'exécution atteint ensuite le trap de l'`ecall` `yield` (`0x3074`) avec le journal `outlog 1` : le `sw` a écrit `msgw 0 << 16` sur le port (`T8ConsMsgOut`, PMP : `gate_mmio`), dans la forme du journal de `KHwOut.hw_output`. Non vide : la première réception est atteinte avec `a1 = msgw 0` (`T8KernelQ`, `T8ConsQ`). Briques : `T8ConsMsgSeg` (7 pas noyau, de la reprise au `sw` exclu), `T8ConsMsgSim`/`SimW` (côté CompCert), `T8ConsMsgFirst`, `T8ConsMsgFinal`. Axiomes (union des `Print Assumptions`) : les dix mêmes que le reste de T8 pour le théorème final, et aucun autre ; `T8ConsMsgSeg` et `T8ConsMsgOut` n’utilisent que `functional_extensionality_dep`. **Limites.** (1) `n = 0` seulement : CompCert est bloqué au `sw` (adresse `Vint`), aucune ronde au-delà de la première réception avec message ne peut lui être reliée sans changer l'image (option B de L5, non retenue) ; `consumer_end_to_end` reste vide ; le retrait des `n` premiers octets de la file côté noyau n'est pas modélisé pour `n ≥ 1`. (2) Le journal est relié à la forme `outlog 0` / `outlog 1`, pas à une exécution complète du système (`HInvO` de `KHwOut`) au-delà de cette première écriture. (3) Le départ suppose un journal vide et `StRet … s0` (témoin côté noyau, non recomposé). Statut : compilé en local (tête de `t8-cons-msg`), pas rejoué en entier.
