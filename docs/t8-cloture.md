# T8 L6 : clôture, hypothèses nommées à la fusion

**Français** · [English](t8-cloture.en.md)

Brouillon (branche `t8-compcert-riscv-coq`, rien dans `main`). Liste de ce qui reste hypothèse nommée quand T8 est fusionné ; à relire contre l'audit des axiomes de [t8-plan.md](t8-plan.md).

## Hypothèses nommées

| Nom | Contenu | Où |
|---|---|---|
| `Hq` | chaque `sys_recv` du consommateur rend `0xFFFFFFFF` : **fausse** dans l'exécution réelle dès qu'un message est en file ; le consommateur n'est couvert que sur le chemin sans message, qui n'écrit pas sur le port de sortie | `T8ConsSimEnd.consumer_end_to_end`, `T8ConsRound.consumer_rounds_nm` |
| Chemin avec message | après un envoi, le consommateur prend le chemin « message reçu » : `sw` d'une adresse entière vers `0x1001200c`, sans sémantique CompCert (`consumer_msg_prefix`, `T8Cons.sw_vint_stuck`) | `T8Cons`, `T8SemC` |
| Port de sortie | `0x1001200c` hors du périmètre de T8 (option A de L5, décision du propriétaire du projet, 2026-11-12) ; seul le contrôle d'octets (`T8Validate`) le couvre ; l'option B ne le fermerait pas non plus (bloc de permission `Nonempty`, `exec_store` bloqué ; l'événement volatile n'existe qu'avant `Asmexpand`) | [t8-l5-port-de-sortie.md](t8-l5-port-de-sortie.md) |
| Paramètres CompCert | `T8SemC` conditionnel à `external_functions_sem = sys_sem` et `Archi.ptr64 = false` ; `Asm.high_half`, `low_half`, `inline_assembly_sem` | `T8SemC`, `T8SemCW` |
| Composition noyau/simulation | faite pour le producteur et pour le consommateur sans message (recollement de `ecall_contract_conf` avec le confinement CompCert à chaque `ecall`, identification de `s_e` à l'état de simulation) ; reste le chemin avec message | `T8ProdSimEnd.producer_end_to_end`, `T8ConsSimEnd.consumer_end_to_end` |
| `RoundJoint`, `StartLog` | file du noyau ↔ messages du producteur : une ronde vue ensemble (`round_full_conA` + `round_sim`, `a1 = wk (nxt k)`, file non pleine) ; journal `[wk 0]` après le premier `ecall` (hypothèses de `producer_queue`, démontrées dans `T8ProdQueueS` et `T8ProdQueue2` ; il reste la clause « file non pleine » : `producer_queue2` n'est prouvé que pour `n <= 3`) | `T8ProdQueue`, `T8ProdQueue3` |

## Lignes à reporter à la fusion

- `tcb.md`, ligne T8 : reprendre le tableau ci-dessus ; ne pas écrire « fermé » tant que la composition noyau/simulation et `Hq` ne sont pas levés.
- `README.md`, section limites : « le sens du C des programmes utilisateur est relié à riscv-coq pour le producteur ; le consommateur ne l'est que sur le chemin sans message ».

- Perte de message : sur file pleine le noyau écarte l'envoi sans code de retour et le producteur ne teste pas le résultat ; la perte est possible pour `n > 3` (non exclue ni établie), `producer_queue_sub` prouve seulement que la file reste une sous-suite des envois.
