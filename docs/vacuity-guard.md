# vacuity-guard (prototype)

**Français** · [English](vacuity-guard.en.md)

> **Portée.** État au 2026-12-07. Depuis le 2026-12-11, `H_prol_irqoff` n'est plus une hypothèse du théorème de sortie (`KOutQD12.hw_system_Q_out_D`, [tcb.md](tcb.md)).

Contrôle de non-vacuité : les hypothèses et invariants centraux de la famille Q (`HInvQO`, `SysInvQO`, `hw_system_Q_out`) sont-ils satisfaits par l'image réelle et l'état de reset réel ? Un invariant faux sur l'état initial rend un théorème vide (précédents : `static_ok`, `init_not_in_RL`).

## Contenu

- `proofs/kernel/Smoke.v` : fichier nouveau, aucune preuve existante modifiée. Se compile en quelques secondes contre les `.vo` déjà construits.
- `scripts/vacuity-mutants.py` : recompile `Smoke.v` seul avec une mutation par ligne marquée `(* MUT:nom *)` ; un mutant est rejeté si la compilation échoue. Sortie : tableau, code 1 si un mutant survit ou si la base ne compile pas.

Lancement (WSL, `.vo` d'un clone neuf, copie de lecture seule) :

```
python3 scripts/vacuity-mutants.py [--kb ~/kernel-build] [--b2 deps/bedrock2] [nom ...]
```

## Ce que `Smoke.v` établit

| Bloc | Énoncé | Moyen |
|---|---|---|
| A | mots de l'image attendus : adresse 0 (`addi sp`), 0x270 (tremplin), 0x2074 (`ecall` du premier envoi, site de `ProlIrqU`) ; 8 192 mots | `vm_compute` sur `img_words` (jamais la carte de 32 768 octets) |
| B | reset de Kami : `h_mie`, `h_mtie`, `pmpcfg0`, `pmpaddr0` nuls | `eq_refl` |
| C | prémisses de `sysinvQO_reset` hors `H_prol_irqoff`, sur le vrai reset : `hw_okM h_reset`, `MieR`, registres initialisés, `incl xs_img2 (kamiXAddrs 12)`, `riscvMemInit 15 img_vec = img_mem` | lemmes existants assemblés |
| D | `H_prol_irqoff -> HInvQO kreset` ; pc 0, mode M | `hinvQO_reset` |

`Print Assumptions` : `smoke_reset_premises` sans axiome ; `smoke_hinvQO_reset` : `propositional_extensionality`, `functional_extensionality_dep` (déjà listés dans `docs/tcb.md`).

## Mutants (départ)

`image-mot-boot`, `image-mot-tremplin`, `image-ecall-prologue` (mot ou adresse de l'image changés), `reset-mie` (MIE = 1 au reset), `xaddrs-taille` (mémoire exécutable 12 → 11). Résultat de la dernière exécution : section « Résultats » ci-dessous.

## Limites : ce qui n'est pas instancié

- **`H_prol_irqoff`** n'est pas démontrée et n'est pas instanciable à bas coût : sa non-vacuité demande de produire un état `s` avec `QInfoAX cs_img s`, un chemin de prologue `ProlIrqU s u` et une interruption prise `irq_taken b u`, c'est-à-dire exécuter le prologue 0x2000..0x2074 avec MTIE = 1. Tant que ce n'est pas fait, `hw_system_Q_out` n'est non vide qu'à cette condition près. À traiter dans une session de preuve (témoin explicite de l'antécédent, comme `T8StRetWitness.v`).
- `SysInvQO`, `GoodOQI` : pas instanciés directement. `SysInvQO` de l'état de reset dépend de `H_prol_irqoff` (`boot_sysinvQO`, `sysinvQO_reset`) ; `GoodOQI k s` s'obtient à partir de `QQIF cs_img s /\ QInfoI k s` pour un état de noyau, hors de portée sans exécuter un cycle noyau.
- Les mutants ne portent que sur `Smoke.v` : un mutant d'une définition centrale (`KImageWords`, `KReset`) imposerait de reconstruire une centaine de modules. Les contrôles comparent donc l'image réelle à des valeurs attendues, saisies une fois.
- Les `.vo` utilisés viennent d'un clone neuf d'un autre commit que `irq-phase2` (mêmes fichiers pour `KHwOutQ`, `KOutQI`, `KImageHex2`, `KHwMem`, `KStepIE`, `KReset`, vérifiés par `cmp`).

## Résultats (2026-12-07, `.vo` d'un build neuf du noyau)

Base : compile (34 s à froid). 5/5 mutants rejetés (1 s chacun : l'erreur tombe à la vérification de l'énoncé, `Unable to unify` pour les mots d'image, échec de typage pour `h_mie` et `kamiXAddrs`). Aucun défaut de non-vacuité trouvé sur l'image et le reset ; `H_prol_irqoff` reste le seul point non instancié.
