# Audit d'écarts (à remplir en J1)

Question : pour chaque fonctionnalité dont un micronoyau a besoin, que couvrent déjà la spec ISA (riscv-coq) et le processeur (Kami `p4mm`) ?

Rien n'est affirmé ici avant lecture du code ; toutes les cases sont `À AUDITER`.

| Fonctionnalité | riscv-coq | Kami `p4mm` | Requise par le noyau | Travail restant |
|---|---|---|---|---|
| RV32I de base | À AUDITER | À AUDITER | oui | |
| Extension M (mul/div) | À AUDITER | À AUDITER | oui (CompCert émet M) | |
| Extension A (atomiques) | À AUDITER | À AUDITER | non en monocœur | |
| Zicsr (CSR) | À AUDITER | À AUDITER | oui | |
| `ecall` / `ebreak` | À AUDITER | À AUDITER | oui (appels système) | |
| Traps : `mtvec`, `mepc`, `mcause`, `mstatus` | À AUDITER | À AUDITER | oui | |
| `mret` | À AUDITER | À AUDITER | oui | |
| Exception instruction illégale / accès mal aligné | À AUDITER | À AUDITER | oui | |
| Interruption timer (`mtime`/`mtimecmp`) | À AUDITER | À AUDITER | oui (préemption) | |
| Modes M/U | À AUDITER | À AUDITER | oui | |
| PMP | À AUDITER | À AUDITER | oui (isolation) | |
| `fence` / `fence.i` | À AUDITER | À AUDITER | selon le modèle mémoire | |
| Précision des exceptions dans le pipeline | – | À AUDITER | oui | |
| Port RVFI pour riscv-formal | – | À AUDITER | oui (T3) | |

## Décision go/no-go pour J3
À écrire une fois la matrice remplie : traps précis dans le pipeline Kami faisables, ou repli sur un cœur sans pipeline pour la partie privilégiée.
