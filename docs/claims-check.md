# Chiffres de bilan liés à des commandes (`claims-check`)

**Français** · [English](claims-check.en.md)

`docs/claims.toml` liste des chiffres de `docs/tcb.md` et `docs/tcb.en.md` (modules construits, exclus, fichiers `T8*`, règles de fidélité, cycles simulés, bornes) ; chaque entrée porte le fichier, la phrase citée, la valeur attendue, une commande et une tolérance. `scripts/claims-check.py` exécute les commandes, compare, affiche un tableau et sort avec le code 1 s'il y a un écart.

```
python3 scripts/claims-check.py
CLAIMS_KB=chemin/kernel-build.summary python3 scripts/claims-check.py
```

- Commandes autorisées : `grep`, `wc`, `git` (`ls-files`, `log`, `rev-list`, `grep`, `show`, `cat-file`), `python -c`, `tr`, `sort`, `uniq`, `head`, `tail`, `cut`. Redirections, `;`, `&&`, `$(…)` refusés. Aucune reconstruction Rocq.
- `{kb}` désigne le `kernel-build.summary` d'un clone neuf construit (`CLAIMS_KB`, défaut `~/irq-neuf-r-out/kb/kernel-build.summary`) ; absent, les entrées concernées sont `SKIP`.
- La première valeur numérique de la sortie est comparée à `expected` (écart absolu ≤ `tol`, 0 par défaut).

## État (branche `claims2`)

40 affirmations : 37 vérifiées sans clone neuf, 3 `SKIP` (`kb-*`, sans `kernel-build.summary`), 0 écart. Deux écarts corrigés : `T8*` 166 → 168 ; `boot.s` en 23 → 26 pas (`KResetN.reset_boot_steps`, tcb, t14-borne-cycles). Non branché sur la CI légère (pas d'accord) : à lancer à la main.

## Limites

Les chiffres de `tcb-journal*.md` et des autres documents ne sont pas encore couverts ; une phrase déplacée dans `tcb.md` n'est pas détectée (la citation n'est pas recherchée dans le fichier).
