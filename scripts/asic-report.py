#!/usr/bin/env python3
"""J9 : résumé d'une exécution LibreLane (final/metrics.json) en lignes « clé = valeur » stables.

Usage : asic-report.py <dossier de l'exécution>
Les lignes sont triées et ne contiennent ni date ni chemin : deux exécutions identiques du flux donnent
le même texte (comparaison d'un clone neuf par diff). Les clés absentes de metrics.json sont omises.
"""
import json
import sys
from pathlib import Path

# (clé de metrics.json, libellé, format)
CLES = [
    ("design__instance__count", "cellules (toutes, remplissage et puits compris)", "{:.0f}"),
    ("design__instance__count__stdcell", "cellules standard", "{:.0f}"),
    ("design__instance__count__macros", "macros", "{:.0f}"),
    ("design__instance__area", "surface des instances (um2)", "{:.0f}"),
    ("design__instance__area__stdcell", "surface des cellules standard (um2)", "{:.0f}"),
    ("design__instance__area__macros", "surface des macros (um2)", "{:.0f}"),
    ("design__instance__utilization", "taux d'occupation du cœur", "{:.4f}"),
    ("design__die__area", "surface de la puce (um2)", "{:.0f}"),
    ("design__core__area", "surface du cœur (um2)", "{:.0f}"),
    ("timing__setup__ws", "marge de setup, pire coin (ns)", "{:.3f}"),
    ("timing__hold__ws", "marge de hold, pire coin (ns)", "{:.3f}"),
    ("timing__setup__tns", "somme des marges négatives de setup (ns)", "{:.3f}"),
    ("timing__setup_vio__count", "chemins en violation de setup", "{:.0f}"),
    ("timing__hold_vio__count", "chemins en violation de hold", "{:.0f}"),
    ("power__internal__total", "puissance interne (W)", "{:.6g}"),
    ("power__switching__total", "puissance de commutation (W)", "{:.6g}"),
    ("power__leakage__total", "puissance de fuite (W)", "{:.6g}"),
    ("power__total", "puissance totale (W)", "{:.6g}"),
    ("route__wirelength", "longueur de fils routés (um)", "{:.0f}"),
    ("route__drc_errors", "erreurs DRC du routeur", "{:.0f}"),
    ("magic__drc_error__count", "erreurs DRC Magic", "{:.0f}"),
    ("klayout__drc_error__count", "erreurs DRC KLayout", "{:.0f}"),
    ("magic__illegal_overlap__count", "chevauchements illégaux (Magic)", "{:.0f}"),
    ("design__lvs_error__count", "erreurs LVS (Netgen)", "{:.0f}"),
    ("design__lvs_device_difference__count", "écarts de composants LVS", "{:.0f}"),
    ("design__lvs_net_difference__count", "écarts de réseaux LVS", "{:.0f}"),
    ("design__xor_difference__count", "différences XOR Magic/KLayout", "{:.0f}"),
    ("antenna__violating__nets", "réseaux en violation d'antenne", "{:.0f}"),
    ("design__max_slew_violation__count", "violations de pente maximale", "{:.0f}"),
    ("design__max_cap_violation__count", "violations de capacité maximale", "{:.0f}"),
    ("design__max_fanout_violation__count", "violations de sortance maximale", "{:.0f}"),
]


def main() -> int:
    run = Path(sys.argv[1])
    final = run / "final" / "metrics.json"
    if final.exists():
        m = json.loads(final.read_text())
    else:
        # exécution arrêtée avant la fin (ou reprise) : métriques du dernier état écrit, qui les cumule
        states = sorted(run.glob("[0-9]*-*/state_out.json"), key=lambda p: int(p.parent.name.split("-")[0]))
        m = json.loads(states[-1].read_text())["metrics"]
    out = []
    for k, label, fmt in CLES:
        if k in m and m[k] is not None:
            try:
                out.append(f"{label} = {fmt.format(float(m[k]))}")
            except (TypeError, ValueError):
                out.append(f"{label} = {m[k]}")
    # marges de setup et de hold par coin de STA
    for k in sorted(m):
        for base, label in (("timing__setup__ws__corner:", "marge de setup"),
                            ("timing__hold__ws__corner:", "marge de hold")):
            if k.startswith(base):
                out.append(f"{label}, coin {k[len(base):]} (ns) = {float(m[k]):.3f}")
    print("\n".join(out))
    return 0


if __name__ == "__main__":
    sys.exit(main())
