
# Une seule partition : tous les points d'appariement internes sont fusionnés, donc aucun
# point de coupe interne n'est supposé (seuls restent les entrées, les sorties et les registres).
[collect mkTop]
join *

[partition mkTop]
merge *
