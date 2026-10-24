
# Partitions fines : une par vecteur (261). Sans « join * », eqy crée une partition par bit
# (4 254) et la mémoire de Yosys atteint 9,3 Go (tué par le noyau) pendant leur écriture.
[collect mkTop]
join *
