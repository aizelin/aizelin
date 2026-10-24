
# Sonde du multiplieur : partitions fines, mais les opérandes des produits sont ramenés à leur
# définition du RTL (extensions de signe et de zéro), que la preuve par partition ignorait.
[collect mkTop]
join *

[partition mkTop]
amend a__h*
amend b__h*
amend _0_CONCAT_*__q*
amend proc_m6_pff_rv_BITS_*__q*
