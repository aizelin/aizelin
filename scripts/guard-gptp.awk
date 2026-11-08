# Garde « gp et tp jamais utilisés » (T9) : affiche les lignes d'instruction d'un `objdump -d` dont un opérande est gp ou tp.
$1 ~ /^[0-9a-f]+:$/ && $4 ~ /(^|[,(])(gp|tp)([,)]|$)/ {print}
