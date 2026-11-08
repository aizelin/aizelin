# Garde « aucune instruction flottante » par MNÉMONIQUE (T9) : affiche les lignes d'instruction d'un `objdump -d` dont le
# mnémonique commence par « f » hors fence, fence.i et fence.tso.  Lignes d'instruction = premier champ « adresse: » (l'en-tête
# « file format » n'en est pas une).  Complétée par guard-fp-enc.awk, qui lit le mot de 32 bits.
$1 ~ /^[0-9a-f]+:$/ && $3 ~ /^f/ && $3 !~ /^fence(\.i|\.tso)?$/ {print}
