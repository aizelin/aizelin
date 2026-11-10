#!/bin/bash
# T5 : le flux binaire chargé dans la puce encode exactement la configuration écrite par nextpnr.
#   1. ecpunpack relit le flux binaire en configuration texte ; ecppack la réencode : le flux obtenu doit être
#      identique, octet par octet, au flux d'origine ;
#   2. ecppack réencode la configuration de nextpnr (--textcfg) : même contrôle ;
#   3. contre-épreuve : la configuration de nextpnr privée de son premier arc de routage doit donner un autre flux.
# Les deux sens passent par la base de données de Project Trellis (signification des bits), qui reste supposée :
# ce contrôle ne dit rien de ce que la puce fait de ces bits.
# Usage : scripts/bit-roundtrip.sh <system.bit> <system.config> [dossier de travail]   (code 0 si tout concorde)
set -e
BIT=$1; CFG=$2; W=${3:-$(mktemp -d)}
mkdir -p "$W"
ecpunpack "$BIT" "$W/unpacked.config" > "$W/unpack.log" 2>&1
ecppack --compress "$W/unpacked.config" "$W/repacked.bit" > "$W/pack1.log" 2>&1
ecppack --compress "$CFG" "$W/npr.bit" > "$W/pack2.log" 2>&1
awk '!done && /^arc:/ { done = 1; next } { print }' "$CFG" > "$W/mutant.config"
ecppack --compress "$W/mutant.config" "$W/mutant.bit" > "$W/pack3.log" 2>&1
rc=0
if cmp -s "$W/repacked.bit" "$BIT"; then echo "flux relu puis réencodé : identique au flux d'origine"; else echo "ÉCART : flux relu puis réencodé"; rc=1; fi
if cmp -s "$W/npr.bit" "$BIT"; then echo "configuration de nextpnr réencodée : identique au flux d'origine"; else echo "ÉCART : configuration de nextpnr réencodée"; rc=1; fi
if cmp -s "$W/mutant.config" "$CFG"; then echo "ÉCART : contre-épreuve vide (aucun arc retiré)"; rc=1
elif cmp -s "$W/mutant.bit" "$BIT"; then echo "ÉCART : contre-épreuve acceptée (un arc retiré, même flux)"; rc=1
else echo "contre-épreuve : un arc retiré, flux différent"; fi
sha256sum "$BIT" "$CFG"
exit $rc
