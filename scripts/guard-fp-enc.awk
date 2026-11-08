# Garde « aucune instruction flottante » par ENCODAGE, indépendante de l'architecture déclarée de l'objet.
# Usage : awk -f scripts/guard-fp-enc.awk programme.dis     (affiche les lignes fautives ; rien si le code est propre)
#
# Pourquoi : objdump décode selon l'attribut d'architecture de l'ELF (ici rv32im). Un mot flottant brut (`.word`, `.insn`)
# s'y imprime sans mnémonique flottant (`.word 0x00053507`), donc une garde par mnémonique ne le voit pas. On lit donc le mot
# de 32 bits lui-même : opcode majeur LOAD-FP (0x07), STORE-FP (0x27), MADD (0x43), MSUB (0x47), NMSUB (0x4b), NMADD (0x4f),
# OP-FP (0x53) ; le bit 7 appartient à rd, d'où les paires (07|87, 27|a7, …). Et tout accès CSR (SYSTEM 0x73, funct3 ≠ 0)
# à fflags / frm / fcsr (CSR 0x001, 0x002, 0x003), que objdump imprime parfois sous un mnémonique csr*.
# Les lignes d'instruction sont celles dont le premier champ est une adresse hexadécimale suivie de « : ».
$1 ~ /^[0-9a-f]+:$/ && length($2) == 8 && (substr($2,7,2) ~ /^(07|87|27|a7|43|c3|47|c7|4b|cb|4f|cf|53|d3)$/ || (substr($2,7,2) ~ /^(73|f3)$/ && substr($2,5,1) !~ /^[08]$/ && substr($2,1,3) ~ /^00[123]$/)) {print}
