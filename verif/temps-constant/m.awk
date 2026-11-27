/^MK 0 /{s=$3} /^MK 4 /{e=$3} END{printf "%-8s %-12s %-12s %d\n",k,a,b,e-s}
