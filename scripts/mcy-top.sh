#!/bin/bash
# Mutation du Verilog engendré sur top_<étage>_prove (voir docs/mcy.md). Lancer sous WSL : bash scripts/mcy-top.sh [exec|dec|fetch ...]
# Variables : J (parallélisme), NMAX (borne de mutants, 0 = tous). Sortie : $W/<étage>/{result,summary}.txt
# N_MAX borne le nombre de mutants (tirage régulier). Sortie : $W/result.txt, $W/summary.txt
set -u
export PATH=$HOME/oss-cad-suite/bin:$PATH
R=$(cd "$(dirname "$0")/.." && pwd); W0=${W:-$HOME/mcy-work}; NMAX=${NMAX:-0}; J=${J:-3}
STAGES=${*:-exec dec fetch}
rm -rf "$W0"
for STAGE in $STAGES; do
W=$W0/$STAGE
G=$R/verif/formal/gen
rm -rf "$W"; mkdir -p "$W/mut"; cd "$W"
cp $G/FIFO2.v $G/RegFile.v $G/mkBramInst.v .
python3 $R/scripts/formal-system.py --mktop --$STAGE-inline $G/mkTop.v mkTop_$STAGE.v >/dev/null
python3 $R/scripts/mcy-top.py gen mkTop_$STAGE.v mut $STAGE
cat > one.sh <<'EOS'
#!/bin/bash
# $1 = fichier mutant ; écrit "id verdict"
export PATH=$HOME/oss-cad-suite/bin:$PATH
id=$(basename $1 .v); d=run/$id; mkdir -p $d; cp FIFO2.v RegFile.v mkBramInst.v $d/; cp $1 $d/mkTop_$STAGE.v
sed -e 's/^\(top_exec_prove: \)/\1/' $R/verif/formal/top.sby >/dev/null 2>&1
cat > $d/e.sby <<EOT
[options]
mode bmc
depth 1
[engines]
smtbmc yices
[script]
read_verilog -formal -sv -DBSV_NO_INITIAL_BLOCKS FIFO2.v RegFile.v mkBramInst.v mkTop_$STAGE.v
prep -top mkTop
[files]
FIFO2.v
RegFile.v
mkBramInst.v
mkTop_$STAGE.v
EOT
( cd $d && timeout 600 sby -f e.sby >log 2>&1 )
if grep -q "DONE (FAIL" $d/log; then v=REJETE; elif grep -q "DONE (PASS" $d/log; then v=SURVIVANT; else v=ERREUR; fi
echo "$id $v" ; rm -rf $d/e
EOS
chmod +x one.sh
export R STAGE
ls mut/m*.v | awk -v n=$NMAX 'BEGIN{} {a[NR]=$0} END{ if(n==0||n>=NR){for(i=1;i<=NR;i++)print a[i]} else {for(i=0;i<n;i++)print a[int(i*NR/n)+1]} }' > sel.txt
wc -l < sel.txt
# témoin : l'original doit passer
cp mkTop_$STAGE.v mut/m0000.v; ./one.sh mut/m0000.v | tee witness.txt
cat sel.txt | xargs -P $J -I{} ./one.sh {} > result.txt
{ echo "mutants: $(wc -l <result.txt)"; for v in REJETE SURVIVANT ERREUR; do echo "$v: $(grep -c " $v" result.txt)"; done; } | tee summary.txt
done
