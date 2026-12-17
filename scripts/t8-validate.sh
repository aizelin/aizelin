#!/bin/bash
ulimit -c 0
# T8 : validation de traduction « assembleur de CompCert -> binaire lu par riscv-coq » pour les deux programmes utilisateur
# (docs/t8-compcert-riscv-coq-cadrage.md).  Étapes :
#  1. construit producer/consumer avec scripts/build-user.sh (CompCert -fno-fpu, as, ld) dans $OUT/user ;
#  2. lit l'AST de l'Asm dumpé par `ccomp -sdump` (patch patches/compcert/0001-riscv-asmtojson.patch ; scripts/t8-asm-to-coq.py,
#     lecture stricte, aucun texte) et le binaire, engendre T8Producer.v / T8Consumer.v ; recoupe cet AST avec le texte .s de
#     l'imprimeur (TargetPrinter.ml) : toute différence fait échouer (contrôle de l'imprimeur, lot L4) ;
#  3. compile proofs/compcert-bridge/T8Validate.v puis ces fichiers : pour chaque fonction, les mots du binaire décodés par
#     `decode RV32IM` sont l'expansion de l'Asm de CompCert ; chaque altération d'un bit du code, des octets de données
#     est refusée ; les axiomes sont relevés ;
#  4. contre-épreuves au niveau du script : un bit du binaire modifié, une constante du .s modifiée -> la compilation DOIT échouer.
# Prérequis : CompCert construit par scripts/setup-compcert.sh (CCDIR, défaut ~/compcert, même switch opam), riscv-coq et coqutil compilés
# (bedrock2 construit par scripts/j0-build.sh ; B = racine de bedrock2, défaut ~/risc-v/deps/bedrock2), binutils riscv64-unknown-elf.
# Usage : scripts/t8-validate.sh [racine-bedrock2]      Variables : CCDIR, OUT (défaut ~/t8-validate).
set -e
set -o pipefail
ulimit -c 0
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
source "$root/env/versions.env"; eval "$(opam env --switch="${OPAM_SWITCH}")"
CONS=${CONS:-consumer-relais}   # consommateur de l'image : consumer-relais (reçoit sur l'endpoint 1, variante relais) ou consumer (endpoint 0)
B=${1:-$HOME/risc-v/deps/bedrock2}; CC=${CCDIR:-$HOME/compcert}; OUT=${OUT:-$HOME/t8-validate}
rm -rf "$OUT"; mkdir -p "$OUT/user" "$OUT/rocq"
OUT="$OUT/user" PROGS="producer $CONS" bash "$root/scripts/build-user.sh" > "$OUT/build-user.log"
U="$OUT/user"; R="$OUT/rocq"
flags=(-Q "$B/deps/coqutil/src/coqutil" coqutil -Q "$B/deps/riscv-coq/src/riscv" riscv
       -Q "$CC/lib" compcert.lib -Q "$CC/common" compcert.common -Q "$CC/riscV" compcert.riscV
       -Q "$CC/backend" compcert.backend -Q "$CC/flocq" Flocq -Q "$R" t8)
gen() { # gen NOM JSON ELF BIN OUT.v [--s PROG.s]   (JSON = ccomp -sdump ; --s = recoupement avec le texte de l'imprimeur)
  python3 -I "$root/scripts/t8-asm-to-coq.py" "$@"
}
cp "$root/proofs/compcert-bridge/T8Validate.v" "$R"/
(cd "$R" && rocq c "${flags[@]}" T8Validate.v > T8Validate.log 2>&1) || { grep -v "^Warning" "$R/T8Validate.log" | head -30; exit 1; }
cp "$root/proofs/compcert-bridge/T8Sim.v" "$R"/
for f in T8Sim T8Link T8Mem T8Step T8Run T8Ext T8Run2 T8ExtConf; do
  [ $f != T8Sim ] && cp "$root/proofs/compcert-bridge/$f.v" "$R"/
  (cd "$R" && rocq c "${flags[@]}" $f.v > $f.log 2>&1) || { grep -v "^Warning" "$R/$f.log" | head -30; echo "ÉCHEC : $f" >&2; exit 1; }
done
gen Producer "$U/producer.json" "$U/producer.elf" "$U/producer.bin" "$R/T8Producer.v"
gen Consumer "$U/$CONS.json" "$U/$CONS.elf" "$U/$CONS.bin" "$R/T8Consumer.v"
# Recoupement de l'imprimeur (TargetPrinter.ml) : le texte .s doit dire la même chose que l'AST ; sortie identique.
gen Producer "$U/producer.json" "$U/producer.elf" "$U/producer.bin" "$R/T8Cross.v" --s "$U/producer.s"
cmp "$R/T8Producer.v" "$R/T8Cross.v"
gen Consumer "$U/$CONS.json" "$U/$CONS.elf" "$U/$CONS.bin" "$R/T8Cross.v" --s "$U/$CONS.s"
cmp "$R/T8Consumer.v" "$R/T8Cross.v"
# L3 (T8Real : ia contre MinimalMMIO / PrivPlatform) et L2 (T8Kernel : aller-retour du noyau -> ecall_contract).
# Demandent le dossier processor de bedrock2 construit (PrivPlatform) ; T8Kernel demande en plus les .vo du noyau (KB, produits
# par scripts/kernel-build.sh, dans le MÊME univers de .vo que $B : même riscv-coq, même processor).
KB=${KB:-$HOME/kernel-build}
pflags=("${flags[@]}" -Q "$B/processor/src/processor" processor -Q "$B/deps/kami/Kami" Kami -Q "$B/bedrock2/src/bedrock2" bedrock2
        -Q "$B/compiler/src/compiler" compiler -Q "$B/LiveVerif/src/LiveVerif" LiveVerif)
cp "$root/proofs/compcert-bridge/T8Real.v" "$R"/
(cd "$R" && rocq c "${pflags[@]}" T8Real.v > T8Real.log 2>&1) || { grep -v "^Warning" "$R/T8Real.log" | head -30; echo "ÉCHEC : T8Real" >&2; exit 1; }
KERNEL=0
if [ -f "$KB/KChain9.vo" ] && [ -f "$B/processor/src/processor/PrivPlatform.vo" ]; then
  cp "$root/proofs/compcert-bridge/T8Kernel.v" "$R"/
  (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' T8Kernel.v > T8Kernel.log 2>&1) || { grep -v "^Warning" "$R/T8Kernel.log" | head -30; echo "ÉCHEC : T8Kernel" >&2; exit 1; }
  cp "$root/proofs/compcert-bridge/T8KernelSp.v" "$R"/
  (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' T8KernelSp.v > T8KernelSp.log 2>&1) || { grep -v "^Warning" "$R/T8KernelSp.log" | head -30; echo "ÉCHEC : T8KernelSp" >&2; exit 1; }
  cp "$root/proofs/compcert-bridge/T8End.v" "$R"/
  (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' T8End.v > T8End.log 2>&1) || { grep -v "^Warning" "$R/T8End.log" | head -30; echo "ÉCHEC : T8End" >&2; exit 1; }
  KERNEL=1
else
  echo "T8Kernel NON compilé : pas de .vo du noyau dans KB=$KB (KChain9.vo)" >&2
  [ "${ALLOW_NO_KERNEL:-0}" = 1 ] || { echo "ÉCHEC : rejeu amputé (définir KB, ou ALLOW_NO_KERNEL=1 pour l'accepter)" >&2; exit 1; }
fi
for f in T8Producer T8Consumer; do
  (cd "$R" && rocq c "${flags[@]}" $f.v > $f.log 2>&1) || { grep -v "^Warning" "$R/$f.log" | head -30; echo "ÉCHEC : $f" >&2; exit 1; }
done
# L1 seconde moitié : exécution concrète du producteur (Genv.init_mem, mémoire plate = image du binaire, 12 pas dont l'appel externe).
cp "$root/proofs/compcert-bridge/T8Prod.v" "$R"/
(cd "$R" && rocq c "${flags[@]}" T8Prod.v > T8Prod.log 2>&1) || { grep -v "^Warning" "$R/T8Prod.log" | head -30; echo "ÉCHEC : T8Prod" >&2; exit 1; }
cp "$root/proofs/compcert-bridge/T8Cons.v" "$R"/
(cd "$R" && rocq c "${flags[@]}" T8Cons.v > T8Cons.log 2>&1) || { grep -v "^Warning" "$R/T8Cons.log" | head -30; echo "ÉCHEC : T8Cons" >&2; exit 1; }
# Formes entières hors des deux programmes : sauts jr/jalr/tail (T8Forms) ; les calculs et branchements sont dans T8Link.
cp "$root/proofs/compcert-bridge/T8Forms.v" "$R"/
(cd "$R" && rocq c "${flags[@]}" T8Forms.v > T8Forms.log 2>&1) || { grep -v "^Warning" "$R/T8Forms.log" | head -30; echo "ÉCHEC : T8Forms" >&2; exit 1; }
if [ $KERNEL = 1 ]; then
  cp "$root/proofs/compcert-bridge/T8Rz.v" "$R"/
  (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' T8Rz.v > T8Rz.log 2>&1) || { grep -v "^Warning" "$R/T8Rz.log" | head -30; echo "ÉCHEC : T8Rz" >&2; exit 1; }
  cp "$root/proofs/compcert-bridge/T8RzStep.v" "$R"/
  (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' T8RzStep.v > T8RzStep.log 2>&1) || { grep -v "^Warning" "$R/T8RzStep.log" | head -30; echo "ÉCHEC : T8RzStep" >&2; exit 1; }
  cp "$root/proofs/compcert-bridge/T8RzRun.v" "$R"/
  (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' T8RzRun.v > T8RzRun.log 2>&1) || { grep -v "^Warning" "$R/T8RzRun.log" | head -30; echo "ÉCHEC : T8RzRun" >&2; exit 1; }
  cp "$root/proofs/compcert-bridge/T8RzSeg.v" "$R"/
  (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' T8RzSeg.v > T8RzSeg.log 2>&1) || { grep -v "^Warning" "$R/T8RzSeg.log" | head -30; echo "ÉCHEC : T8RzSeg" >&2; exit 1; }
  cp "$root/proofs/compcert-bridge/T8RzRun2.v" "$R"/
  (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' T8RzRun2.v > T8RzRun2.log 2>&1) || { grep -v "^Warning" "$R/T8RzRun2.log" | head -30; echo "ÉCHEC : T8RzRun2" >&2; exit 1; }
  cp "$root/proofs/compcert-bridge/T8Conf.v" "$R"/
  (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' T8Conf.v > T8Conf.log 2>&1) || { grep -v "^Warning" "$R/T8Conf.log" | head -30; echo "ÉCHEC : T8Conf" >&2; exit 1; }
  cp "$root/proofs/compcert-bridge/T8ConfRun.v" "$R"/
  (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' T8ConfRun.v > T8ConfRun.log 2>&1) || { grep -v "^Warning" "$R/T8ConfRun.log" | head -30; echo "ÉCHEC : T8ConfRun" >&2; exit 1; }
  cp "$root/proofs/compcert-bridge/T8LinkStart.v" "$R"/
  (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' T8LinkStart.v > T8LinkStart.log 2>&1) || { grep -v "^Warning" "$R/T8LinkStart.log" | head -30; echo "ÉCHEC : T8LinkStart" >&2; exit 1; }
  cp "$root/proofs/compcert-bridge/T8LinkCrt0.v" "$R"/
  (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' T8LinkCrt0.v > T8LinkCrt0.log 2>&1) || { grep -v "^Warning" "$R/T8LinkCrt0.log" | head -30; echo "ÉCHEC : T8LinkCrt0" >&2; exit 1; }
  cp "$root/proofs/compcert-bridge/T8LinkStart2.v" "$R"/
  (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' T8LinkStart2.v > T8LinkStart2.log 2>&1) || { grep -v "^Warning" "$R/T8LinkStart2.log" | head -30; echo "ÉCHEC : T8LinkStart2" >&2; exit 1; }
  cp "$root/proofs/compcert-bridge/T8LinkStart3.v" "$R"/
  (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' T8LinkStart3.v > T8LinkStart3.log 2>&1) || { grep -v "^Warning" "$R/T8LinkStart3.log" | head -30; echo "ÉCHEC : T8LinkStart3" >&2; exit 1; }
  cp "$root/proofs/compcert-bridge/T8LinkStart4.v" "$R"/
  (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' T8LinkStart4.v > T8LinkStart4.log 2>&1) || { grep -v "^Warning" "$R/T8LinkStart4.log" | head -30; echo "ÉCHEC : T8LinkStart4" >&2; exit 1; }
  cp "$root/proofs/compcert-bridge/T8LinkStart5.v" "$R"/
  (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' T8LinkStart5.v > T8LinkStart5.log 2>&1) || { grep -v "^Warning" "$R/T8LinkStart5.log" | head -30; echo "ÉCHEC : T8LinkStart5" >&2; exit 1; }
  cp "$root/proofs/compcert-bridge/T8RunsToDet.v" "$R"/
  (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' T8RunsToDet.v > T8RunsToDet.log 2>&1) || { grep -v "^Warning" "$R/T8RunsToDet.log" | head -30; echo "ÉCHEC : T8RunsToDet" >&2; exit 1; }
  cp "$root/proofs/compcert-bridge/T8TrapEntry.v" "$R"/
  (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' T8TrapEntry.v > T8TrapEntry.log 2>&1) || { grep -v "^Warning" "$R/T8TrapEntry.log" | head -30; echo "ÉCHEC : T8TrapEntry" >&2; exit 1; }
  cp "$root/proofs/compcert-bridge/T8EcallStep.v" "$R"/
  (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' T8EcallStep.v > T8EcallStep.log 2>&1) || { grep -v "^Warning" "$R/T8EcallStep.log" | head -30; echo "ÉCHEC : T8EcallStep" >&2; exit 1; }
  cp "$root/proofs/compcert-bridge/T8StepUniq.v" "$R"/
  (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' T8StepUniq.v > T8StepUniq.log 2>&1) || { grep -v "^Warning" "$R/T8StepUniq.log" | head -30; echo "ÉCHEC : T8StepUniq" >&2; exit 1; }
  cp "$root/proofs/compcert-bridge/T8TrapUniq.v" "$R"/
  (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' T8TrapUniq.v > T8TrapUniq.log 2>&1) || { grep -v "^Warning" "$R/T8TrapUniq.log" | head -30; echo "ÉCHEC : T8TrapUniq" >&2; exit 1; }
  cp "$root/proofs/compcert-bridge/T8EcallLinkAsm.v" "$R"/
  (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' T8EcallLinkAsm.v > T8EcallLinkAsm.log 2>&1) || { grep -v "^Warning" "$R/T8EcallLinkAsm.log" | head -30; echo "ÉCHEC : T8EcallLinkAsm" >&2; exit 1; }
  cp "$root/proofs/compcert-bridge/T8StoreOther.v" "$R"/
  (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' T8StoreOther.v > T8StoreOther.log 2>&1) || { grep -v "^Warning" "$R/T8StoreOther.log" | head -30; echo "ÉCHEC : T8StoreOther" >&2; exit 1; }
  cp "$root/proofs/compcert-bridge/T8LinkSeg.v" "$R"/
  (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' T8LinkSeg.v > T8LinkSeg.log 2>&1) || { grep -v "^Warning" "$R/T8LinkSeg.log" | head -30; echo "ÉCHEC : T8LinkSeg" >&2; exit 1; }
  cp "$root/proofs/compcert-bridge/T8LinkSegG.v" "$R"/
  (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' T8LinkSegG.v > T8LinkSegG.log 2>&1) || { grep -v "^Warning" "$R/T8LinkSegG.log" | head -30; echo "ÉCHEC : T8LinkSegG" >&2; exit 1; }
fi
cp "$root/proofs/compcert-bridge/T8Sem.v" "$R"/
(cd "$R" && rocq c "${flags[@]}" T8Sem.v > T8Sem.log 2>&1) || { grep -v "^Warning" "$R/T8Sem.log" | head -30; echo "ÉCHEC : T8Sem" >&2; exit 1; }
# Boucles sur le contrat confiné : invariants InvP/InvC, puis producer/consumer_run_loop_sys_c (sim_runx_c).
if [ $KERNEL = 1 ]; then
  for f in T8StRetWitness T8ProdInv T8ConsInv T8SemC T8ConfW T8ProdInvW T8ConsInvW T8SemCW T8LinkDet T8LinkDetM T8LinkDetR T8LinkDetS T8LinkW T8LinkPriv T8LinkPriv2 T8LinkPriv3 T8LinkPriv4 T8LinkPriv5 T8LinkPrivG T8LinkPrivG2 T8LinkPriv6 T8PmpStack T8LinkSegProd T8LinkPriv7 T8LinkPriv8 T8LinkSegProd2 T8LinkSegProd3 T8LinkSegProd4 T8LinkSegCons T8LinkSegMain T8LinkSegMain2 T8LinkSegMain3 T8LinkPriv9 T8LinkSegMain4 T8LinkPriv10 T8LinkPriv11 T8LinkSegModes T8LinkSegModesC T8LinkSegMain5 T8LinkSegMain6 T8LinkSegMain7 T8LinkSegMain8 T8LinkSegRz T8LinkSegMain9 T8StepsRed T8LinkSegMain10 T8LinkSegMain11 T8LinkSegMain12 T8RoundSim T8RoundSimC T8LinkLoop1 T8LinkLoop2 T8LinkLoop3 T8EcallFirstProd T8EcallFirstProdBoot T8EcallFirstProdBootEnv T8LinkConsB T8LinkConsC1 T8LinkConsC2 T8LinkConsC3 T8LinkConsLoop T8ConsMsgSeg T8EcallLinkFinal T8KernelSpU T8ExecOutCongr T8EndT T8EcallProd T8KernelSpT T8EcallFirstProdFinal T8ResumeFacts T8EcallFirstContract T8EcallFirstRegs T8RoundGen T8RoundOk T8SegI T8RzRun3 T8FirstSeg T8RoundSegB T8LoopRound T8RoundSeg T8RoundSegC T8LinkLoopEq T8RoundCon T8ProdSimRounds T8EcallFirstSim T8ProdSimEnd T8KernelAct T8KernelSpV T8AutoNextW T8KernelActV T8KernelQK T8MsgQueue T8RoundConA T8RoundConB T8ProdQueue T8ConsMsgOut T8KernelQ T8ConsMsgLog T8ConsRound T8ConsQ T8ConsMsgLogR T8ConsMsgSimW T8FirstSegC T8RoundSegCons T8LinkLoopEqC T8ConsSimRounds T8ConsMsgSim T8EcallFirstSimC T8EcallFirstCons T8ConsSimEnd T8ConsMsgSim2 T8ConsRoundK T8ConsMsgFirst T8ConsMsgFinal T8ConsMsgFinalL T8ConsMsgFinalReset T8ConsMsgAll T8StepsFun T8EcallResume T8EcallFirstProdFull T8EcallFirstResume T8EcallSecond T8EcallLinkPRS T8RoundIface T8ProdSimBoot T8ProdQueueS T8ProdQueue2 T8ProdQueue3 T8ProdReset T8ConsStart T8EcallFirstConsFull; do
    cp "$root/proofs/compcert-bridge/$f.v" "$R"/
    (cd "$R" && rocq c "${pflags[@]}" -Q "$KB" '' $f.v > $f.log 2>&1) || { grep -v "^Warning" "$R/$f.log" | head -30; echo "ÉCHEC : $f" >&2; exit 1; }
  done
fi
# Axiomes de chaque théorème (attendu : aucun).
{ echo "From t8 Require Import T8Producer T8Consumer T8Sim T8Link T8Mem T8Step T8Run T8Ext T8Run2 T8ExtConf T8Prod T8Cons T8Sem T8Forms."
  for f in Producer Consumer; do
    grep -E "^Theorem " "$R/T8$f.v" | sed -E 's/^Theorem ([A-Za-z0-9_]+) .*/\1/' | while read -r t; do echo "Print Assumptions $t."; done
  done; } > "$R/T8Assump.v"
for t in sim_addi sim_mv sim_add sim_lui sim_slli expand_lui sim_j sim_beq sim_call sim_lla expand_beq expand_j expand_call expand_lla; do echo "Print Assumptions T8Sim.$t." >> "$R/T8Assump.v"; done
for t in layout_label expand_code_at sim_instr; do echo "Print Assumptions T8Link.$t." >> "$R/T8Assump.v"; done
for t in sim_runx; do echo "Print Assumptions T8Run2.$t." >> "$R/T8Assump.v"; done; for t in stepsEc_steps ecall_contract_at_of_ctr sim_ext_void_c sim_ext_recv_c sim_runx_c; do echo "Print Assumptions T8ExtConf.$t." >> "$R/T8Assump.v"; done
for t in sim_ext_void sim_ext_recv step_jalr0 and_lnot1; do echo "Print Assumptions T8Ext.$t." >> "$R/T8Assump.v"; done
for t in sim_run steps_app; do echo "Print Assumptions T8Run.$t." >> "$R/T8Assump.v"; done
for t in sim_instr_all; do echo "Print Assumptions T8Step.$t." >> "$R/T8Assump.v"; done
for t in sim_instr_forms sim_jr sim_jalr sim_tail exec_fence_stuck; do echo "Print Assumptions T8Forms.$t." >> "$R/T8Assump.v"; done
for t in psw_a_of_psw exec_psw_a mrel_many32 many32_to_int32 load_store_many32_in sim_lbu sim_sw sim_sw_ptr sim_sw_undef sim_add_ptr sim_allocframe rdb_storew_in rdb_storew_out load_store_in; do echo "Print Assumptions T8Mem.$t." >> "$R/T8Assump.v"; done
# Relevé généré depuis les Theorem/Lemma/Corollary des fichiers (rien à tenir à la main) : T8Prod, T8Cons, T8Sem.
for f in Prod Cons Sem; do grep -E "^(Theorem|Lemma|Corollary) " "$root/proofs/compcert-bridge/T8$f.v" | sed -E "s/^[A-Za-z]+ ([^ :(]+).*/\1/" | while read -r t; do echo "Print Assumptions T8$f.$t." >> "$R/T8Assump.v"; done; done
(cd "$R" && rocq c "${flags[@]}" T8Assump.v > T8Assump.log 2>&1) || { grep -B2 -A12 -E "^(Error|File)" "$R/T8Assump.log" | head -40; echo "ÉCHEC : T8Assump (voir $R/T8Assump.log)" >&2; exit 1; }
OKAX="^(Archi\.ptr64 : bool|Asm\.(high|low)_half|Events\.(external_functions_sem|inline_assembly_sem)|FunctionalExtensionality\.functional_extensionality_dep|Classical_Prop\.classic|ClassicalDedekindReals\.(sig_not_dec|sig_forall_dec)|PropExtensionality\.propositional_extensionality|Eqdep\.Eq_rect_eq\.eq_rect_eq)"
# Axiomes admis : Parameters de CompCert (Archi.ptr64, cité dans l'hypothèse Archi.ptr64 = false des énoncés ; Asm.high_half/low_half
# via exec_instr ; Events.external_functions_sem et inline_assembly_sem via external_call dans sim_runx : l'énoncé est relatif à leur instance) et axiomes classiques de la bibliothèque (riscv-coq, Zmod). Les théorèmes de validation n'ont que Archi.ptr64.
t=$(grep -c "^Print Assumptions" "$R/T8Assump.v" || true)
n=$(grep -c "^Closed under the global context\|^Axioms:" "$R/T8Assump.log" || true)
if [ "$n" != "$t" ]; then echo "relevé des axiomes incomplet ($n sur $t)" >&2; exit 1; fi
if [ -n "$(grep -E "^[A-Za-z_.0-9']+ :" "$R/T8Assump.log" | grep -Ev "$OKAX" || true)" ]; then
  echo "axiome inattendu :" >&2; grep -E "^[A-Za-z_.0-9']+ :" "$R/T8Assump.log" | grep -Ev "$OKAX" >&2; exit 1
fi
# Axiomes des théorèmes de T8Real (L3) et T8Kernel (L2) : les mêmes classiques/Parameters que ci-dessus, rien d'autre.
{ echo "From t8 Require Import T8Real."; [ $KERNEL = 1 ] && echo "From t8 Require Import T8StRetWitness T8Kernel T8KernelSp T8End T8Rz T8RzStep T8RzRun T8RzSeg T8RzRun2 T8Conf T8ConfRun T8LinkStart T8LinkCrt0 T8LinkStart2 T8LinkStart3 T8LinkStart4 T8LinkStart5 T8TrapUniq T8EcallLinkAsm T8RunsToDet T8TrapEntry T8EcallStep T8StepUniq T8StoreOther T8LinkSeg T8LinkSegG T8ProdInv T8ConsInv T8SemC T8ConfW T8ProdInvW T8ConsInvW T8SemCW T8LinkDet T8LinkDetM T8LinkDetR T8LinkDetS T8LinkW T8LinkPriv T8LinkPriv2 T8LinkPriv3 T8LinkPriv4 T8LinkPriv5 T8LinkPrivG T8LinkPrivG2 T8LinkPriv6 T8PmpStack T8LinkSegProd T8LinkPriv7 T8LinkPriv8 T8LinkSegProd2 T8LinkSegProd3 T8LinkSegProd4 T8LinkSegCons T8LinkSegMain T8LinkSegMain2 T8LinkSegMain3 T8LinkPriv9 T8LinkSegMain4 T8LinkPriv10 T8LinkPriv11 T8LinkSegModes T8LinkSegModesC T8LinkSegMain5 T8LinkSegMain6 T8LinkSegMain7 T8EcallLinkFinal T8EcallResume T8ResumeFacts T8LinkSegMain8 T8LinkSegMain9 T8StepsRed T8LinkSegMain10 T8LinkSegMain11 T8LinkSegRz T8LinkSegMain12 T8LinkLoop1 T8LinkLoop2 T8LinkLoop3 T8EcallFirstProd T8EcallFirstProdBoot T8EcallFirstProdBootEnv T8LinkConsB T8LinkConsC1 T8LinkConsC2 T8LinkConsC3 T8LinkConsLoop T8ConsMsgSeg T8ConsMsgOut T8ConsMsgLog T8ConsMsgLogR T8ConsMsgSimW T8ConsMsgSim T8ConsMsgSim2 T8ConsRoundK T8ConsMsgFirst T8ConsMsgFinal T8ConsMsgFinalL T8ConsMsgFinalReset T8ConsMsgAll T8EcallFirstCons T8KernelSpT T8ExecOutCongr T8EcallFirstProdFinal T8EcallFirstContract T8EcallFirstProdFull T8EcallFirstResume T8EcallFirstRegs T8EcallSecond T8RoundGen T8EcallLinkPRS T8LoopRound T8LinkLoopEq T8LinkLoopEqC T8ConsSimRounds T8ConsSimEnd T8KernelQ T8ConsQ T8RoundCon T8ConsRound T8RoundIface T8ProdSimRounds T8ProdSimBoot T8ProdSimEnd T8KernelAct T8KernelSpV T8AutoNextW T8KernelActV T8KernelQK T8MsgQueue T8RoundConA T8RoundConB T8ProdQueue T8ProdQueueS T8ProdQueue2 T8ProdQueue3 T8ProdReset T8EcallFirstConsFull T8RzRun3 T8SegI T8FirstSeg T8EcallFirstSim T8FirstSegC T8EcallFirstSimC T8RoundSim T8RoundSimC T8RoundOk T8RoundSeg T8RoundSegB T8RoundSegC T8RoundSegCons T8StepsFun T8ConsStart T8KernelSpU T8EndT T8EcallProd."
  for th in ia_restriction run_restriction run_restriction_priv translate_is_return cycle_restriction iaG_ia stepG_step stepG_addi stepG_add stepG_lui stepG_slli stepG_auipc stepG_lbu stepG_sw stepG_jal stepG_jalr stepG_beq stepG_sub stepG_and stepG_or stepG_xor stepG_slt stepG_sltu stepG_sll stepG_srl stepG_sra stepG_andi stepG_ori stepG_xori stepG_slti stepG_sltiu stepG_srli stepG_srai stepG_bne stepG_blt stepG_bge stepG_bltu stepG_bgeu run1_restriction run_restriction_metric run_restriction_priv_metric leak_addi leak_add leak_lui leak_slli leak_auipc leak_jal leak_lbu leak_sw leak_jalr leak_beq leak_sub leak_and leak_or leak_xor leak_slt leak_sltu leak_sll leak_srl leak_sra leak_andi leak_ori leak_xori leak_slti leak_sltiu leak_srli leak_srai leak_bne leak_blt leak_bge leak_bltu leak_bgeu; do echo "Print Assumptions T8Real.$th."; done
  if [ $KERNEL = 1 ]; then for th in ecall_contract_from_roundtrip reduce_Rm ctxs_roundtrip roundtrip_regs ecall_contract_from_kernel ecall_contract_conf_weaken ecall_contract_conf_from_roundtrip; do echo "Print Assumptions T8Kernel.$th."; done; for th in Wspec ksafeGWS_img phaseS ecall_exec ecall_exec_img ecall_contract_exec ecall_contract_img UEnv_code_same CodeReg_low own_disjoint dyn_cfg UEnv_code_mapped step_other_locals decode_actor abs_local_wspec diff_inv_hdiff trap_cell0 diff_step diff_inv_img ecall_exec_mid_img ecall_exec_mid_img_di kernel_switch_first_user ecall_exec_img_di ecall_exec_boot ecall_contract_conf_mono ecall_contract_conf_exec ecall_contract_conf_img; do echo "Print Assumptions T8KernelSp.$th."; done; for th in stepsE_ecall_plug w_of_event ecall_contract_img_event wspec_recv_empty wspec_recv_head ecall_contract_at_of_conf ecall_end_to_end_conf ecall_contract_at_of_conf ecall_end_to_end_at; do echo "Print Assumptions T8End.$th."; done; fi
  for th in Rz_s0_prod Rz_s0_cons Rz_setr Rz_wrb Rz_storew; do echo "Print Assumptions T8Rz.$th."; done
  for th in Rz_step_addi Rz_step_add Rz_step_lbu Rz_step_sw Rz_step_jal Rz_step_jalr0 Rz_step_beq Rz_step_bne Rz_step_blt Rz_step_bge Rz_step_bltu Rz_step_bgeu Rz_step_auipc; do echo "Print Assumptions T8RzStep.$th."; done
  for th in confined_prod confined_cons; do echo "Print Assumptions T8Conf.$th."; done; for th in confined_mD confined_mC; do echo "Print Assumptions T8ConfRun.$th."; done; for th in step_mono Rz_stepsEc; do echo "Print Assumptions T8RzRun.$th."; done; for th in invalidate_keep interpret_X run_restriction_X cycle_restriction_X run1_restriction_code; do echo "Print Assumptions T8LinkSeg.$th."; done; echo "Print Assumptions T8StoreOther.store_bytes_other."; for th in step_unique step_unique_det; do echo "Print Assumptions T8StepUniq.$th."; done; echo "Print Assumptions T8TrapUniq.trapstate_same."; echo "Print Assumptions T8EcallLinkAsm.ecall_link_trap."; echo "Print Assumptions T8TrapEntry.trap_entry_phase."; echo "Print Assumptions T8EcallStep.ecall_step."; for th in runsTo_det_step runsTo_det_steps DetSteps_fun runsTo_det_exact runsTo_det_exact_next; do echo "Print Assumptions T8RunsToDet.$th."; done; for th in stepGS_addi stepGS_lbu stepGS_sw stepGS_jal stepGS_jalr stepGS_beq stepGS_bgeu leakS_addi leakS_sw leakS_beq; do echo "Print Assumptions T8LinkSegG.$th."; done; for th in StepRz_jal StepRz_jalr0 StepRz_beq StepRz_bne StepRz_bgeu expand_StepRz; do echo "Print Assumptions T8RzSeg.$th."; done; for th in Rz_stepsEcZ sim_runx_cz; do echo "Print Assumptions T8RzRun2.$th."; done; for th in producer_in_image consumer_in_image; do echo "Print Assumptions T8LinkStart.$th."; done; for th in crt0_steps prod_crt0 cons_crt0; do echo "Print Assumptions T8LinkCrt0.$th."; done; for th in prod_start cons_start; do echo "Print Assumptions T8LinkStart2.$th."; done; for th in start_rm start_msg prod_link cons_link; do echo "Print Assumptions T8LinkStart3.$th."; done; for th in prod_link_dyn cons_link_dyn; do echo "Print Assumptions T8LinkStart4.$th."; done; for th in first_user_prod_link; do echo "Print Assumptions T8LinkStart5.$th."; done
  if [ $KERNEL = 1 ]; then for th in Hinv_prod inv_ret; do echo "Print Assumptions T8ProdInv.$th."; done; for th in Hinv_cons inv_ret; do echo "Print Assumptions T8ConsInv.$th."; done; for th in InvP0 producer_run_loop_sys_c InvC0 consumer_run_loop_sys_c; do echo "Print Assumptions T8SemC.$th."; done
  for th in InvP0W producer_run_loop_sys_cw InvC0W consumer_run_loop_sys_cw; do echo "Print Assumptions T8SemCW.$th."; done
  for th in wconfined_prod wconfined_cons noWP_prod_alloc2 noWP_cons_alloc2 noWP_prod_D noWP_cons_C; do echo "Print Assumptions T8ConfW.$th."; done
  for th in Hinv_prodW inv_ret; do echo "Print Assumptions T8ProdInvW.$th."; done; for th in Hinv_consW inv_ret; do echo "Print Assumptions T8ConsInvW.$th."; done
  for th in det_interpret det_interpret_unique det_run_bind; do echo "Print Assumptions T8LinkDet.$th."; done
  for th in det_getreg det_setreg det_getpc det_setpc det_startcycle det_endcycle det_leak det_loadbyte det_loadhalf det_loadword det_storebyte det_storehalf det_storeword; do echo "Print Assumptions T8LinkDetM.$th."; done
  for th in detp det_run_restriction rc_fin det_cycle det_run1 run1_interpret_unique; do echo "Print Assumptions T8LinkDetR.$th."; done; for th in det_seg seg_interpret_unique; do echo "Print Assumptions T8LinkDetS.$th."; done; for th in ownst_not_code store_wr; do echo "Print Assumptions T8LinkW.$th."; done
  for th in det_priv_of_base det_act_priv; do echo "Print Assumptions T8LinkPriv.$th."; done
  for th in det_run_restriction_priv_metric; do echo "Print Assumptions T8LinkPriv2.$th."; done
  for th in det_cycle_priv; do echo "Print Assumptions T8LinkPriv3.$th."; done
  for th in det_run1_priv; do echo "Print Assumptions T8LinkPriv4.$th."; done
  for th in xs_run1_unique; do echo "Print Assumptions T8LinkPriv5.$th."; done
  grep -E "^  Lemma (stepGP|leakP|iaGP)_" "$root/proofs/compcert-bridge/T8LinkPrivG.v" | sed -E 's/^  Lemma ([A-Za-z0-9_]+) .*/\1/' | while read -r th; do echo "Print Assumptions T8LinkPrivG.$th."; done
  grep -E "^  Lemma (stepGP|leakP|iaGP)_" "$root/proofs/compcert-bridge/T8LinkPrivG2.v" | sed -E 's/^  Lemma ([A-Za-z0-9_]+) .*/\1/' | while read -r th; do echo "Print Assumptions T8LinkPrivG2.$th."; done
  for th in xs_runN_unique xs_runN_interpret; do echo "Print Assumptions T8LinkPriv6.$th."; done
  echo "Print Assumptions T8PmpStack.pmp_gate_stack."
  echo "Print Assumptions T8LinkSegProd.segment_crt0."
  for th in DetAct_unique det_run_inv I_pres pres_act pres_run uses_nostore_bind; do echo "Print Assumptions T8LinkPriv7.$th."; done
  echo "Print Assumptions T8LinkPriv8.det_run1_priv_ns."
  echo "Print Assumptions T8LinkSegProd2.segment_crt0_free."
  for th in pmp_gate_code0 fetched_word uenv_prod_crt0; do echo "Print Assumptions T8LinkSegProd3.$th."; done
  echo "Print Assumptions T8LinkSegProd4.prod_crt0_priv."
  for th in pmp_gate_code1 uenv_cons_crt0 cons_crt0_priv; do echo "Print Assumptions T8LinkSegCons.$th."; done
  for th in main_path_prod_length code_inv_same_base; do echo "Print Assumptions T8LinkSegMain.$th."; done
  for th in pmp_load_code0 add4_zreg adv_zreg; do echo "Print Assumptions T8LinkSegMain2.$th."; done
  for th in CodeAt_nth XAt_nth uenv_prod_fetch; do echo "Print Assumptions T8LinkSegMain3.$th."; done
  for th in det_run_unique det_run1_priv_sw; do echo "Print Assumptions T8LinkPriv9.$th."; done
  echo "Print Assumptions T8LinkSegMain4.code_inv_sw."
  for th in xs_runN_unique_s detsteps_runN; do echo "Print Assumptions T8LinkPriv10.$th."; done
  for th in ustep_of_xs detsteps_runN_ustep; do echo "Print Assumptions T8LinkPriv11.$th."; done; echo "Print Assumptions T8EcallLinkFinal.ecall_link_prod."; echo "Print Assumptions T8EcallLinkFinal.ecall_link_prod_u."; echo "Print Assumptions T8EcallResume.ecall_resume_prod."; echo "Print Assumptions T8ResumeFacts.resume_facts."; echo "Print Assumptions T8EcallFirstContract.ecall_first_contract."; echo "Print Assumptions T8EcallFirstProdFull.ecall_first_prod_full."; echo "Print Assumptions T8EcallFirstResume.ecall_first_resume."; echo "Print Assumptions T8EcallFirstConsFull.ecall_first_cons_full."; for th in loop_head loop_tail_nz loop_tail_z; do echo "Print Assumptions T8LinkLoop1.$th."; done; for th in ufetchable_ecall_yield segment_loop_nz segment_loop_z; do echo "Print Assumptions T8LinkLoop2.$th."; done; echo "Print Assumptions T8EcallFirstRegs.ecall_first_resume_regs."; echo "Print Assumptions T8EcallSecond.ecall_second_prod_full."; echo "Print Assumptions T8LinkLoop3.segment_yield_back."; for th in round_gen round_close; do echo "Print Assumptions T8RoundGen.$th."; done; echo "Print Assumptions T8EcallLinkPRS.PRS_ecall_link."; for th in round_seg round_yield round_send round_full loop_rounds producer_rounds; do echo "Print Assumptions T8LoopRound.$th."; done; for th in round_close_con round_seg_con round_yield_con round_send_con round_full_con loop_rounds_con producer_rounds_con econ_mD; do echo "Print Assumptions T8RoundCon.$th."; done; for th in segment_cons_nm segment_cons_back ufetchable_ecall_cons_yield; do echo "Print Assumptions T8LinkConsLoop.$th."; done; for th in lui_stepC slli_stepC segment_cons_msg; do echo "Print Assumptions T8ConsMsgSeg.$th."; done; for th in cons_msg_out wk_0_msgw cons_msg_out_first cons_msg_out_b; do echo "Print Assumptions T8ConsMsgOut.$th."; done; for th in kernel_switch_first_user_log kernel_switch_first_user_log0 kernel_switch_first_user_log0_reset; do echo "Print Assumptions T8ConsMsgLog.$th."; done; for th in phaseSL ecall_exec_tL ecall_exec_tL_img round_genL round_seg_consqL; do echo "Print Assumptions T8ConsMsgLogR.$th."; done; for th in wspec_cons_head wspec_cons_log; do echo "Print Assumptions T8ConsMsgSimW.$th."; done; for th in msg_seg msg_sim msg_link; do echo "Print Assumptions T8ConsMsgSim.$th."; done; for th in kb0_msgw sw_state_x12 consumer_msg_second; do echo "Print Assumptions T8ConsMsgFirst.$th."; done; for th in kb0_reg_ne_m1 consumer_msg_final; do echo "Print Assumptions T8ConsMsgFinal.$th."; done; echo "Print Assumptions T8ConsMsgFinalL.consumer_msg_final_log."; echo "Print Assumptions T8ConsMsgFinalReset.consumer_msg_final_reset."; echo "Print Assumptions T8ConsMsgFinalReset.consumer_msg_final_reset_ex."; for th in goodO_reach_D cons_recv_write system_cons_write_all; do echo "Print Assumptions T8ConsMsgAll.$th."; done; for th in round_close_cons round_seg_cons consumer_round_nm consumer_round_back consumer_round_nm_full consumer_rounds_nm; do echo "Print Assumptions T8ConsRound.$th."; done; for th in round_close_con round_seg_con round_yield_con round_send_con round_full_con loop_rounds_con producer_rounds_con econ_mD; do echo "Print Assumptions T8RoundCon.$th."; done; for th in segment_cons_nm segment_cons_back ufetchable_ecall_cons_yield; do echo "Print Assumptions T8LinkConsLoop.$th."; done; for th in round_close_cons round_seg_cons consumer_round_nm consumer_round_back consumer_round_nm_full consumer_rounds_nm; do echo "Print Assumptions T8ConsRound.$th."; done; for th in econ_shape econc_shape; do echo "Print Assumptions T8RoundIface.$th."; done; for th in fredR_Lsr_false fredR_Lsr_true fredR_Lyr; do echo "Print Assumptions T8LinkLoopEq.$th."; done; echo "Print Assumptions T8ProdSimBoot.producer_sim_boot."; echo "Print Assumptions T8ProdSimEnd.producer_end_to_end."; echo "Print Assumptions T8KernelAct.ecall_exec_act_img."; echo "Print Assumptions T8KernelActV.ecall_exec_actV_img."; echo "Print Assumptions T8KernelQK.kernel_switch_first_user_qk."; for th in round_genK round_close_consK round_seg_consqK consumer_round_nmK consumer_round_backK; do echo "Print Assumptions T8ConsRoundK.$th."; done; echo "Print Assumptions T8ConsMsgSim2.sim_msg_after_round."; echo "Print Assumptions T8MsgQueue.msg_round."; echo "Print Assumptions T8RoundConA.round_seg_conA."; echo "Print Assumptions T8RoundConB.round_full_conA."; echo "Print Assumptions T8RoundConB.loop_rounds_conA."; echo "Print Assumptions T8ProdQueueS.ecall_first_resume_log."; echo "Print Assumptions T8ProdQueue2.round_joint."; echo "Print Assumptions T8ProdQueue2.producer_queue2."; echo "Print Assumptions T8ProdQueue3.round_joint2."; echo "Print Assumptions T8ProdQueue3.producer_queue_sub."; echo "Print Assumptions T8ProdReset.producer_end_to_end_reset."; echo "Print Assumptions T8ProdReset.producer_end_to_end_reset_ex."; echo "Print Assumptions T8StRetWitness.stret_exists."; for th in round_sim_c loop_rounds_sim_c; do echo "Print Assumptions T8ConsSimRounds.$th."; done; for th in loop_rounds_simx_c; do echo "Print Assumptions T8ConsSimEnd.$th."; done; echo "Print Assumptions T8KernelQ.kernel_switch_first_user_q."; echo "Print Assumptions T8ConsQ.consumer_first_recv_nm."; echo "Print Assumptions T8KernelSpU.ecall_exec_t_img."; echo "Print Assumptions T8ConsStart.cons_start_priv."; echo "Print Assumptions T8EndT.ecall_end_to_end_conf_t."; echo "Print Assumptions T8EcallProd.ecall_prod_contract."
  for th in load_Z_ext unsigned_add_small codeAtP_of_inv; do echo "Print Assumptions T8LinkSegMain5.$th."; done
  echo "Print Assumptions T8LinkSegMain6.straight_line."
  for th in det_run_runN_app one_step lbu_step jal_step; do echo "Print Assumptions T8LinkSegMain7.$th."; done
  echo "Print Assumptions T8LinkSegMain8.sw_step."
  echo "Print Assumptions T8LinkSegModes.chain_seq."
  echo "Print Assumptions T8LinkSegModesC.modeRun_of_chain."
  echo "Print Assumptions T8LinkSegMain9.main_prefix_prod."
  echo "Print Assumptions T8LinkSegMain10.main_rest_prod."
  echo "Print Assumptions T8LinkSegMain11.segment_main_prod."
  for th in Rz_red Rz_run_red; do echo "Print Assumptions T8LinkSegRz.$th."; done
  for th in mp_as_sP ufetchable_ecall_prod; do echo "Print Assumptions T8LinkSegMain12.$th."; done
  for th in runsTo_of_det ecall1_link_core; do echo "Print Assumptions T8EcallFirstProd.$th."; done
  echo "Print Assumptions T8EcallFirstProdBoot.Rm_of_trap."
  for th in dyn_hw_ok ecall1_link_boot; do echo "Print Assumptions T8EcallFirstProdBootEnv.$th."; done
  for th in codeAtPC_of_inv code_invC_sw straight_lineC one_stepC jal_stepC sw_stepC; do echo "Print Assumptions T8LinkConsB.$th."; done
  for th in uenv_cons_fetchok main_prefix_cons; do echo "Print Assumptions T8LinkConsC1.$th."; done
  echo "Print Assumptions T8LinkConsC2.main_rest_cons."
  for th in segment_main_cons ufetchable_ecall_cons; do echo "Print Assumptions T8LinkConsC3.$th."; done
  echo "Print Assumptions T8EcallFirstCons.ecall1_link_core_cons."
  for th in ia_det run_det steps_fun; do echo "Print Assumptions T8StepsFun.$th."; done
  echo "Print Assumptions T8KernelSpT.ecall_exec_t."; echo "Print Assumptions T8ExecOutCongr.ExecOut_congr."; echo "Print Assumptions T8EcallFirstProdFinal.ecall1_link_final."; echo "Print Assumptions T8StepsRed.steps_redS."; echo "Print Assumptions T8RzRun3.sim_xos_z."; echo "Print Assumptions T8RzRun3.sim_xov_z."; echo "Print Assumptions T8RzRun3.sim_xor_z."; for th in stepsSegsCZ_I_app pc_fold_redS okL_LI0; do echo "Print Assumptions T8SegI.$th."; done; for th in prod_first_seg prod_first_ecall_sim prod_ecall_sim_from_reset; do echo "Print Assumptions T8FirstSeg.$th."; done; for th in prod_ecall_sim_real prod_first_round_sim; do echo "Print Assumptions T8EcallFirstSim.$th."; done; for th in cons_first_seg cons_ecall_sim_from_reset; do echo "Print Assumptions T8FirstSegC.$th."; done; for th in cons_ecall_sim_real cons_first_round_sim; do echo "Print Assumptions T8EcallFirstSimC.$th."; done; fi
} > "$R/T8Assump2.v"
kf=(); [ $KERNEL = 1 ] && kf=(-Q "$KB" '')
(cd "$R" && rocq c "${pflags[@]}" "${kf[@]}" T8Assump2.v > T8Assump2.log 2>&1) || { grep -B2 -A12 -E "^(Error|File)" "$R/T8Assump2.log" | head -40; echo "ÉCHEC : T8Assump2 (voir $R/T8Assump2.log)" >&2; exit 1; }
t2=$(grep -c "^Print Assumptions" "$R/T8Assump2.v" || true)
n2=$(grep -c "^Closed under the global context\|^Axioms:" "$R/T8Assump2.log" || true)
if [ "$n2" != "$t2" ]; then echo "relevé des axiomes de T8Real/T8Kernel incomplet ($n2 sur $t2)" >&2; exit 1; fi
if [ -n "$(grep -E "^[A-Za-z_.0-9']+ :" "$R/T8Assump2.log" | grep -Ev "$OKAX" || true)" ]; then
  echo "axiome inattendu (T8Real/T8Kernel) :" >&2; grep -E "^[A-Za-z_.0-9']+ :" "$R/T8Assump2.log" | grep -Ev "$OKAX" >&2; exit 1
fi
echo "T8Real : ia_restriction, run_restriction(_priv), cycle_restriction ; T8Kernel : $( [ $KERNEL = 1 ] && echo 'ecall_contract_img (hypothèses : Dyn de l état de départ, Hdiff, Hread, Rz ; Dyn et Hdiff déchargées au premier état utilisateur de l image après boot.s (ecall_exec_boot) et conservées par NextRound ; que l image contienne les binaires CompCert de T8Prod/T8Cons n est pas établi ; Hread n est pas déchargée : ecall_contract_conf_img la remplace par la confinement de la mémoire CompCert (Confined), non vérifié pour T8Prod/T8Cons ; le lien état réduit ↔ machine de la trappe (EcallLink) et la file vide du consommateur ne sont pas démontrés ; L1∘L2∘L3 non énoncée)' || echo 'non compilé' ) : $t2 relevés d'axiomes"
echo "T8 : $t théorèmes (fonctions, données, rejets de toutes les altérations d'un bit, simulations par instruction), axiomes : Parameters de CompCert (Archi.ptr64, Asm.high_half/low_half) et axiomes classiques de la bibliothèque"
echo "   producer : $(grep -c '^Theorem' "$R/T8Producer.v") théorèmes ; consumer : $(grep -c '^Theorem' "$R/T8Consumer.v")"

# ---- contre-épreuves au niveau du script : l'altération DOIT être refusée ----
neg() { # neg DESCRIPTION  (le fichier courant est $R/T8Neg.v)
  if (cd "$R" && rocq c "${flags[@]}" T8Neg.v > T8Neg.log 2>&1); then echo "ÉCHEC DE LA CONTRE-ÉPREUVE : $1 accepté" >&2; exit 1; fi
  echo "refusé comme attendu : $1"
}
# (a) un bit du binaire du producteur (octet 0x1c de main : l'immédiat de addi sp, sp, -16)
cp "$U/producer.bin" "$R/producer.mut.bin"; printf '\x00' | dd of="$R/producer.mut.bin" bs=1 seek=$((0x201e - 0x2000)) conv=notrunc 2>/dev/null
gen Producer "$U/producer.json" "$U/producer.elf" "$R/producer.mut.bin" "$R/T8Neg.v" > /dev/null
neg "bit du binaire du producteur modifié"
# (b) une constante du texte .s imprimé : addi x2, x2, -16 -> -32 ; le recoupement AST / .s DOIT la refuser (contrôle de l'imprimeur)
sed 's/addi\tx2, x2, -16/addi\tx2, x2, -32/' "$U/producer.s" > "$R/producer.mut.s"
cmp -s "$U/producer.s" "$R/producer.mut.s" && { echo "mutation (b) sans effet" >&2; exit 1; }
if gen Producer "$U/producer.json" "$U/producer.elf" "$U/producer.bin" "$R/T8Neg.v" --s "$R/producer.mut.s" > "$R/T8Neg.out" 2>&1; then
  echo "ÉCHEC DE LA CONTRE-ÉPREUVE : texte .s modifié accepté par le recoupement" >&2; exit 1
fi
grep -q "^DIFF" "$R/T8Neg.out" || { echo "ÉCHEC : refus sans DIFF" >&2; cat "$R/T8Neg.out" >&2; exit 1; }
echo "refusé comme attendu (recoupement AST / .s) : constante du texte imprimé du producteur modifiée"
# (c) un octet de donnée (« Hello » -> « Hellp »)
cp "$U/producer.bin" "$R/producer.mut.bin"; printf 'p' | dd of="$R/producer.mut.bin" bs=1 seek=$((0x20a4 - 0x2000)) conv=notrunc 2>/dev/null
gen Producer "$U/producer.json" "$U/producer.elf" "$R/producer.mut.bin" "$R/T8Neg.v" > /dev/null
neg "octet de donnée du producteur modifié"
# (d) le consommateur : un octet du code
cp "$U/$CONS.bin" "$R/consumer.mut.bin"; printf '\x13' | dd of="$R/consumer.mut.bin" bs=1 seek=$((0x3038 - 0x3000)) conv=notrunc 2>/dev/null
gen Consumer "$U/$CONS.json" "$U/$CONS.elf" "$R/consumer.mut.bin" "$R/T8Neg.v" > /dev/null
neg "octet du code du consommateur modifié"
# (e) une constante de l'AST dumpé : le premier `addi x8, x8, 1` du producteur devient `addi x8, x8, 2` ;
#     la compilation Rocq DOIT échouer (le binaire dit 1), et le recoupement avec le .s DOIT donner un DIFF.
python3 -I - "$U/producer.json" "$R/producer.mut.json" <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
n = 0
for f in d["Asm Ast"]["Functions"]:
    for i in f["Fun Code"]:
        a = i["Args"]
        if n == 0 and i["Mnemonic"] == "Paddiw" and a[0] == a[1] == {"Register": "x8"} and a[2] == {"Integer": 1}:
            a[2] = {"Integer": 2}; n += 1
if n != 1: sys.exit("mutation (e) sans effet")
json.dump(d, open(sys.argv[2], "w"))
PY
gen Producer "$R/producer.mut.json" "$U/producer.elf" "$U/producer.bin" "$R/T8Neg.v" > /dev/null
neg "constante de l'AST du producteur modifiée (compilation Rocq)"
if gen Producer "$R/producer.mut.json" "$U/producer.elf" "$U/producer.bin" "$R/T8Neg2.v" --s "$U/producer.s" > "$R/T8Neg.out" 2>&1; then
  echo "ÉCHEC DE LA CONTRE-ÉPREUVE : AST modifié accepté par le recoupement" >&2; exit 1
fi
grep -q "^DIFF" "$R/T8Neg.out" || { echo "ÉCHEC : refus sans DIFF" >&2; exit 1; }
echo "refusé comme attendu (recoupement AST / .s) : constante de l'AST du producteur modifiée"
# Validation de traduction des programmes de test (449 théorèmes, ~10 min) : VALIDATE_TESTS=1.
if [ "${VALIDATE_TESTS:-0}" = 1 ]; then CCDIR="$CC" OUT="$OUT/tests" bash "$root/scripts/t8-validate-tests.sh" "$B" | tail -1; fi
# Couverture du dumper : tous les constructeurs entiers RV32IM émis, AST contre texte (36 compilations, ~1 min).
if [ "${DUMP_COVERAGE:-1}" = 1 ]; then CCDIR="$CC" OUT="$OUT/dump-coverage" bash "$root/scripts/t8-dump-coverage.sh" | tail -1; fi
# Décompte des axiomes par nom (relevés T8Assump.log et T8Assump2.log), pour que le journal le contienne.
echo "axiomes par nom (relevés Print Assumptions : blocs Axioms: / Closed under) :"
for lg in T8Assump T8Assump2; do
  echo "  $lg.log : $(grep -c '^Axioms:' "$R/$lg.log" || true) avec axiomes, $(grep -c '^Closed under the global context' "$R/$lg.log" || true) clos"
  grep -E "^[A-Za-z_.0-9']+ :" "$R/$lg.log" | sed -E "s/ :.*//" | sort | uniq -c | sed -E "s/^ *([0-9]+) (.*)/    \2 : \1/" || true
done
echo "T8 : validation de traduction OK (hors confiance : voir docs/t8-compcert-riscv-coq-cadrage.md)"
