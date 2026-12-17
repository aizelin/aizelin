#!/bin/bash
# Compile les preuves du micronoyau (proofs/kernel) contre un arbre bedrock2 dont le dossier
# processor est déjà construit (make processor).
#
# Usage : scripts/kernel-build.sh [--dry-run] [racine-du-clone]
#   La liste des cibles et leur ordre viennent de `rocq dep` (deps.mk), pas d'une liste figée.
# Variables :
#   OUT      dossier de sortie des .vo            (défaut ~/kernel-build)
#   EXCLUDE  modules à ne pas construire, séparés par espaces ; leurs dépendants transitifs
#            sont retirés aussi. Défaut : la famille cassée (voir DEFAULT_EXCLUDE ci-dessous).
#            EXCLUDE="" pour tout construire.
#   ONLY     si non vide : ne construire que ces modules et leurs dépendances locales
#   JOBS     parallélisme de make (défaut 3)
#   PA=1     lance ensuite `Print Assumptions` (lignes dont les modules sont construits)
#   TIMING=1 écrit $OUT/<module>.time : durée de chaque commande (`rocq c -time-file`)
#   BUILD_LOCK=0  sans le verrou de scripts/build-lock.sh (pris par défaut, sauf --dry-run)
#   OUTILS   dossier des outils frères (défaut ../outils à côté du dépôt) ; s'il contient rocq-ledger,
#            $OUT/kernel-build.ledger reçoit `fresh` (et `cost` avec TIMING=1). OUTILS=interne : sauté.
# Reprise : les .v sont copiés par le contenu ; relancé sur le même OUT, le script ne reconstruit que
# les modules modifiés et leurs dépendants. Validation finale : OUT neuf (clone neuf), jamais un OUT réutilisé.
# --dry-run : affiche l'ordre et le résumé (construits/exclus), ne compile rien.
# Résumé final : $OUT/kernel-build.summary (construits, échoués, non construits, exclus).
# Code de sortie 1 si au moins un échec.
set -e
DRY=0; [ "$1" = "--dry-run" ] && { DRY=1; shift; }
ROOT=${1:-$HOME/risc-v}
B=$ROOT/deps/bedrock2
OUT=${OUT:-$HOME/kernel-build}
JOBS=${JOBS:-3}
DEFAULT_EXCLUDE="KHwIrq KHw KHwL KHwSys KHwOut KHwIso KHwNI KHwProg KHwSysOut KHwLive KHwSimN KHwCycles KServed KSpecRun KLive KBoundSys KBoundDischarge KResetN KSafeN"
EXCLUDE=${EXCLUDE-$DEFAULT_EXCLUDE}
ONLY=${ONLY:-}
HERE=$(cd "$(dirname "$0")" && pwd)
ulimit -c 0
# verrou (scripts/build-lock.sh) : places limitées, mémoire libre, refus d'un second build vers le même OUT ; BUILD_LOCK=0 pour s'en passer
if [ "$DRY" = 0 ] && [ "${BUILD_LOCK-1}" != 0 ]; then . "$HERE/build-lock.sh"; build_lock_or_exit "kernel-build-$(printf %s "$OUT" | md5sum | cut -c1-8)"; fi
source "$ROOT/env/versions.env"; eval "$(opam env --switch="${OPAM_SWITCH}")"
mkdir -p "$OUT"
# copie par le contenu : un .v inchangé garde sa date, donc make ne reconstruit que les fichiers modifiés
# et leurs dépendants (un `cp` seul réécrivait tous les .v, donc tout se reconstruisait à chaque lancement)
for f in "$HERE"/../proofs/kernel/*.v; do cmp -s "$f" "$OUT/${f##*/}" || cp "$f" "$OUT/"; done
cd "$OUT"
flags=$(python3 -I "$HERE/rocq-paths.py" kernel -D "bedrock2=$B") || { echo "rocq-paths.py a échoué" >&2; exit 2; }
eval rocq dep $flags *.v > deps.mk 2> dep.err || { cat dep.err; exit 2; }
# plan : ordre topologique, exclusions (avec dépendants), sélection ONLY
EXCLUDE="$EXCLUDE" ONLY="$ONLY" python3 -I - <<'PY'
import os,re,glob
mods=sorted(f[:-2] for f in glob.glob('*.v') if f!='pa.v')
S=set(mods); deps={m:set() for m in mods}
txt=open('deps.mk').read().replace('\\n',' ')
for l in txt.splitlines():
    if ':' not in l: continue
    lhs,rhs=l.split(':',1)
    t=[x for x in lhs.split() if x.endswith('.vo')]
    if not t: continue
    m=os.path.basename(t[0])[:-3]
    if m not in S: continue
    for d in rhs.split():
        if d.endswith('.vo'):
            n=os.path.basename(d)[:-3]
            if n in S and n!=m and '/' not in d.lstrip('./'): deps[m].add(n)
ex=set(os.environ['EXCLUDE'].split()); only=set(os.environ['ONLY'].replace(',',' ').split())
unk=(ex|only)-S
if unk: print('AVERTISSEMENT modules inconnus :',' '.join(sorted(unk)))
rev={m:set() for m in mods}
for m,ds in deps.items():
    for d in ds: rev[d].add(m)
dropped=set(); st=[m for m in ex if m in S]
while st:
    m=st.pop()
    if m in dropped: continue
    dropped.add(m); st.extend(rev[m])
keep=set(mods)
if only:
    keep=set(); st=[m for m in only if m in S]
    while st:
        m=st.pop()
        if m in keep: continue
        keep.add(m); st.extend(deps[m])
excluded=sorted(dropped&keep) if only else sorted(dropped)
# n'exclut pas ce qui a été retiré par ONLY seulement
build=[m for m in mods if m in keep and m not in dropped]
order=[];seen=set()
def vis(m):
    if m in seen: return
    seen.add(m)
    for d in sorted(deps[m]): vis(d)
    order.append(m)
for m in build: vis(m)
order=[m for m in order if m in set(build)]
open('plan.order','w').write('\n'.join(order)+'\n')
open('plan.excluded','w').write('\n'.join(excluded)+'\n')
open('plan.n','w').write(str(len(mods)))
print('modules : %d  à construire : %d  exclus (avec dépendants) : %d'%(len(mods),len(order),len(excluded)))
PY
mapfile -t ORDER < <(grep . plan.order); mapfile -t EXCL < <(grep . plan.excluded)
echo "== ordre :"; printf '  %s\n' "${ORDER[@]}"
echo "== exclus (${#EXCL[@]}) : ${EXCL[*]}"
if [ $DRY = 1 ]; then echo "(--dry-run : rien compilé)"; exit 0; fi
{ echo 'include deps.mk'; echo '%.vo: %.v'; printf '\t@echo "== $*"; rocq c %s $(if $(TIMING),-time-file $*.time,) $< > $*.log 2>&1 || echo "ECHEC $*"\n' "$flags"; } > Makefile
rm -f ECHEC.list
targets=(); for m in "${ORDER[@]}"; do targets+=("$m.vo"); done
guard=""; [ -f "$HERE/rocq-guard.py" ] && guard="python3 $HERE/rocq-guard.py 20000000"
$guard make -k -j"$JOBS" "${targets[@]}" 2>&1 | tee make.log | grep -E "^ECHEC|^make.*Error" || true
BUILT=(); FAILED=(); NOTBUILT=()
for m in "${ORDER[@]}"; do
  if [ -f "$m.vo" ] && [ "$m.vo" -nt "$m.v" ]; then BUILT+=("$m")
  elif grep -q "^ECHEC $m\$" make.log; then FAILED+=("$m")
  else NOTBUILT+=("$m"); fi
done
{
  echo "construits : ${#BUILT[@]}";            echo "  ${BUILT[*]}"
  echo "échoués : ${#FAILED[@]}";              echo "  ${FAILED[*]}"
  echo "non construits (dépendance en échec) : ${#NOTBUILT[@]}"; echo "  ${NOTBUILT[*]}"
  echo "exclus : ${#EXCL[@]}";                 echo "  ${EXCL[*]}"
} | tee kernel-build.summary
for m in "${FAILED[@]}"; do echo "--- $m.log (fin)"; tail -n 15 "$m.log"; done
# registre : rocq-ledger (dépôt frère $OUTILS/rocq-ledger) contrôle la cohérence des .vo de OUT (fresh) et, avec
# TIMING=1, le coût par module et le chemin critique (cost) ; fichier séparé, kernel-build.summary reste intact
# (claims-check le lit). Outil absent ou OUTILS=interne : étape sautée (pas d'équivalent interne, rien ne change).
OUTILS=${OUTILS:-$HERE/../../outils}
LEDGER=$OUTILS/rocq-ledger/rocq_ledger.py
if [ "$OUTILS" != interne ] && [ -f "$LEDGER" ]; then
  { echo "== rocq-ledger fresh"; python3 -I "$LEDGER" fresh . || echo "(fresh : .vo périmés ou incohérents, code $?)"
    if [ -n "${TIMING:-}" ]; then echo "== rocq-ledger cost"; python3 -I "$LEDGER" cost . || echo "(cost : code $?)"; fi
  } > kernel-build.ledger 2>&1
  echo "registre : $OUT/kernel-build.ledger ($(grep -m1 '\.vo' kernel-build.ledger))"
fi
if [ "${PA:-0}" = 1 ]; then
  PA_SRC=$(printf 'Require KTrapIrq.\nPrint Assumptions KTrapIrq.kernel_trap_i_ok.\nRequire Import KEnd KIso KChain KChain2 KChain3 KChain4 KChain5 KChain6 KChain7 KChain8.\nRequire processor.KernelBoot processor.KernelUSys.\nPrint Assumptions KEnd.kernel_roundtrip.\nPrint Assumptions KIso.isolation_concrete.\nPrint Assumptions KChain.tramp_kernel_exit.\nPrint Assumptions KChain2.trap_cycle.\nPrint Assumptions KChain3.user_trap_cycle.\nPrint Assumptions KChain4.user_phase_cycle.\nPrint Assumptions KChain5.boot_phase_cycle.\nPrint Assumptions processor.KernelBoot.boot_encodes.\nPrint Assumptions processor.KernelBoot.boot_correct.\nPrint Assumptions KChain6.good_after_cycle.\nPrint Assumptions KChain6.loop_step.\nPrint Assumptions KChain6.live_all.\nPrint Assumptions KChain7.boot_good.\nPrint Assumptions KChain7.boot_live.\nPrint Assumptions KernelUSys.user_UT.\nPrint Assumptions KChain8.good2_after_cycle.\nPrint Assumptions KChain8.loop_step2.\nPrint Assumptions KChain8.live_all2.\nPrint Assumptions KChain8.boot_live2.\nRequire KImageStat.\nPrint Assumptions KImageStat.stat2_img.\nRequire KFinal.\nPrint Assumptions KFinal.system_runs.\nRequire KImageMem KImageBoot KImageEx.\nPrint Assumptions KImageMem.instrs_kernel_valid.\nPrint Assumptions KImageBoot.ctxs_img_all.\nPrint Assumptions KImageEx.E_pcode_ex.\nPrint Assumptions KImageEx.dynboot_img.\nPrint Assumptions KChain8.live_allA.\nPrint Assumptions KChain8.boot_liveA.\nPrint Assumptions KFinal.system_runs_abs.\nPrint Assumptions KFinal.abs_isolation.\nRequire KImageHex2.\nPrint Assumptions KImageHex2.img_mem_boot.\nPrint Assumptions KImageHex2.dynboot_hex.\nPrint Assumptions KImageHex2.Hled_img.\nPrint Assumptions KFinal.system_runs_hex.\nPrint Assumptions KFinal.system_runs_abs_hex.\nRequire KReset processor.KernelBootRT.\nPrint Assumptions processor.KernelBootRT.boot_RT.\nPrint Assumptions KReset.img_CodeAt.\nPrint Assumptions KReset.img_XAt.\nPrint Assumptions KReset.system_from_reset.\nRequire processor.KernelMT.\nPrint Assumptions processor.KernelMT.MT_tail.\nPrint Assumptions processor.KernelMT.MT_lw.\nPrint Assumptions processor.KernelMT.MT_sw.\nPrint Assumptions processor.KernelMT.MT_jal.\nPrint Assumptions processor.KernelMT.MT_csrrw.\nPrint Assumptions processor.KernelMT.MT_csrr.\nPrint Assumptions processor.KernelMT.MT_mret.\nRequire processor.KernelMT2.\nPrint Assumptions processor.KernelMT2.MT_saves.\nPrint Assumptions processor.KernelMT2.MT_loads.\nPrint Assumptions processor.KernelMT2.tramp_RT.\nPrint Assumptions processor.KernelMT2.trap_exit_RT.\nPrint Assumptions processor.KernelMT2.trap_entry_RT.\nRequire processor.KernelEmbedS.\nPrint Assumptions processor.KernelEmbedS.interpret_embed_S.\nPrint Assumptions processor.KernelEmbedS.RT_embed_S.\nRequire processor.KernelGateImg.\nPrint Assumptions processor.KernelFrame.RT_frame.\nPrint Assumptions processor.KernelGateImg.gate_img.\nPrint Assumptions processor.KernelGateImg.RT_embed_restricted.\nPrint Assumptions processor.KernelMT2.trap_exit_a0_RT.\nRequire processor.KernelMTN processor.KernelSnipN processor.KernelMT2N.\nPrint Assumptions processor.KernelMTN.MTN_tail.\nPrint Assumptions processor.KernelSnipN.MTN_snip.\nPrint Assumptions processor.KernelMT2N.tramp_RTN.\nPrint Assumptions processor.KernelMT2N.trap_exit_RTN.\nPrint Assumptions processor.KernelMT2N.trap_entry_RTN.\nPrint Assumptions processor.KernelMT2N.trap_exit_a0_RTN.\nRequire KCycleN.\nPrint Assumptions KCycleN.exit_cont_QN.\nPrint Assumptions KCycleN.tramp_kernel_exit_RT_QN.\nPrint Assumptions KCycleN.trap_cycle_RT_QN.\nRequire KRTEmbed KSafeImg.\nPrint Assumptions KRTEmbed.trap_cycle_RT.\nPrint Assumptions KRTEmbed.leaf_safe.\nPrint Assumptions KSafeImg.Fk_dom_img.\nPrint Assumptions KSafeImg.ksafe_img.\nPrint Assumptions processor.KernelUSys.user_store_confined.\nPrint Assumptions processor.KernelPmpProc.pmp_p0_store_confined.\nPrint Assumptions processor.KernelPmpProc.pmp_p1_store_confined.\nRequire KRTEmbedQ KChain9.\nPrint Assumptions KRTEmbedQ.leaf_safe_Q.\nPrint Assumptions KChain9.ksafeG_img.\nRequire processor.KernelUSysR KFinalC.\nPrint Assumptions processor.KernelUSysR.user_UTR.\nPrint Assumptions processor.KernelUSysR.UT_RM.\nPrint Assumptions KChain9.good2_step.\nPrint Assumptions KChain9.liveC_all.\nPrint Assumptions KFinalC.system_from_reset_C.\nRequire KHwInv KHwMem.\nPrint Assumptions KHwInv.sysinv_step.\nPrint Assumptions KHwInv.sysinv_reset.\nPrint Assumptions KHwMem.riscvMemInit_img.\nRequire KHwIrq KHw processor.KernelIrqRun processor.KernelUnch.\nPrint Assumptions KHwIrq.fetchok_of_unch.\nPrint Assumptions processor.KernelIrqRun.run1_irq.\nPrint Assumptions processor.KernelUnch.sat_unch.\nPrint Assumptions KHw.hinv_step.\nPrint Assumptions KHw.hinv_reset.\nPrint Assumptions KHw.hw_system.\nRequire KChain10 KHwL.\nPrint Assumptions KChain10.good2L_step.\nPrint Assumptions KChain10.boot_good2L.\nPrint Assumptions KHwL.system_from_reset_L.\nPrint Assumptions KHwL.hinvL_step.\nPrint Assumptions KHwL.hinvL_reset.\nPrint Assumptions KHwL.hw_system_abs.\nRequire KIsoMem KHwIso.\nPrint Assumptions KIsoMem.ksafeH_img.\nPrint Assumptions KIsoMem.good2L_iso_step.\nPrint Assumptions KHwIso.sysinvI_reset.\nPrint Assumptions KHwIso.hinvI_step.\nPrint Assumptions KHwIso.hinvI_reset.\nPrint Assumptions KHwIso.hw_system_iso.\nRequire processor.KernelPmpSnip.\nPrint Assumptions processor.KernelPmpSnip.Trip_snip.\nPrint Assumptions processor.KernelPmpSnip.MT_snip.\nPrint Assumptions processor.KernelUSys.user_load_confined.\nPrint Assumptions processor.KernelUSys.user_fetch_confined.\nRequire KOut.\nPrint Assumptions KChain9.ksafeGW_img.\nPrint Assumptions KOut.auto_next.\nPrint Assumptions KOut.goodO_step.\nPrint Assumptions KOut.system_from_reset_O.\nRequire KHwOut.\nPrint Assumptions KHwOut.sysinvO_log.\nPrint Assumptions KHwOut.hw_output.\nRequire KLive.\nPrint Assumptions KOut.goodO_step_m.\nPrint Assumptions KLive.goodO_reach.\nPrint Assumptions KLive.system_output_live.\nPrint Assumptions KLive.system_output.\nRequire KHwLive.\nPrint Assumptions KHwLive.runsTo_xle.\nPrint Assumptions KHwLive.hinvO_live.\nPrint Assumptions KHwLive.hw_output_live.\nRequire processor.KamiProgress.\nPrint Assumptions processor.KamiProgress.exec_fires.\nPrint Assumptions processor.KamiProgress.init_phase.\nPrint Assumptions processor.KamiProgress.proc_exec_progress.\nPrint Assumptions processor.KamiProgress.proc_progress.\nRequire processor.KamiPipeRelD.\nPrint Assumptions processor.KamiPipeRelD.p4mm_proc_stepSim.\nPrint Assumptions processor.KamiPipeRelD.p4mm_proc_init.\nPrint Assumptions processor.KamiPipeRelD.p4mm_behavior_rel.\nPrint Assumptions processor.KamiPipeRelD.p4mm_step_rel.\nPrint Assumptions processor.KamiPipeRelD.PipeRS_table.
Require processor.KamiPipeInvC processor.KamiPipeInv processor.KamiPipeProg.
Print Assumptions processor.KamiPipeInvC.p3st_prog_inv_ok.
Print Assumptions processor.KamiPipeInv.reachable_kinds.
Print Assumptions processor.KamiPipeInv.p4mm_kinv.
Print Assumptions processor.KamiPipeProg.progress_step.
Print Assumptions processor.KamiPipeProg.p4mm_progress.
Print Assumptions processor.KamiPipeProg.p4mm_progress_run.
Print Assumptions processor.KamiPipeProg.p4mm_progress_rel.
Print Assumptions processor.KamiPipeProg.p4mm_progress_proc.
Require processor.KamiHwProg KHwProg.
Print Assumptions processor.KamiHwProg.proc_step_class.
Print Assumptions processor.KamiHwProg.spec_step.
Print Assumptions processor.KamiHwProg.p4mm_spec_progress.
Require processor.KernelUSysN KBound.
Print Assumptions processor.KernelUSysN.user_UTN.
Print Assumptions processor.KernelCount.runsToN_trans.
Print Assumptions KBound.gap_deadline.
Require KBoundSys.
Print Assumptions KBoundSys.goodO_step_cnt.
Print Assumptions KBoundSys.output_char_cycles.
Require KBoundDischarge KSafeN.
Print Assumptions KBoundDischarge.kernelbound_of_ksafe.
Print Assumptions KSafeN.ksafeGWN_img_final.
Print Assumptions KSafeN.output_char_cycles_img.
Print Assumptions KSafeN.output_char_steps_img.
Print Assumptions KSafeN.output_char_cycles_sim.
Require KHwSimN processor.KamiHwSim.
Print Assumptions KHwSimN.liveI_evN.
Require KHwCycles.
Print Assumptions KHwCycles.hw_char_cycles.
Require KResetN processor.KernelBootN.
Print Assumptions KResetN.reset_boot_steps.
Require KServed.
Print Assumptions KServed.hw_served.
Print Assumptions processor.KernelBootN.boot_RTN.
Print Assumptions processor.KamiHwSim.p4mm_cycles_bound.
Require processor.KamiHwLoaded processor.KernelHwSim.
Print Assumptions processor.KamiHwLoaded.loaded_stable.
Print Assumptions processor.KernelHwSim.cycles_bound.
Print Assumptions processor.KernelCount.runsToN_of_metric.
Require processor.KernelCountRun processor.KernelCountGate KKernelCostLog KRTEmbedQN.
Print Assumptions processor.KernelCount.runsToN_of_metric_inv.
Print Assumptions processor.KernelCountRun.run1_cnt.
Print Assumptions processor.KernelCountRun.cstep_counted.
Print Assumptions processor.KernelCountGate.RTN_embed_restricted.
Print Assumptions KCost.cost_call.
Print Assumptions KKernelCost.kernel_trap_compiled_cost.
Print Assumptions KKernelCostLog.kernel_trap_compiled_log_N.
Print Assumptions KRTEmbedQN.kernel_exit_RTN_Q.
Require KRTEmbedQN2.
Print Assumptions KRTEmbedQN2.kernel_exit_RT_QN.
Print Assumptions KHwProg.liveI_ev.
Print Assumptions KHwProg.hinvO_ev.
Print Assumptions KHwProg.p4mm_output_progress.
Print Assumptions KHwProg.hw_output_progress.
Require KSpecRun.
Print Assumptions KSpecRun.spec_run_inv.
Print Assumptions KSpecRun.spec_run_output.
Require processor.KernelAbi.
Print Assumptions processor.KernelAbi.abi_contract.
Print Assumptions processor.KernelAbi.stubs_write_only.
Require KHwInvI KHwMie KHwOutQ KStepIG.
Print Assumptions KHwInvI.RT_XSI.
Print Assumptions KHwInvI.UT_XSI.
Print Assumptions KHwInvI.UT_XSI_C.
Print Assumptions KHwInvI.UT_XSI_I.
Print Assumptions KHwMie.img_fetchm.
Print Assumptions KHwMie.fetchokm_of_unch.
Print Assumptions KHwOutQ.hw_system_Q_out.
Require KOutQD12 KResetND.
Print Assumptions KOutQD12.hw_system_Q_out_D.
Print Assumptions KResetND.reset_boot_stepsD.
Print Assumptions KResetND.boot_sysinvQOD_N.
Print Assumptions KStepIG.hw_system_Q_iso.
Require processor.KernelUserNI KHwNI.
Print Assumptions processor.KernelUserNI.user_phase_ni.
Print Assumptions processor.KernelUserNI.user_phase_obs_ni.
Print Assumptions KHwNI.goodN_of.
Print Assumptions KHwNI.hw_system_ni.
Require KTwoRun.
Print Assumptions KTwoRun.phase_acts_congr.
Print Assumptions KChain9.ksafeGWA_img.
Print Assumptions KUConImg.UC_img.
')
  printf '%s\n' "$PA_SRC" | BUILT="${BUILT[*]}" python3 -I -c '
import os,re,sys
ok=set(os.environ["BUILT"].split())
mods=lambda s:[x for x in s.split() if re.match(r"^[A-Za-z0-9_.]+$",x)]
for l in sys.stdin:
    l=l.rstrip("\n")
    m=re.match(r"^(Require(?: Import)?)\s+(.*)\.$",l)
    if m:
        k=[x for x in mods(m.group(2)) if "." in x or x in ok or not os.path.exists(x+".v")]
        if k: print(m.group(1)+" "+" ".join(k)+".")
        continue
    m=re.match(r"^Print Assumptions ([A-Za-z0-9_]+)\.",l)
    if m and os.path.exists(m.group(1)+".v") and m.group(1) not in ok: continue
    print(l)
' > pa.v
  eval rocq c $flags pa.v 2>&1 | grep -v "^Warning\|deprecated" | tail -3000
fi
[ ${#FAILED[@]} = 0 ]
