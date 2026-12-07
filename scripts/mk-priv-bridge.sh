#!/usr/bin/env bash
# J3b/A2.1 : insère le recollement T-priv dans KamiRiscvStep.v (sous-module bedrock2) après les patchs.
#   - en-tête : imports de processor.DecodeValid, processor.PrivPlatform, processor.CsrSpec et processor.Transfer ;
#   - avant « Section Equiv. » : proofs/priv/KamiCsr.v (décodage, correction matérielle, échec de
#     la plateforme de base sur les mots privilégiés) ;
#   - avant le dernier « End Equiv. » : proofs/priv/KamiUserPriv.v (invariant de T-user : kamiStep_sound_q)
#     puis proofs/priv/KamiPrivGlue.v (kamiStep_priv_sound).
# Copie (cp -u : seulement si la source est plus récente, pour ne pas toucher les .vo à jour) aussi DecodeValid.v, PrivPlatform.v, CsrSpec.v, Transfer.v et PmpSpec.v (A4.2) dans processor/src/processor (le Makefile de
# bedrock2 y prend tous les .v). Idempotent : sort sans rien faire si le recollement est déjà inséré.
# Les modifications du pont T-user lui-même (préface sur m_isP des lemmes execNm/execNmZ) sont dans
# le patch patches/bedrock2/0003 ; elles ne compilent qu'une fois ce recollement inséré.
# Usage : scripts/mk-priv-bridge.sh [racine du dépôt]   (défaut : le dépôt de ce script)
set -euo pipefail
root="${1:-$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)}"
src="$root/proofs/priv"
dir="$root/deps/bedrock2/processor/src/processor"
f="$dir/KamiRiscvStep.v"

cp -u "$src/DecodeValid.v" "$src/PrivPlatform.v" "$src/CsrSpec.v" "$src/Transfer.v" "$src/PmpSpec.v" "$src/KernelModel.v" "$src/KernelCsr.v" "$src/KernelStep.v" "$src/KernelRuns.v" "$src/KernelProg.v" "$src/KernelMem.v" "$src/KernelTrip.v" "$src/KernelSaves.v" "$src/KernelEntry.v" "$src/KernelLoads.v" "$src/KernelExit.v" "$src/KernelRT.v" "$src/KernelRoundtrip.v" "$src/KernelTramp.v" "$src/KernelForget.v" "$src/KernelUser.v" "$src/KernelConf.v" "$src/KernelConf2.v" "$src/KernelPhase.v" "$src/KernelProt.v" "$src/KernelRT2.v" "$src/KernelBoot.v" "$src/KernelProgs.v" "$src/KernelUT.v" "$src/KernelUProd.v" "$src/KernelUCons.v" "$src/KernelUIdle.v" "$src/KernelUIdleN.v" "$src/KernelUSys.v" "$src/KernelCount.v" "$src/KernelHwSim.v" "$src/KernelBootN.v" "$src/KernelDom.v" "$src/KamiHwSim.v" "$src/KamiHwLoaded.v" "$src/KernelAnd.v" "$src/KernelUTN.v" "$src/KernelUProdN.v" "$src/KernelUConsN.v" "$src/KernelUSysN.v" "$src/KernelMT.v" "$src/KernelMT2.v" "$src/KernelMTN.v" "$src/KernelSnipN.v" "$src/KernelMT2N.v" "$src/KernelEmbedN.v" "$src/KernelEmbedS.v" "$src/KernelCountRun.v" "$src/KernelCountGate.v" "$src/KernelFrame.v" "$src/KernelGateImg.v" "$src/KernelPmpProc.v" "$src/KernelPmpSnip.v" "$src/KernelBootRT.v" "$src/KamiPrivEnd.v" "$src/KernelUSysR.v" "$src/KernelAbi.v" "$src/KernelXLe.v" "$src/KernelIrq.v" "$src/KernelIrqRun.v" "$src/KernelUnch.v" "$src/KamiProgress.v" "$src/KamiPipeRel.v" "$src/KamiPipeRelA.v" "$src/KamiPipeRelB.v" "$src/KamiPipeRelC.v" "$src/KamiPipeRelD.v" "$src/KamiPipeStep.v" "$src/KamiPipeInvC.v" "$src/KamiPipeInv.v" "$src/KamiPipeProg.v" "$src/KamiHwProg.v" "$src/SpecExec.v" "$src/KernelUserNI.v" "$src/KernelMie.v" "$src/KernelMieRun.v" "$src/KernelUserCsr.v" "$dir/"
if grep -q "KamiCsr (inséré)" "$f"; then echo "recollement T-priv déjà inséré"; exit 0; fi

n_csr=$(grep -n "début de l.insertion dans KamiRiscvStep" "$src/KamiCsr.v" | cut -d: -f1)
n_req=$(grep -n "^Require Import processor.Consistency\." "$f" | head -1 | cut -d: -f1)
n_sec=$(grep -n "^Section Equiv\." "$f" | head -1 | cut -d: -f1)
n_end=$(grep -n "^End Equiv\." "$f" | tail -1 | cut -d: -f1)
[ -n "$n_req" ] && [ -n "$n_sec" ] && [ -n "$n_end" ] || { echo "points d'insertion introuvables" >&2; exit 1; }

tmp="$f.new"
{
  sed -n "1,${n_req}p" "$f"
  echo "Require Import processor.DecodeValid processor.PrivPlatform processor.CsrSpec processor.Transfer processor.PmpSpec."
  echo "Require Kami.Notations Kami.Lib.VectorFacts."
  sed -n "$((n_req + 1)),$((n_sec - 1))p" "$f"
  echo "(* ===== KamiCsr (inséré) : proofs/priv/KamiCsr.v ===== *)"
  tail -n +"$n_csr" "$src/KamiCsr.v"
  echo "(* ===== fin KamiCsr ===== *)"
  sed -n "${n_sec},$((n_end - 1))p" "$f"
  echo "(* ===== KamiUserPriv (inséré) : proofs/priv/KamiUserPriv.v ===== *)"
  cat "$src/KamiUserPriv.v"
  echo "(* ===== fin KamiUserPriv ===== *)"
  echo "(* ===== T-priv (inséré) : proofs/priv/KamiPrivGlue.v ===== *)"
  cat "$src/KamiPrivGlue.v"
  echo "(* ===== fin T-priv ===== *)"
  sed -n "${n_end},\$p" "$f"
} > "$tmp"
mv "$tmp" "$f"
echo "recollement T-priv inséré dans $f"
