#!/usr/bin/env bash
# J0 : récupère le socle bedrock2 au commit épinglé, le compile avec la toolchain épinglée,
# puis archive la liste des axiomes de end2end_lightbulb.
# À lancer sous WSL, depuis un clone sur l'ext4 (~/risc-v), après `make setup`.
# Variables : JOBS (défaut 6) = parallélisme de make.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# shellcheck source=../env/versions.env
source "$root/env/versions.env"

case "$root" in
  /mnt/*) echo "Refus : $root est sur un disque Windows, les builds Rocq y sont très lents. Clonez sous ~/." >&2; exit 1;;
esac

eval "$(opam env --switch="${OPAM_SWITCH}")"
# `rocq --print-version` n'affiche que « 9.2 » : on compare la version exacte du paquet opam.
have="$(opam var rocq-core:version 2>/dev/null || true)"
[ "$have" = "${ROCQ_VERSION}" ] || {
  echo "rocq-core ${have:-absent} dans le switch, ${ROCQ_VERSION} attendu (env/versions.env)." >&2; exit 1; }

echo "==> Sous-modules"
git -C "$root" submodule update --init deps/bedrock2
git -C "$root/deps/bedrock2" submodule update --init --recursive
got="$(git -C "$root/deps/bedrock2" rev-parse HEAD)"
[ "$got" = "${BEDROCK2_REV}" ] || { echo "bedrock2 sur $got, ${BEDROCK2_REV} attendu." >&2; exit 1; }

echo "==> Kami : réactiver les preuves désactivées (T11 de docs/tcb.md)"
# L'arbre publié de Kami remplace 19 preuves par l'axiome `cheat` (SKIP_PROOF_ON).
# skip_proof.sh -r les réactive ; deux fichiers ne compilent alors plus sous Rocq 9.2 (noms
# d'hypothèses auto-générés), d'où le patch versionné. Ce sont des modifications du working
# tree du sous-module : à ne pas commiter dans Kami, mais le patch est dans patches/kami/.
kami="$root/deps/bedrock2/deps/kami"
# Applique un patch ($2) au sous-module ($1) s'il n'est pas déjà appliqué.
apply_patch() {
  local dir="$1" patch="$2" name; name="$(basename "$2")"
  if git -C "$dir" apply --check "$patch" 2>/dev/null; then
    git -C "$dir" apply "$patch"; echo "patch appliqué : $name"
  elif git -C "$dir" apply --check -R "$patch" 2>/dev/null; then
    echo "patch déjà appliqué : $name"
  else
    echo "Le patch $name ne s'applique pas : sous-module modifié autrement ?" >&2; exit 1
  fi
}

kami="$root/deps/bedrock2/deps/kami"
if grep -rqs "SKIP_PROOF_ON" "$kami/Kami/Ex"; then
  ( cd "$kami" && bash skip_proof.sh -r > /dev/null )
fi
apply_patch "$kami" "$root/patches/kami/0001-reparer-preuves-pour-rocq-9.2.patch"
# 0002 et 0004 portent sur l'imprimeur Bluespec : appliqués par regen-verilog.sh, pas ici.
echo "==> Kami : extension M dans le décodeur-exécuteur (J3a, docs/j3a-extension-m.md)"
apply_patch "$kami" "$root/patches/kami/0003-extension-m-dans-rv32dodoexec.patch"
echo "==> Kami : point d'accroche privilégié dans AbsExec (J3b/A1, docs/j3b-zicsr-traps.md)"
apply_patch "$kami" "$root/patches/kami/0006-point-d-accroche-prive-dans-absexec.patch"
echo "==> Kami : traps matériels (ecall, ebreak, mret, mot nul), instance RV32 du point d'accroche (J3b/A2)"
apply_patch "$kami" "$root/patches/kami/0007-instance-rv32-traps-et-rdold.patch"
echo "==> Kami : fil d'interruption (registre mtip, règle irqSample à Nondet) à tous les niveaux (J3b/A3.2)"
apply_patch "$kami" "$root/patches/kami/0008-fil-d-interruption-mtip-irqsample.patch"
echo "==> Kami : le Nondet booléen de la règle irqSample s'extrait en appel externe irqIn (J3b/A3.2)"
apply_patch "$kami" "$root/patches/kami/0009-extraction-nondet-booleen-irqin.patch"
echo "==> Kami : CSR de protection mémoire pmpcfg0 et pmpaddr0-3 dans l'état privilégié (A4.0)"
apply_patch "$kami" "$root/patches/kami/0010-csr-pmp-pmpcfg0-pmpaddr0-3.patch"
echo "==> Kami : vérification PMP des chargements et rangements, règles de faute à tous les niveaux (A4.2)"
apply_patch "$kami" "$root/patches/kami/0011-pmp-faute-d-acces-chargement-rangement.patch"
echo "==> Kami : PMP du fetch (faute d'accès instruction, cause 1) fusionnée dans memFault et les enveloppes privilégiées (C4b)"
apply_patch "$kami" "$root/patches/kami/0012-pmp-fetch-fautes-instruction.patch"
echo "==> Kami : misa se lit 0x40101100 (MXL = 1, extensions I et M, mode U), écriture sans effet"
apply_patch "$kami" "$root/patches/kami/0013-misa-lecture-0x40101100.patch"
echo "==> Kami : fence et fence.i à champs réservés exécutés ; mtval d'une instruction illégale de 16 bits = ses 16 bits (isa-conf)"
apply_patch "$kami" "$root/patches/kami/0014-fence-champs-reserves-et-mtval-16-bits.patch"
echo "==> Kami : CSR inexistantes en trap (carte de Sail), mtvec.MODE et pmpcfg0 légalisés, mip.MSIP en lecture seule (isa-conf)"
apply_patch "$kami" "$root/patches/kami/0015-csr-existantes-mtvec-pmpcfg-msip.patch"
echo "==> Kami : uret et sfence.vma illégales, comme sret (ni extension N ni mode S ; isa-conf2)"
apply_patch "$kami" "$root/patches/kami/0016-uret-sfence-illegales.patch"
echo "==> Kami : mstatus.TW écrivable, champ MPRV ajouté à l'état (figé à 0 ; isa-conf2, lot B)"
apply_patch "$kami" "$root/patches/kami/0017-mstatus-tw-mprv.patch"
echo "==> Kami : mstatus.MPRV écrivable et effectif sur la PMP des données, remis à 0 par mret vers U (isa-conf2, lot C)"
apply_patch "$kami" "$root/patches/kami/0018-mstatus-mprv-effectif.patch"

echo "==> riscv-coq : CSR de la protection mémoire (pmpcfg0, pmpaddr0 à 3), spécification de base étendue (J3b/A4.0)"
apply_patch "$root/deps/bedrock2/deps/riscv-coq" "$root/patches/riscv-coq/0001-csr-pmp-pmpcfg0-pmpaddr0-3.patch"
echo "==> riscv-coq : fence est un nop, comme fence.i (un seul cœur, sans cache ni réordonnancement)"
apply_patch "$root/deps/bedrock2/deps/riscv-coq" "$root/patches/riscv-coq/0002-fence-nop.patch"
echo "==> riscv-coq : champs réservés de fence et fence.i ignorés ; mtval d'une instruction illégale dans sa longueur (isa-conf)"
apply_patch "$root/deps/bedrock2/deps/riscv-coq" "$root/patches/riscv-coq/0003-fence-champs-reserves-et-mtval-16-bits.patch"
echo "==> riscv-coq : CSR inexistantes en trap (carte de Sail), CSR existantes sans champ lues 0 (isa-conf)"
apply_patch "$root/deps/bedrock2/deps/riscv-coq" "$root/patches/riscv-coq/0004-csr-existantes-carte-de-sail.patch"
echo "==> riscv-coq : sret, uret et sfence.vma illégales dans tous les modes (ni mode S ni extension N ; isa-conf2)"
apply_patch "$root/deps/bedrock2/deps/riscv-coq" "$root/patches/riscv-coq/0005-sret-uret-sfence-illegales.patch"
echo "==> riscv-coq : mret qui ne retourne pas en mode M remet MPRV à 0 (isa-conf2 lot C)"
apply_patch "$root/deps/bedrock2/deps/riscv-coq" "$root/patches/riscv-coq/0006-mret-efface-mprv.patch"

echo "==> bedrock2 : preuves du processeur admises par l'amont (T12 de docs/tcb.md)"
bdir="$root/deps/bedrock2"
apply_patch "$bdir" "$root/patches/bedrock2/0001-demontrer-lemmes-processeur-admis.patch"
echo "==> bedrock2 : le processeur raffine désormais RV32IM (J3a)"
apply_patch "$bdir" "$root/patches/bedrock2/0002-extension-m-iset-rv32im.patch"
echo "==> bedrock2 : le pont riscv-coq déroule le point d'accroche privilégié (J3b/A1)"
apply_patch "$bdir" "$root/patches/bedrock2/0003-pont-riscv-coq-point-d-accroche-prive.patch"
echo "==> bedrock2 : la relation de T-user porte l invariant du registre privilégié (J3b/A3.1)"
apply_patch "$bdir" "$root/patches/bedrock2/0004-relation-de-t-user-invariant-de-priv.patch"
echo "==> bedrock2 : le pont connaît la règle irqSample (J3b/A3.2)"
apply_patch "$bdir" "$root/patches/bedrock2/0005-fil-d-interruption-irqsample-dans-le-pont.patch"
echo "==> bedrock2 : règles de faute PMP dans le pont, PMP éteinte à l'état initial (A4.2)"
apply_patch "$bdir" "$root/patches/bedrock2/0006-pmp-regles-de-faute-dans-le-pont.patch"
echo "==> bedrock2 : PMP du fetch dans le pont T-user (invariant fetch_ok_w, C4b)"
apply_patch "$bdir" "$root/patches/bedrock2/0007-pmp-fetch-pont-t-user.patch"
echo "==> bedrock2 : RAM du système conforme à Kami pour les écritures partielles non alignées (T13)"
apply_patch "$bdir" "$root/patches/bedrock2/0008-ram-systeme-ecritures-partielles-non-alignees.patch"
echo "==> bedrock2 : fence n'écrit pas rd (x0 côté Kami), le cas fence/CSR de T-user s'en sert (isa-conf)"
apply_patch "$bdir" "$root/patches/bedrock2/0009-isa-conf-fence-sans-rd-dans-t-user.patch"
echo "==> bedrock2 : RAM du système de 64 Kio, LGSZW = 14 (jalon 6b, décision D1)"
apply_patch "$bdir" "$root/patches/bedrock2/0010-ram-systeme-lgszw-14.patch"
echo "==> bedrock2 : instrMemSizeLg + 2 <= memSizeLg (Hkmem1 affaiblie, memoire d instructions = memoire, jalon 6b)"
apply_patch "$bdir" "$root/patches/bedrock2/0011-hkmem1-large-instr-mem-egale-memoire.patch"
echo "==> bedrock2 : plateforme privilégiée, spécification des traps et recollement T-priv (J3b/A2, proofs/priv)"
bash "$root/scripts/mk-priv-bridge.sh" "$root"

mkdir -p "$root/tmp"
echo "==> make bedrock2 (journal : tmp/j0-build.log)"
( cd "$root/deps/bedrock2" && TIMED=1 make -j"${JOBS:-6}" -k ) 2>&1 | tee "$root/tmp/j0-build.log"

echo "==> Print Assumptions end2end_lightbulb"
cd "$root/deps/bedrock2/end2end"
printf 'Require Import end2end.End2EndLightbulb.\nPrint Assumptions end2end_lightbulb.\n' > "$root/tmp/Assumptions.v"
# shellcheck disable=SC2046
rocq c $(tr '\n' ' ' < _CoqProject) "$root/tmp/Assumptions.v" | tee "$root/tmp/assumptions-lightbulb.txt"
echo "Sortie dans tmp/assumptions-lightbulb.txt : à recopier dans docs/tcb.md (section « Axiomes Rocq »)."

echo "==> Print Assumptions T-priv sur les exécutions depuis la mise sous tension (p4mm_priv_sound)"
printf 'Require processor.KamiPrivEnd.\nPrint Assumptions processor.KamiPrivEnd.prelated_init.\nPrint Assumptions processor.KamiPrivEnd.p4mm_priv_sound.\n' > "$root/tmp/AssumptionsPriv.v"
# shellcheck disable=SC2046
rocq c $(tr '\n' ' ' < _CoqProject) "$root/tmp/AssumptionsPriv.v" | tee "$root/tmp/assumptions-priv.txt"
