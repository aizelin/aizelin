# Fusion irq-phase2 → main : revue de conception et état

**Français** · [English](merge-irq-main.en.md)

Branche `mergetest` (worktree `RISC-V-mergetest`), partie de `main` b0162fa ; fusionne `irq-phase2` 3253285 (merge-base 1871ba6b0a).
`main` n'est modifié qu'après vérification en clone neuf (voir « Condition de fusion dans main »).

## 1. L'image : les deux lignées sont indépendantes

Différences de `KImageWords` par rapport au merge-base (adresses d'octets) :

| Lignée | Zones modifiées |
|---|---|
| main (relais N=3) | 0xA54–0xA64 (tables d'endpoints : TSRC = [0, 2], TDST = [2, 1]), 0x1C00–0x1C24 (idle de 5 instructions → relais de 10), 0x3028 (consommateur : `li a0, 1`) |
| irq-phase2 | 0x54, 0xD8–0xE4 (amorce : `boot_irq`), 0x270, 0x5D0–0x738 (noyau), et 8192 mots ajoutés au-dessus de 0x8000 (image de 64 Kio, jalon 6b) |

Aucun recouvrement : l'image fusionnée est l'image d'irq-phase2 (16384 mots) avec les 13 mots de main reportés (génération mécanique, `hex-to-coq.py --check` vert ; empreintes des quatre voies dans l'en-tête de `KImageWords.v`).
Décision consignée dans `DECISIONS-AUTONOMES.md`. Constantes dérivées reportées à la main :
- `KImageStat` : tables `[0; 2]`, `[2; 1]` (main) et taille de noyau 860 (irq) ;
- `KImageEx`, `KHwIrq`, `KHwMie` : plage exécutable du relais 7168–7208 (main) avec les plages du noyau d'irq (96–232, 256–632, 640–1852) ;
- fichiers propres à irq qui bornent la zone idle à 0x1C14 : `KFootFine`, `KFrameL4c`, `KXProg`, `KUtRelC` (0x1C14 → 0x1C28), `KProgBytes` et `KXProg` (longueur 5 → 10), tables de `KFootFine`.

## 2. Le point dur : la famille Q d'irq suppose l'ancien idle

Le processus 2 de main est un relais (reçoit sur l'endpoint 0, renvoie sur l'endpoint 1 ; points de reprise 0x1C0C/0x1C10/0x1C20/0x1C24, `KernelUIdle` : `RelRecvRp`, `RelAfter`). La famille Q d'irq-phase2 (`KOutP`, `KOutQ`, `KOutQI`, `KOutQI2`, `KOutQI3`, `KOutQJ`–`KOutQW`, `KUConProlQ`, `KUConProlQI`, `KHwOutQ`, `KNodeInv`…, environ 5 000 lignes) a été écrite pour un idle qui ne fait que céder la main : points de reprise 0x1C08 et 0x1C10, `q0of qs = []`, `IdleRp`. Avec le relais, ces invariants sont faux (la file 0 n'est plus vide ; il y a une file 1).
De l'autre côté, `KOut` de main (réécrite : mesure `mu` à 12 valeurs, `q1of`, agrégats `decode_send_r`/`agree_recv_r`) donne la sortie du relais mais sur l'ancienne famille `KHw*`, que les interruptions d'irq-phase2 cassent (EXCLUDE de `scripts/kernel-build.sh`, 19 fichiers).

Conséquence : après fusion textuelle, ni l'ancienne chaîne de sortie (cassée par les interruptions) ni la famille Q (cassée par le relais) ne démontre la sortie de l'image fusionnée. Fusionner dans `main` avant ce portage ferait perdre à `main` son théorème de sortie de bout en bout : c'est la condition bloquante.

## 3. Plan de portage (famille Q → relais)

1. Base : image fusionnée (fait), `KTwoRun`/`KOut`/`KChain8` de main avec les hypothèses `is_irq` d'irq (fait pour `KTwoRun`).
2. Reprendre `KOutQ`/`KOutQI` (état `Rch` : adresses du processus 2, file 0 non vide possible, file 1) sur le modèle de `KOut` de main (`mu`, `q1of`).
3. Réécrire les invariants de `KOutP`, `KOutQT`, `KOutQW`, `KUConProlQI` pour les trois points de reprise du relais.
4. `KHwOutQ` : même sortie, relais compris ; `T8ConsMsgAll` (main, Auto à 11 états) comme forme de `H_output_live` (à décider à ce moment).
5. Clone neuf complet puis fast-forward de `main` et mise à jour de `docs/tcb*.md`.

## 4. T8

Les adaptations d'irq-phase2 aux fichiers T8 sont mécaniques : `Require KTrapIrq`, `boot_head` → `boot_regs`, `KHwOut` → `KHwOutCore`. Elles sont reportées sur les fichiers de main (y compris ceux que main a ajoutés : `T8KernelQK`, `T8ConsRoundK`, `T8ConsMsgOut`…). `T8ConsEmpty` reste supprimé (main). Les autres adaptations d'irq (`irq_of_entry`, `ctxs_k_trap_of`) sont dans les fichiers auto-fusionnés ; à valider par le rejeu `scripts/t8-validate.sh`.

## 5. État et relance

Voir `docs/merge-irq-main-etat.md` pour la liste des fichiers résolus, des échecs du dernier build et la commande de relance (`outils/merge-build.sh`).
