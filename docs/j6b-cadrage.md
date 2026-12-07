# Jalon 6b (matériel 64 Kio) — revue de conception (2026-12-07)

**Français** · [English](j6b-cadrage.en.md)

Base : `irq-phase2` (d7f3212), famille Q (`KHwInvI`, `KHwMie`, `KHwOutQ`, `KStepIG`) ; la famille IrqOff est écartée. Décision D1 : `LGSZW = IADDR = 14`, instances Kami `12 15` → `14 16`. Revue par `grep`, rien compilé.

## 1. Constats qui corrigent le plan du jalon 6a
- **Le « xaddrs » est une fenêtre matérielle, pas une liste de preuve.** `KamiPrivEnd.m_reset` donne `kamiXAddrs instrMemSizeLg` = octets `[0, 16384)` ; `KHw.xs_img2_kami` (l. 90-99) montre `xs_img2 ⊆ kamiXAddrs 12` avec `E : instrMemSize 12 = 16384` et la borne `x < 12412`. `xs_img2` (`KReset` l. 127 : `rangeW 0 88 ++ xs_img`) ne contient que le code du noyau (< 0x3100). Avec la fenêtre `[0, 0x10000)`, une écriture de l'étage 0 ou du mode U dans `0x4000–0x7FFF` retire des adresses de la fenêtre réelle, mais aucune de `xs_img2` : `XLeM` (`KernelXLe` l. 126, monotonie `XLe`) et les invariants « octets exécutables inchangés » (`HInv` de `KHw`, `hinv_reset` l. 107) ne s'en aperçoivent pas. **Le point de lecture n° 1 se ferme sans preuve nouvelle** ; seul le littéral `16384` de `xs_img2_kami` devient `65536`.
- **L'`mret` n'est plus à `0x58`.** Dans `irq-phase2`, `boot.s` finit par `j boot_irq` (`jal x0, 132` au mot 21, `0x54`) vers le bloc `0xD8` : `addi t0,x0,0x80 ; csrw mie ; csrw mstatus,x0 ; mret` (`KernelBoot.boot_stub`, 4 mots, `0xD8–0xE4`). `boot_prog` = 21 mots + `jal` = 22 (`XAt … 22`), `boot_correct` = `Trip 26` (22 + 4). Le raccord de D2 est donc : `boot_stub` → `boot_stub'` = 3 mots + `jal x0, boot0` à `0xE4` ; `boot0` se termine par le `mret` d'origine. Le « 23 mots → 22 + saut » du brief est sans objet ; il y a un mot de remplacement, à `0xE4`.

## 2. Points du 6b : fichiers, lemmes, invariants, estimation
| # | Point | Fichiers et lemmes (grep) | Tient sur le reset et les chemins connus ? | Sessions |
|---|---|---|---|---|
| A | Matériel `LGSZW = IADDR = 14` | `scripts/regen-verilog.sh` (`IADDR`, l. 24, 35, 59 ; défaut 10) ; `system.v` (`LGSZW`) ; `lab`, `scripts/demo.sh`, `ram-bram-check.sh` | Paramétrique (preuve de 3 ≤ IADDR ≤ 30) ; sans Rocq | 0,5 |
| B | T6 / SymbiYosys | `verif/formal/system.sby` l. 49 (`ram_prove13` → `ram_prove14`), `system_props.v` l. 23-24 (fenêtre `< 1 << (LGSZW+2)`), `top_compose.v` l. 7 (`f_is_ram < 0x8000` → `0x10000`), `t6.sby`, `t6_link_props.v`, `formal-t6.sh`/`.py` (cas 2^16) ; CI `verif-legere.yml` | Constantes seules ; regénérer `verif/formal/gen` | 1 |
| C | Instances Kami `14 16` | `KHw`, `KHwL`, `KHwIso`, `KHwOut`, `KHwOutQ`, `KStepIE/IF/IG/IGF`, `KServed`, `KHwProg`, `KHwCycles`, `KHwSys`, `KHwNI`, `KHwLive`, `KHwMem`, `KSpecRun` (`12 15` : 3 occurrences par fichier ; `KamiCsr`/`KamiPrivGlue`/`DecodeValid` ne sont que `bitSlice w 12 15`, à ne pas toucher) | Substitution mécanique ; `Hi1/Hi2/Hm*` à re-instancier (`Hi1Q`, `Hm3Q` de la famille Q) | 1 |
| D | Image 64 Kio | `KHwMem` (`img_vec 15`, `eval_img_vec`, `get_riscvMemInit_img`), `KImageWords` (8192 mots → 16384, régénéré par `hex-to-coq.py`), `KImageHex/Hex2/Ex/Stat/Boot` (`Rimg`, `E_Rimg` : `Ur 16384 32768` ; `xs_img_lt` l. 364 : `< 32768`) ; `KReset` l. 129 | `R_img` doit couvrir `[0x4000, 0x10000)` : octets non nuls au-dessus de `0x8000` (étage 0, `verify`, blob) ⇒ `Rimg` n'est plus un `repeat 0`. `DynBoot` quantifie sur `R` quelconque, mais `UHi` (`RamMapped`) et `Ex` demandent la présence des octets. Piège : `vm_compute` ne doit laisser aucune liste de 65 536 éléments dans un but (comparaison par booléen récursif terminal) | 2-3 |
| E | `boot_correct` + saut | `KernelBoot` (`boot_stub`, `boot_words`, `boot_core`, `boot_correct` l. 262 : `Trip 26`), `KernelBootRT`, `KReset` (`img_XAt_stub`, `boot_RT` l. 215), `sw/boot/boot.s`, `scripts/check-boot.sh`, `KImageBoot` | `boot_stub'` a 4 mots comme `boot_stub` : même `Trip` (la fin passe de `mret` à `jal` + corps de `boot0` ; le `mret` final vient de `boot0`). `XAt xa 0xE4 …` couvert par la fenêtre. Composition au `mret` : jalon 7 | 1-2 |
| F | Famille Q | `KHwMie` l. 106, 116, 127 (`32768`, borne d'adresse de la RAM), `KHwInvI`, `KStepIG` l. 517 (« sans octet au-dessus de `0x8000` » : **fausse** avec 64 Kio), `KHwOutQ` | `UHi`/`HiNone`/`MemHi` (`KMemHi`, `KHiNone`) disent « aucun octet au-dessus » : à rouvrir ; l'ensemble `[0x8000,0x10000)` devient de la RAM présente (D1) | 2-3 |
| G | Clone neuf, `tcb.md`/`tcb-journal.md` FR+EN | `scripts/kernel-build.sh` (incrémental), `irq-neuf-r.sh` | Heures ; un script en arrière-plan | 1 |

Total : **8-11 sessions** (le plan du jalon 6a disait 6-9 jours).

## 3. Ordre d'attaque
1. **E** (raccord du stub, ne dépend pas de la taille) puis **A + B** (Verilog et T6, mécaniques, vérifiables seuls).
2. **C** (instances) en un seul commit, puis **D** (image) : c'est le chemin critique ; régénérer `KImageWords` depuis un `program*.hex` de 64 Kio dont la moitié haute est celle de 6a.
3. **F** : relire `UHi`/`HiNone`/`MemHi` avant tout invariant nouveau ; `HInvQO` est quantifié sur `R`, donc seule la borne `32768` bloque.
4. **G** : clone neuf complet, documentation.

## 4. Risque principal
`Rimg` (zéros) devient l'image réelle de la moitié haute : sa décomposition en `Fk * R` doit rester abstraite en `R` ; ne pas introduire de `repeat` de 32 768 octets non nuls. Si la preuve d'`Ex` échoue, repli : `R_img` en séparation de trois blocs (`0x4000–0x8000` zéros, `0x8000–0x10000` abstrait).
