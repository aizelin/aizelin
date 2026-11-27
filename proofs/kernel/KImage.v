(** * J6 : mots machine des morceaux de l'image système qui viennent de Coq.

    Ce fichier ne démontre rien : il écrit (via [Redirect]) les mots 32 bits encodés par l'encodeur de
    riscv-coq des quatre morceaux de code de confiance prouvée :
    - [entry.txt]  : [entry_prog] (le stub [trap_entry], prouvé par [trap_entry_correct]) ;
    - [exit.txt]   : [exit_prog_a0] (le stub [trap_exit], prouvé par [trap_exit_a0_correct]) ;
    - [tramp.txt]  : le tremplin d'arguments (huit [lw] depuis la pile du noyau, puis un saut) ;
    - [kernel.txt] : [instrs_kernel], le noyau compilé par le compilateur vérifié de bedrock2 ;
    - [snip.txt]   : les routines de réglage PMP des deux processus ([KernelPmpSnip], C4c).
    Les constantes de disposition doivent coïncider avec [scripts/mk-image.py] (qui le vérifie). *)

From Stdlib Require Import ZArith List.
Import ListNotations.
Require Import riscv.Spec.Decode riscv.Utility.Encode.
Require Import processor.KernelEntry processor.KernelExit processor.KernelPmpProc processor.KernelPmpSnip.
Require Import KCompile.

Open Scope Z_scope.

Definition ENTRY : Z := 256.      (* 0x100 : mtvec *)
Definition TRAMP : Z := 592.      (* 0x250 *)
Definition KBASE : Z := 640.      (* 0x280 : p_funcs du noyau compilé *)

Definition entry_words : list Z :=
  List.map encode (entry_prog (TRAMP - (ENTRY + 4 * 41))).

Definition exit_words : list Z := List.map encode exit_prog_a0.

(** Tremplin : les huit arguments de [kernel_trap] sont rangés au sommet de la pile du noyau
    ([sp] = pile du noyau juste après [trap_entry]) ; on les charge dans a0..a7 puis on saute au
    noyau en gardant [ra] (qui pointe sur [exit_prog_a0]) ; entre les deux, [csrw mie, zero] désarme le minuteur
    (interruptions, option (a), tir unique). *)
Definition tramp_prog : list Instruction :=
  List.map (fun i => IInstruction (Lw (10 + Z.of_nat i) 2 (4 * Z.of_nat i))) (List.seq 0 8)
  ++ [CSRInstruction (Csrrw 0 0 772); IInstruction (Jal 0 ((KBASE + f_rel_pos_kernel) - (TRAMP + 4 * 9)))].

Definition tramp_words : list Z := List.map encode tramp_prog.
Definition kernel_words : list Z := List.map encode instrs_kernel.

Redirect "entry.txt" Compute entry_words.
Redirect "exit.txt" Compute exit_words.
Redirect "tramp.txt" Compute tramp_words.
Redirect "kernel.txt" Compute kernel_words.
(** C4c : les deux routines de réglage PMP (producteur à 0x60, consommateur à 0x9C). *)
Definition snip_words : list Z := List.map encode (snip_prog cfgP0) ++ List.map encode (snip_prog cfgP1).
Redirect "snip.txt" Compute snip_words.
Redirect "consts.txt" Compute (ENTRY, TRAMP, KBASE, f_rel_pos_kernel,
  List.length entry_words, List.length exit_words, List.length tramp_words, List.length kernel_words).

(** Données initiales du noyau (modèle de [dynboot_img] / [Fk_img]) : [scripts/check-image.sh] les compare
    aux octets de [program0..3.hex]. *)
Require Import riscv.Utility.Words32Naive riscv.Utility.Utility.
Require Import KImageStat KImageBoot KImageEx.
Local Notation word := (bits 32).
Definition data_w (l : list word) : list Z := List.map Zmod.unsigned l.
Redirect "ctxs.txt" Compute data_w ctxs_img.
Redirect "args.txt" Compute data_w args_img.
Redirect "tabs.txt" Compute (data_w [Wd 0; Wd 1], data_w [Wd 0; Wd 1], data_w [Wd 1; Wd 0]).
Redirect "cur.txt" Compute (data_w [Wd 0; Wd 2]).
