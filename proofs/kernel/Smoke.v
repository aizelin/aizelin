(** * vacuity-guard : tests de non-vacuité sur l'image réelle et l'état de reset réel.
    Nouveau fichier, aucun fichier existant modifié.  Il se compile avec ses seules dépendances (modules de [KHwOutQ] déjà
    construits) : [scripts/vacuity-mutants.py] le recompile avec une mutation par ligne marquée [(* MUT:nom *)] et attend un échec.
    Ce qui est instancié ici, ce qui ne l'est pas : [docs/vacuity-guard.md]. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
Require Import KImageWords KReset KImageHex KImageHex2 KStepIE KHwMem KHwMie KHwInvI KImageStat KChain8
  processor.KamiPrivEnd processor.KamiRiscv processor.CsrSpec processor.KernelTrip processor.KernelMie processor.PrivPlatform.
Require Import riscv.Spec.Machine riscv.Platform.MetricRiscvMachine.
Require Import KHwOutQ.
Open Scope Z_scope.

(** ** A. L'image (mots de [KImageWords], transcrits des .hex par [hex-to-coq.py]) : instructions attendues aux adresses clés.
    Calcul sur la liste de mots seulement (jamais la carte de 32 768 octets). *)
Definition wat (a : Z) : Z := nth (Z.to_nat (a / 4)) img_words (-1).

Example smoke_img_len : Z.of_nat (length img_words) = 16384 := ltac:(vm_compute; reflexivity).
(* boot.s, adresse 0 : addi sp, zero, 0x100 *)
Example smoke_img_boot : wat 0 = 268436115 := ltac:(vm_compute; reflexivity). (* MUT:image-mot-boot *)
(* tremplin (0x250..0x278), mot de 0x270 *)
Example smoke_img_tramp : wat 0x270 = 809504883 := ltac:(vm_compute; reflexivity). (* MUT:image-mot-tremplin *)
(* producteur : le trap du premier envoi est un ecall à 0x2074 (site de [ProlIrqU], hypothèse [H_prol_irqoff]) *)
Example smoke_img_ecall : wat 0x2074 = 115 := ltac:(vm_compute; reflexivity). (* MUT:image-ecall-prologue *)

(** ** B. L'état de reset de Kami ([h_reset]) : interruptions éteintes, aucun CSR armé. *)
Example smoke_reset_mie : h_mie h_reset = 0 := eq_refl. (* MUT:reset-mie *)
Example smoke_reset_mtie : h_mtie h_reset = 0 := eq_refl.
Example smoke_reset_pmp : h_pmpcfg0 h_reset = 0 /\ h_pmpaddr0 h_reset = 0 := conj eq_refl eq_refl.

(** ** C. Les prémisses de [sysinvQO_reset]/[hinvQO_reset] hors [H_prol_irqoff], instanciées sur le vrai reset. *)
Theorem smoke_reset_premises :
  @hw_okM 32 h_reset /\ MieR (of_hw h_reset) Machine /\
  compiler.regs_initialized.regs_initialized (@riscvRegsInit KCompile.localsL32) /\
  List.incl xs_img2 (Consistency.kamiXAddrs 14) (* MUT:xaddrs-taille *) /\
  riscvMemInit 16 img_vec = img_mem.
Proof.
  refine (conj (conj hw_ok_reset eq_refl) (conj mie_reset (conj regs_init_kami (conj xs_img2_kami riscvMemInit_img)))).
Qed.

(** ** D. La conclusion de [hw_system_Q_out] au reset réel : [HInvQO] de l'état de reset, sous la seule [H_prol_irqoff].
    Si cette hypothèse était fausse, le théorème serait vide : on ne peut pas l'instancier ici (voir la doc). *)
Definition smoke_kreset := @s_reset KCompile.localsL32 KCompile.mem32 14 16 img_vec.

Theorem smoke_hinvQO_reset (HP : H_prol_irqoff) : HInvQO smoke_kreset.
Proof. exact (hinvQO_reset HP). Qed.

(** Le reset est en mode M, pc 0 : état que décrit la preuve. *)
Example smoke_reset_pc : RiscvMachine.getPc (getMachine (mpbase smoke_kreset)) = Wd 0 := eq_refl.
Example smoke_reset_mode : mpmode smoke_kreset = Machine := eq_refl.

Print Assumptions smoke_reset_premises.
Print Assumptions smoke_hinvQO_reset.
