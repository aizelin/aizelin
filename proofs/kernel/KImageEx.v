(** * J8 / A2 : la mémoire d'amorçage de l'image réelle existe (non-vacuité de [DynBoot], [UHi]).

    On assemble, pièce par pièce (voir [KExist.v]), une mémoire qui satisfait [Fk imgP … * R] avec les adresses de
    [scripts/mk-image.py] : code du noyau, pile, arguments, code d'entrée / tremplin / sortie, code des programmes
    utilisateur, structures de données de l'ordonnanceur ; [R] est la RAM utilisateur [0x4000, 0x10000). *)

Require Import Coq.Lists.List.
Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Require Import compiler.ExprImp compiler.NameGen compiler.Pipeline.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import compiler.util.Common.
Require Import riscv.Platform.MinimalLogging bedrock2.MetricLogging riscv.Platform.MetricMinimal.
Require Import riscv.Utility.Utility riscv.Utility.Encode coqutil.Map.SortedList coqutil.Tactics.fwd.
Require Import compiler.MemoryLayout compiler.StringNameGen riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.MetricRiscvMachine riscv.Spec.LeakageOfInstr.
Require Import compiler.MMIO bedrock2.FE310CSemantics coqutil.Map.SortedListZ.
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7.
Require Import processor.KernelBoot.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelExit processor.KernelRoundtrip processor.KernelForget processor.KernelTramp
  processor.KernelUser processor.KernelConf processor.KernelConf2 processor.KernelPhase processor.Transfer processor.KernelProt.
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import KImageLayout KImageStat KChain8.
Require Import KChain8 KImageStat KImageBoot KLayout KExist KImageMem.
Require Import processor.KernelPmpProc processor.KernelPmpSnip.

Open Scope Z_scope.
Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

Lemma unsigned_Wd' n : 0 <= n -> n < 4294967296 -> Zmod.unsigned (Wd n) = n.
Proof. intros H0 H1. apply unsigned_Wd. pose proof M32. lia. Qed.

Lemma ex_prog_at a (prog : list Instruction) :
  (forall i, In i prog -> verify i RV32IM) -> a mod 4 = 0 -> 0 <= a -> a + 4 * Z.of_nat (length prog) < 4294967296 ->
  Ex (Ur a (a + 4 * Z.of_nat (length prog))) (compiler.SeparationLogic.program RV32IM (Wd a) prog).
Proof.
  intros Hv Hm H0 H1.
  assert (Hu : Zmod.unsigned (Wd a) = a) by (apply unsigned_Wd'; lia).
  pose proof (Ex_program RV32IM (Wd a) prog Hv ltac:(rewrite Hu; exact Hm) ltac:(rewrite Hu; exact H1)) as E.
  rewrite Hu in E. exact E.
Qed.

Lemma ex_scalars_at a (xs : list word) :
  0 <= a -> a + 4 * Z.of_nat (length xs) < 4294967296 ->
  Ex (Ur a (a + 4 * Z.of_nat (length xs))) (array scalar32 (bits.of_Z 32 4) (Wd a) xs).
Proof.
  intros H0 H1. assert (Hu : Zmod.unsigned (Wd a) = a) by (apply unsigned_Wd'; lia).
  pose proof (Ex_scalars xs (Wd a) ltac:(rewrite Hu; exact H1)) as E. rewrite Hu in E. exact E.
Qed.

Lemma ex_bytes_at a (l : list byte) :
  0 <= a -> a + Z.of_nat (length l) < 4294967296 ->
  Ex (Ur a (a + Z.of_nat (length l))) (compiler.LowerPipeline.ptsto_bytes (Wd a) l).
Proof.
  intros H0 H1. assert (Hu : Zmod.unsigned (Wd a) = a) by (apply unsigned_Wd'; lia).
  pose proof (Ex_ptsto_bytes (Wd a) l ltac:(rewrite Hu; exact H1)) as E. rewrite Hu in E. exact E.
Qed.

Ltac dj := unfold Ur; intros ?x ?H1 ?H2;
  repeat match goal with H : _ \/ _ |- _ => destruct H end;
  repeat match goal with H : False |- _ => destruct H end;
  lia.

Lemma Ur_Rg a n x : Ur (Zmod.unsigned a) (Zmod.unsigned a + n) x -> Rg a n x.
Proof.
  intros [H1 H2]. exists (Zmod.unsigned x - Zmod.unsigned a). split; [lia|].
  rewrite <- (Zmod.of_Z_unsigned x) at 1. f_equal.
  (* x = a + (x - a) *)
  rewrite Zmod.of_Z_sub, Zmod.of_Z_unsigned, Zmod.of_Z_unsigned. ring.
Qed.

Lemma Ex_queues cap (qs : list (list word * list word)) qbase :
  (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = cap)%nat) ->
  4 * (Z.of_nat cap + 1) < 4294967296 ->
  Zmod.unsigned qbase + 4 * (Z.of_nat cap + 1) * Z.of_nat (length qs) < 4294967296 ->
  Ex (Ur (Zmod.unsigned qbase) (Zmod.unsigned qbase + 4 * (Z.of_nat cap + 1) * Z.of_nat (length qs)))
     (array q_el (bits.of_Z 32 (4 * (Z.of_nat cap + 1))) qbase qs).
Proof.
  intros Hq Hsz Hb. pose proof M32.
  refine (Ex_array (fun _ => True) (fun uf => (length (fst uf) + length (snd uf) = cap)%nat) q_el _ (4 * (Z.of_nat cap + 1))
            _ ltac:(lia) (fun _ _ _ => I) _ qs qbase I Hq Hb).
  - apply bits.unsigned_of_Z_small. lia.
  - intros a uf _ Hok Hab. unfold q_el.
    assert (Hlen : Z.of_nat (length (fst uf) + length (snd uf)) = Z.of_nat cap) by (rewrite Hok; reflexivity).
    pose proof (Ex_queue a (fst uf) (snd uf) ltac:(rewrite Hlen; lia)) as E.
    rewrite Hlen in E.
    eapply Ex_mono; [|apply E].
    intros y Hy. apply Ur_Rg. exact Hy.
Qed.

Definition qs_img : list (list word * list word) := [([], List.repeat (Wd 0) 4); ([], List.repeat (Wd 0) 4)].
(* le bloc {cur, np} du noyau : np = 3 *)
Definition args_img : list word := args8 (Wd 0x800) (Wd 0x840) (Wd 0xA00) (Wd 0xA40) (Wd 0xA50) (Wd 0xA60) (N2W 2) (N2W 4).

Lemma E_kprog : Ex (Ur 640 1852) (compiler.SeparationLogic.program RV32IM (Wd 640) instrs_kernel).
Proof.
  pose proof (ex_prog_at 640 instrs_kernel instrs_kernel_valid ltac:(reflexivity) ltac:(lia) ltac:(rewrite len_k; lia)) as E.
  rewrite len_k in E. exact E.
Qed.

Lemma E_avail : Ex (Ur 4096 6144) (compiler.LowerPipeline.mem_available (Wd 4096) (Wd 6144)).
Proof.
  pose proof (Ex_mem_available (Wd 4096) (Wd 6144) ltac:(vm_compute; reflexivity)) as E.
  assert (H : Zmod.unsigned (Zmod.sub (Wd 6144) (Wd 4096)) = 2048) by (vm_compute; reflexivity).
  rewrite H, (unsigned_Wd' 4096) in E by lia. exact E.
Qed.

Lemma E_args : Ex (Ur 6144 6176) (array scalar32 (bits.of_Z 32 4) (Wd 6144) args_img).
Proof.
  pose proof (ex_scalars_at 6144 args_img ltac:(lia) ltac:(vm_compute; reflexivity)) as E.
  assert (H : length args_img = 8%nat) by reflexivity. rewrite H in E. exact E.
Qed.

Lemma E_R00 : Ex (Ur 8352 8373) imgR00.
Proof.
  pose proof (ex_bytes_at 8352 msg_bytes ltac:(lia) ltac:(vm_compute; reflexivity)) as E.
  assert (H : length msg_bytes = 21%nat) by reflexivity. rewrite H in E. exact E.
Qed.

Lemma Ht : tramp_of (Wd 256) 172 = Wd 592. Proof. vm_compute. reflexivity. Qed.
Lemma Hr : ret_of (Wd 256) = Wd 424. Proof. vm_compute. reflexivity. Qed.
Lemma Hu1 : (ZToReg 0x2000 : word) = Wd 8192. Proof. vm_compute. reflexivity. Qed.
Lemma Hu2 : (ZToReg 0x3000 : word) = Wd 12288. Proof. vm_compute. reflexivity. Qed.
Lemma Hu3 : (ZToReg 0x1C00 : word) = Wd 7168. Proof. vm_compute. reflexivity. Qed.

Lemma E_entry : Ex (Ur 256 424) (compiler.SeparationLogic.program RV32IM (Wd 256) (entry_prog 172)).
Proof.
  pose proof (ex_prog_at 256 (entry_prog 172) entry_valid ltac:(reflexivity) ltac:(lia) ltac:(rewrite len_entry; lia)) as E.
  rewrite len_entry in E. exact E.
Qed.
Lemma E_tramp : Ex (Ur 592 632) (compiler.SeparationLogic.program RV32IM (Wd 592) (tramp_prog 860)).
Proof.
  pose proof (ex_prog_at 592 (tramp_prog 860) tramp_valid ltac:(reflexivity) ltac:(lia) ltac:(rewrite len_tramp; lia)) as E.
  rewrite len_tramp in E. exact E.
Qed.
Lemma E_exit : Ex (Ur 424 580) (compiler.SeparationLogic.program RV32IM (Wd 424) exit_prog_a0).
Proof.
  pose proof (ex_prog_at 424 exit_prog_a0 exit_valid ltac:(reflexivity) ltac:(lia) ltac:(rewrite len_exit; lia)) as E.
  rewrite len_exit in E. exact E.
Qed.
Lemma E_prod : Ex (Ur 8192 8348) (compiler.SeparationLogic.program RV32IM (Wd 8192) prod_prog).
Proof.
  pose proof (ex_prog_at 8192 prod_prog prod_valid ltac:(reflexivity) ltac:(lia) ltac:(rewrite len_prod; lia)) as E.
  rewrite len_prod in E. exact E.
Qed.
Lemma E_cons : Ex (Ur 12288 12412) (compiler.SeparationLogic.program RV32IM (Wd 12288) cons_prog).
Proof.
  pose proof (ex_prog_at 12288 cons_prog cons_valid ltac:(reflexivity) ltac:(lia) ltac:(rewrite len_cons; lia)) as E.
  rewrite len_cons in E. exact E.
Qed.
Lemma E_idle : Ex (Ur 7168 7208) (compiler.SeparationLogic.program RV32IM (Wd 7168) idle_prog).
Proof.
  pose proof (ex_prog_at 7168 idle_prog idle_valid ltac:(reflexivity) ltac:(lia) ltac:(rewrite len_idle; lia)) as E.
  rewrite len_idle in E. exact E.
Qed.

(** C4c : les deux routines de réglage PMP, [0x60, 0x9C) et [0x9C, 0xD8). *)
Lemma Hs0 : (ZToReg 0x60 : word) = Wd 96. Proof. vm_compute. reflexivity. Qed.
Lemma Hs1 : (ZToReg 0x9C : word) = Wd 156. Proof. vm_compute. reflexivity. Qed.
Lemma Hs2 : (ZToReg 0x7C0 : word) = Wd 1984. Proof. vm_compute. reflexivity. Qed.
Lemma E_snip0 : Ex (Ur 96 156) (compiler.SeparationLogic.program RV32IM (Wd 96) (snip_prog cfgP0)).
Proof.
  pose proof (ex_prog_at 96 (snip_prog cfgP0) snip_valid0 ltac:(reflexivity) ltac:(lia) ltac:(rewrite len_snip0; lia)) as E.
  rewrite len_snip0 in E. exact E.
Qed.
Lemma E_snip1 : Ex (Ur 156 216) (compiler.SeparationLogic.program RV32IM (Wd 156) (snip_prog cfgP1)).
Proof.
  pose proof (ex_prog_at 156 (snip_prog cfgP1) snip_valid1 ltac:(reflexivity) ltac:(lia) ltac:(rewrite len_snip1; lia)) as E.
  rewrite len_snip1 in E. exact E.
Qed.
Lemma E_snip2 : Ex (Ur 1984 2044) (compiler.SeparationLogic.program RV32IM (Wd 1984) (snip_prog cfgP2)).
Proof.
  pose proof (ex_prog_at 1984 (snip_prog cfgP2) snip_valid2 ltac:(reflexivity) ltac:(lia) ltac:(rewrite len_snip2; lia)) as E.
  rewrite len_snip2 in E. exact E.
Qed.

Definition Scode (x : word) : Prop :=
  Ur 96 216 x \/ Ur 256 424 x \/ Ur 424 580 x \/ Ur 592 632 x \/ Ur 8192 8348 x \/ Ur 12288 12412 x \/
  Ur 1984 2044 x \/ Ur 7168 7208 x.

Lemma E_rexe : Ex Scode (RexE (Wd 256) 172 860).
Proof.
  unfold RexE, RexecKx, RexecK, RuserCode, RsnipK. rewrite Ht, Hr, Hu1, Hu2, Hu3, Hs0, Hs1, Hs2.
  pose proof (Ex_sep _ _ _ _ E_snip1 E_snip2 ltac:(dj)) as Es12.
  pose proof (Ex_sep _ _ _ _ E_snip0 Es12 ltac:(dj)) as Es.
  pose proof (Ex_sep _ _ _ _ E_exit Es ltac:(dj)) as Ee.
  pose proof (Ex_sep _ _ _ _ E_tramp Ee ltac:(dj)) as Ea.
  pose proof (Ex_sep _ _ _ _ E_cons E_idle ltac:(dj)) as Ebi.
  pose proof (Ex_sep _ _ _ _ E_prod Ebi ltac:(dj)) as Eb.
  pose proof (Ex_sep _ _ _ _ E_entry Eb ltac:(dj)) as Ec.
  pose proof (Ex_sep _ _ _ _ Ea Ec ltac:(dj)) as Ed.
  eapply Ex_mono; [|exact Ed]. intros x Hx. unfold Scode. unfold Ur in *.
  repeat match goal with H : _ \/ _ |- _ => destruct H end; lia.
Qed.

Definition Scode2 (x : word) : Prop := Ur 640 1852 x \/ Scode x.

Lemma E_pcode : Ex Scode2 (Pcode (Wd 640) (Wd 256) 172 860).
Proof.
  unfold Pcode.
  pose proof (Ex_sep _ _ _ _ E_kprog E_rexe ltac:(unfold Scode; dj)) as E.
  eapply Ex_mono; [|exact E]. intros x Hx. unfold Scode2, Scode, Ur in *.
  repeat match goal with H : _ \/ _ |- _ => destruct H end; lia.
Qed.

Lemma E_scal : forall a v, a + 4 < 4294967296 -> 0 <= a -> Ex (Ur a (a + 4)) (scalar32 (Wd a) v).
Proof.
  intros a v H1 H0. pose proof (Ex_scalar32 (Wd a) v) as E.
  assert (Hu : Zmod.unsigned (Wd a) = a) by (apply unsigned_Wd'; lia).
  eapply Ex_mono; [|exact E]. intros y Hy. pose proof (Rg_Ur (Wd a) 4 y ltac:(lia) ltac:(rewrite Hu; pose proof M32; lia) Hy) as H.
  rewrite Hu in H. exact H.
Qed.

Lemma E_qs : Ex (Ur 2560 2600) (array q_el (bits.of_Z 32 (4 * (Z.of_nat 4 + 1))) (Wd 2560) qs_img).
Proof.
  pose proof (Ex_queues 4 qs_img (Wd 2560) ltac:(intros uf Hu; destruct Hu as [ E | [ E | [] ] ]; rewrite <- E; reflexivity) ltac:(lia)
               ltac:(rewrite (unsigned_Wd' 2560) by lia; vm_compute; reflexivity)) as E.
  rewrite (unsigned_Wd' 2560) in E by lia.
  assert (H : Z.of_nat (length qs_img) = 2) by reflexivity. rewrite H in E.
  eapply Ex_mono; [|exact E]. intros y Hy. unfold Ur in *. lia.
Qed.

Lemma E_bker : Ex (Ur 2048 2664)
  (Bker (Wd 0x800) (Wd 0x840) (Wd 0xA00) (Wd 0xA40) (Wd 0xA50) (Wd 0xA60) (Wd 0) ctxs_img qs_img [Wd 0; Wd 1; Wd 2] [Wd 0; Wd 2] [Wd 2; Wd 1] 3%nat 4%nat).
Proof.
  unfold Bker, KArrs.
  assert (Hc : (Wd 0x800 + bits.of_Z 32 4)%Zmod = Wd 0x804) by (vm_compute; reflexivity).
  rewrite Hc.
  pose proof (E_scal 0x800 (Wd 0) ltac:(lia) ltac:(lia)) as E1.
  pose proof (E_scal 0x804 (N2W 3) ltac:(lia) ltac:(lia)) as E2.
  pose proof (ex_scalars_at 0x840 ctxs_img ltac:(lia) ltac:(rewrite ctxs_img_length; lia)) as E3.
  rewrite ctxs_img_length in E3.
  pose proof E_qs as E4.
  pose proof (ex_scalars_at 0xA40 [Wd 0; Wd 1; Wd 2] ltac:(lia) ltac:(cbn [length]; lia)) as E5.
  pose proof (ex_scalars_at 0xA50 [Wd 0; Wd 2] ltac:(lia) ltac:(cbn [length]; lia)) as E6.
  pose proof (ex_scalars_at 0xA60 [Wd 2; Wd 1] ltac:(lia) ltac:(cbn [length]; lia)) as E7.
  cbn [length] in E5, E6, E7.
  pose proof (Ex_sep _ _ _ _ E6 E7 ltac:(dj)) as F67.
  pose proof (Ex_sep _ _ _ _ E5 F67 ltac:(dj)) as F567.
  pose proof (Ex_sep _ _ _ _ E4 F567 ltac:(dj)) as F4.
  pose proof (Ex_sep _ _ _ _ E3 F4 ltac:(dj)) as F3.
  pose proof (Ex_sep _ _ _ _ E1 E2 ltac:(dj)) as F12.
  pose proof (Ex_sep _ _ _ _ F12 F3 ltac:(dj)) as F.
  eapply Ex_mono; [|exact F]. intros x Hx. unfold Ur in *.
  repeat match goal with H : _ \/ _ |- _ => destruct H end; lia.
Qed.

Definition Rimg : mem32 -> Prop := compiler.LowerPipeline.ptsto_bytes (Wd 0x4000) (List.repeat (byte.of_Z 0) 49152).

Lemma E_Rimg : Ex (Ur 16384 65536) Rimg.
Proof.
  unfold Rimg.
  pose proof (ex_bytes_at 16384 (List.repeat (byte.of_Z 0) 49152) ltac:(lia) ltac:(rewrite repeat_length; vm_compute; reflexivity)) as E.
  rewrite repeat_length in E. exact E.
Qed.

Definition Fk_img : mem32 -> Prop :=
  Fk (Wd 0x280) (Wd 0x1000) (Wd 0x1800) args_img (Wd 0x100) 172 860 imgR00
     (Wd 0x800) (Wd 0x840) (Wd 0xA00) (Wd 0xA40) (Wd 0xA50) (Wd 0xA60) (Wd 0) ctxs_img qs_img
     [Wd 0; Wd 1; Wd 2] [Wd 0; Wd 2] [Wd 2; Wd 1] 3%nat 4%nat.

Lemma E_fk : Ex (Ur 0 16384) Fk_img.
Proof.
  unfold Fk_img, Fk, Aker, RdataK.
  pose proof (Ex_sep _ _ _ _ E_kprog E_avail ltac:(dj)) as A1.
  pose proof (Ex_sep _ _ _ _ E_args E_R00 ltac:(dj)) as A2.
  pose proof (Ex_sep _ _ _ _ A1 A2 ltac:(dj)) as A3.
  pose proof (Ex_sep _ _ _ _ A3 E_rexe ltac:(unfold Scode; dj)) as A4.
  pose proof (Ex_sep _ _ _ _ A4 E_bker ltac:(unfold Scode; dj)) as F.
  eapply Ex_mono; [|exact F]. intros x Hx. unfold Scode, Ur in *.
  repeat match goal with H : _ \/ _ |- _ => destruct H end; lia.
Qed.

Lemma E_boot_mem : Ex (Ur 0 65536) (sep Fk_img Rimg).
Proof.
  pose proof (Ex_sep _ _ _ _ E_fk E_Rimg ltac:(dj)) as E.
  eapply Ex_mono; [|exact E]. intros x Hx. unfold Ur in *.
  repeat match goal with H : _ \/ _ |- _ => destruct H end; lia.
Qed.

(** Adresses exécutables de l'image : les plages de code. *)
Definition rangeW (lo hi : Z) : list word := List.map (fun n => Wd (lo + Z.of_nat n)) (List.seq 0 (Z.to_nat (hi - lo))).

Definition xs_img : list word :=
  rangeW 96 232 ++ rangeW 256 632 ++ rangeW 640 1852 ++ rangeW 1984 2044 ++ rangeW 7168 7208 ++ rangeW 8192 8348 ++ rangeW 12288 12412.

Lemma In_rangeW lo hi x : Ur lo hi x -> In x (rangeW lo hi).
Proof.
  intros [H1 H2]. unfold rangeW. apply in_map_iff.
  exists (Z.to_nat (Zmod.unsigned x - lo)). split.
  - rewrite Z2Nat.id by lia. replace (lo + (Zmod.unsigned x - lo)) with (Zmod.unsigned x) by ring.
    unfold Wd. apply Zmod.of_Z_unsigned.
  - apply in_seq. lia.
Qed.

Lemma Scode2_In x : Scode2 x -> In x xs_img.
Proof.
  unfold Scode2, Scode, xs_img. intros H.
  repeat rewrite in_app_iff.
  repeat match goal with H : _ \/ _ |- _ => destruct H as [H | H] end.
  all: repeat first [ (apply In_rangeW; unfold Ur in *; lia) | (left; apply In_rangeW; unfold Ur in *; lia) | right ].
Qed.

Definition regs0 : @Interface.map.rep Z word KCompile.localsL32 :=
  List.fold_right (fun r m => map.put m r (Wd 0)) map.empty (List.map Z.of_nat (List.seq 1 31)).

Lemma regs0_init : compiler.regs_initialized.regs_initialized regs0.
Proof.
  unfold compiler.regs_initialized.regs_initialized, regs0. intros r Hr.
  assert (Hin : In r (List.map Z.of_nat (List.seq 1 31))).
  { apply in_map_iff. exists (Z.to_nat r). split; [lia|]. apply in_seq. lia. }
  revert Hin. generalize (List.map Z.of_nat (List.seq 1 31)) as l. intros l.
  induction l as [|a l IH]; cbn [In]; [intros []|].
  intros [<-|H].
  - exists (Wd 0). cbn [List.fold_right]. apply map.get_put_same.
  - cbn [List.fold_right]. destruct (Z.eq_dec a r) as [<-|Hne].
    + exists (Wd 0). apply map.get_put_same.
    + destruct (IH H) as [v Hv]. exists v. rewrite map.get_put_diff by (intro Hc; apply Hne; symmetry; exact Hc). exact Hv.
Qed.

Lemma notMMIO x : Zmod.unsigned x < 65536 -> ~ isMMIOAddr x.
Proof.
  intros H. cbv [isMMIOAddr]. cbn [FE310CSemantics.isMMIOAddr]. unfold isOTP, isPRCI, isGPIO0, isUART0, isSPI1.
  intros Hd. destruct Hd as [ Hd | [ Hd | [ Hd | [ Hd | Hd ] ] ] ];
    destruct Hd as [Hlo Hhi]; pose proof (Z.le_lt_trans _ _ _ Hlo H) as C; lia.
Qed.

Lemma get_Rimg : forall (m2 : mem32) k, Rimg m2 -> 0 <= k < 49152 -> exists v, map.get m2 (Zmod.add (Wd 0x4000) (Zmod.of_Z (2 ^ 32) k)) = Some v.
Proof.
  intros m2 k H Hk. unfold Rimg in H.
  pose proof (get_ptsto_bytes _ _ m2 H k ltac:(rewrite repeat_length; change (Z.of_nat 49152) with 49152; lia)) as G.
  eexists. exact G.
Qed.

Lemma ram_mapped_of_sep (m m1 m2 : mem32) : map.split m m1 m2 -> Rimg m2 -> RamMapped m.
Proof.
  intros [Hm Hd] H2 x Hx. destruct Hx as [Hx1 Hx2].
  pose proof (get_Rimg m2 (Zmod.unsigned x - 16384) H2 ltac:(lia)) as (v & Hv).
  assert (Ex : Zmod.add (Wd 0x4000) (Zmod.of_Z (2 ^ 32) (Zmod.unsigned x - 16384)) = x).
  { unfold Wd. rewrite <- Zmod.of_Z_add. replace (16384 + (Zmod.unsigned x - 16384)) with (Zmod.unsigned x) by ring.
    apply Zmod.of_Z_unsigned. }
  rewrite Ex in Hv. rewrite Hm, map.get_putmany_dec, Hv. discriminate.
Qed.

Lemma In_rangeW_rev lo hi x : 0 <= lo -> lo <= hi -> hi < 4294967296 -> In x (rangeW lo hi) -> lo <= Zmod.unsigned x < hi.
Proof.
  intros H0 Hle H1 H. unfold rangeW in H. apply in_map_iff in H as (n & E & Hn). subst x.
  apply in_seq in Hn. pose proof (Z2Nat.id (hi - lo) ltac:(lia)). rewrite unsigned_Wd' by lia. lia.
Qed.

Lemma xs_img_lt x : In x xs_img -> Zmod.unsigned x < 65536.
Proof.
  unfold xs_img. repeat rewrite in_app_iff. intros H.
  repeat match goal with H : _ \/ _ |- _ => destruct H as [H | H] end.
  all: match goal with H : In ?y (rangeW ?lo ?hi) |- _ => pose proof (In_rangeW_rev lo hi y ltac:(lia) ltac:(lia) ltac:(lia) H); lia end.
Qed.

Lemma dynboot_img : exists m0 : RiscvMachine.RiscvMachine,
  DynBoot imgP (Wd 0) ctxs_img qs_img Rimg m0 /\ UHi (RiscvMachine.getMem m0).
Proof.
  destruct E_boot_mem as (Hdom & m & Hm).
  assert (Hdm : forall x, map.get m x <> None -> Zmod.unsigned x < 65536).
  { intros x Hx. pose proof (Hdom m Hm x Hx) as H. unfold Ur in H. lia. }
  destruct Hm as (m1 & m2 & Hsp & H1 & H2).
  assert (Hm : (sep Fk_img Rimg) m) by (exists m1, m2; exact (conj Hsp (conj H1 H2))).
  exists (RiscvMachine.mkRiscvMachine regs0 (Wd 0) (Wd 4) m xs_img [] (Some [])).
  split.
  - cbv beta iota zeta delta [DynBoot imgP].
    refine (conj ctxs_img_length (conj eq_refl (conj _ (conj _ (conj _ (conj _ (conj _ (conj regs0_init _)))))))).
    + vm_compute. lia.
    + intros uf Hu. destruct Hu as [ E | [ E | [] ] ]; rewrite <- E; reflexivity.
    + exact ctxs_img_shi.
    + exact Hm.
    + intros x Hx.
      destruct E_pcode as (Hd2 & mp & Hp).
      destruct (Hx mp Hp) as (v & Hv).
      apply Scode2_In. apply (Hd2 mp Hp x). rewrite Hv. discriminate.
    + cbn [RiscvMachine.getMem RiscvMachine.getXAddrs]. split.
      * intros k Hk. rewrite map.get_empty. cbn [RiscvMachine.getMem]. destruct (map.get m k) eqn:E; [|reflexivity].
        exfalso. apply (notMMIO k); [apply Hdm; rewrite E; discriminate|exact Hk].
      * intros k. destruct (Z_lt_dec (Zmod.unsigned k) 65536) as [Hlt|Hge].
        -- right. exact (notMMIO k Hlt).
        -- left. intro Hk. exact (Hge (xs_img_lt k Hk)).
  - cbn [RiscvMachine.getMem]. split.
    + exact (ram_mapped_of_sep m m1 m2 Hsp H2).
    + destruct (map.get m (pcZ 0x1001200c)) eqn:E; [|reflexivity].
      exfalso. pose proof (Hdm (pcZ 0x1001200c) ltac:(rewrite E; discriminate)) as C.
      unfold pcZ in C. rewrite unsigned_ZToReg32 in C by lia. lia.
Qed.

Lemma E_pcode_ex : exists m, Pcode (Wd 640) (Wd 256) 172 860 m.
Proof. destruct E_pcode as (_ & m & Hm). exists m. exact Hm. Qed.
