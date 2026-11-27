(** * T8 : témoin de [StRet] à la fin du boot

    [stret_exists] : pour tout [h] avec [hw_okM h], il existe un état [s0] qui vérifie
    [StRet (fst (exec_list boot_head regs h)) img_mem xs_img2 nil (hboot h) s0] (celui de [KFinalC.system_runs_hex_C]).  [StRet] ne
    fixe ni le compteur de métriques ni la trace de fuite : l'état se construit à la main ([mkRiscvMachine], [EmptyMetricLog]).
    [hw_ok_hboot] : [hw_okM h] entraîne [hw_ok (hboot h)] (les CSR de [boot.s] sont des constantes valides, le reste vient de [h]).
    Sert à rendre inconditionnels en [s0] les énoncés `_reset` de T8. *)
Require Import Coq.Lists.List.
Require Import coqutil.Decidable.
Require Import riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32.
Require Import riscv.Utility.Utility riscv.Platform.MetricRiscvMachine.
Require Import KCompile KChain7.
Require Import processor.KernelBoot processor.PrivPlatform processor.CsrSpec processor.KernelTrip processor.KernelExit processor.KernelRT.
Require Import KImageHex2.
Require KImageHex.
Require Import KReset KFinalC.
Local Open Scope Z_scope.
Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).
Local Notation word := (bits 32).

Lemma hw_ok_hboot (h : HW) : @hw_okM 32 h -> @hw_ok 32 (hboot h).
Proof.
  intros [Hok _].
  destruct Hok as (A1&A2&A3&A4&A5&A6&A7&A8&A9&A10&A11&A12&A13&A14&A15&A16&A17&A18&A19&A20).
  unfold u32 in *. unfold hboot, hw_ok, u32.
  cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp h_mtie h_msie h_meie h_msip
       h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3 h_tw h_mprv].
  repeat split; try first [assumption | (left; reflexivity) | (right; reflexivity) | reflexivity | lia].
Qed.

Lemma stret_exists (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> exists s0, StRet (fst (exec_list boot_head regs h)) KImageHex.img_mem xs_img2 nil (hboot h) s0.
Proof.
  intros Hok.
  pose proof (hw_ok_mret (width := 32) (hboot h) (hw_ok_hboot h Hok)) as Hm.
  eexists (sP (RiscvMachine.mkRiscvMachine (fst (exec_list boot_head regs h)) (ZToReg (h_mepc (hboot h)))
              (Zmod.add (ZToReg (h_mepc (hboot h))) 4) KImageHex.img_mem xs_img2 nil (Some nil))
            riscv.Platform.MetricLogging.EmptyMetricLog (of_hw (mret_hw (hboot h))) _).
  split; [exact Hm|].
  eexists _, _. repeat split.
Qed.
Print Assumptions stret_exists.
