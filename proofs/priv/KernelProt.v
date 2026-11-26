(** * J6 : la protection de la PMP — de la configuration aux octets protégés.

    [prot_of_range] : si toutes les régions de la PMP où un rangement est permis (bit W) sont au-dessus
    de [lo], et si les octets à protéger [K] sont tous au-dessous de [lo], alors tout rangement de
    l'utilisateur que la PMP permet évite [K] : c'est l'hypothèse de protection de
    [KChain4.user_phase_cycle] ([Prot]).

    [pmp_writable_P] : la configuration écrite par [sw/boot/boot.s] ([pmpcfg0 = cfgP0 ou cfgP1], voir KernelPmpProc;
    [pmpaddr0..3 = 0x800, 0x1000, 0x1800, 0x4004C00]) ne permet d'écrire qu'à partir de l'adresse
    0x4000 (données utilisateur [0x4000, 0x10012000) et port de sortie [0x10012000, 0x10013000)) ; la région
    [0x2000, 0x4000) (code et rodata des programmes utilisateur) est en lecture et exécution seulement. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.Primitives.
Require Import riscv.Platform.MinimalMMIO.
Require Import processor.PmpSpec.
Require Import processor.PrivPlatform.
Require Import processor.CsrSpec.
Require Import processor.Transfer.
Require Import processor.KernelConf processor.KernelPmpProc.
Import ListNotations.

Local Open Scope Z_scope.

Lemma arith_store (au xu lo l h n: Z) :
  0 <= au < 4294967296 -> 0 <= xu < 4294967296 ->
  (n = 1 \/ n = 2 \/ n = 4) ->
  (xu - au) mod 4294967296 < n ->
  l <= au / 4 -> (au + n - 1) / 4 < h ->
  lo <= 4 * l -> 4 * h <= 4294967296 ->
  xu < lo -> False.
Proof.
  intros Ha Hx Hn Hin Hl Hh Hlo Hh4 Hxlt.
  destruct Hn as [-> | [-> | ->]]; Z.div_mod_to_equations; lia.
Qed.

Section KernelProt.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.

  (** Toute région où un rangement est permis commence à [lo] ou après, et tient dans 32 bits. *)
  Definition pmp_writable_from (cs: PrivRegs) (lo: Z) : Prop :=
    forall (i: nat) l h,
      (i <= 3)%nat ->
      region cs.(r_pmpcfg0) cs.(r_pmpaddr0) cs.(r_pmpaddr1) cs.(r_pmpaddr2) cs.(r_pmpaddr3) i = Some (l, h) ->
      cfg_w (pmp_cfg cs.(r_pmpcfg0) i) = true ->
      lo <= 4 * l /\ 4 * h <= 2 ^ 32.


  Lemma store_prot (cs: PrivRegs) lo K (a: word) n :
    pmp_writable_from cs lo -> (forall x : word, K x -> Zmod.unsigned x < lo) ->
    (n = 1 \/ n = 2 \/ n = 4)%nat ->
    pmp_okR cs User Store (regToZ_unsigned a) (Z.of_nat n) = true ->
    forall x, K x -> ~ inwin a x n.
  Proof.
    intros Hw0 Hk Hn Hok x Hx Hin.
    unfold pmp_okR in Hok.
    destruct (pmp_ok_user_sound _ _ _ _ _ _ _ _ Hok) as (i & l & h & Hi & Hreg & Hlo & Hhi & Hperm).
    assert (Hwr: cfg_w (pmp_cfg cs.(r_pmpcfg0) i) = true) by (exact Hperm).
    destruct (Hw0 i l h Hi Hreg Hwr) as [Hl Hh].
    pose proof (Hk x Hx) as Hxlt.
    unfold inwin in Hin.
    pose proof (bits.unsigned_range a ltac:(lia)) as Ra.
    pose proof (bits.unsigned_range x ltac:(lia)) as Rx.
    rewrite Zmod.unsigned_sub in Hin.
    unfold regToZ_unsigned in Hlo, Hhi.
    clear Hok Hperm Hwr Hreg Hx.
    subst width. change (2 ^ 32) with 4294967296 in *.
    refine (arith_store (Zmod.unsigned a) (Zmod.unsigned x) lo l h (Z.of_nat n) Ra Rx _ Hin Hlo Hhi Hl Hh Hxlt).
    destruct Hn as [-> | [-> | ->]]; cbn; lia.
  Qed.

  Lemma prot_of_range (cs: PrivRegs) lo K :
    pmp_writable_from cs lo -> (forall x : word, K x -> Zmod.unsigned x < lo) ->
    forall p, datap p -> data_gate cs User p = Some true -> okp K p.
  Proof.
    intros Hw0 Hk p Hdp Hg.
    destruct p; cbn [datap] in Hdp; try contradiction Hdp; try (cbn; exact I);
      destruct s; cbn in Hdp; try contradiction Hdp; cbn [data_gate pmp_gate] in Hg; try exact I;
      injection Hg as Hg; cbn [okp];
      first
        [ exact (store_prot cs lo K _ 1%nat Hw0 Hk ltac:(auto) Hg)
        | exact (store_prot cs lo K _ 2%nat Hw0 Hk ltac:(auto) Hg)
        | exact (store_prot cs lo K _ 4%nat Hw0 Hk ltac:(auto) Hg) ].
  Qed.

  (** Les deux configurations par processus (C4a) : on ne peut écrire qu'à partir de 0x4000 (la région [0x2000, 0x4000) est
      en lecture et exécution seulement). *)
  Lemma pmp_writable_P (cs: PrivRegs) :
    (cs.(r_pmpcfg0) = cfgP0 \/ cs.(r_pmpcfg0) = cfgP1 \/ cs.(r_pmpcfg0) = cfgP2) ->
    cs.(r_pmpaddr0) = adr0 cs.(r_pmpcfg0) -> cs.(r_pmpaddr1) = adr1 cs.(r_pmpcfg0) ->
    cs.(r_pmpaddr2) = adr2 cs.(r_pmpcfg0) -> cs.(r_pmpaddr3) = adr3 cs.(r_pmpcfg0) ->
    pmp_writable_from cs 0x4000.
  Proof.
    intros Hc H0 H1 H2 H3 i l h Hi Hreg Hwr.
    rewrite H0, H1, H2, H3 in Hreg.
    destruct Hc as [Hc | [Hc | Hc]]; rewrite Hc in Hwr, Hreg; unfold adr0, adr1, adr2, adr3, cfgP0, cfgP1, cfgP2 in Hwr, Hreg;
      destruct i as [|[|[|[|i']]]]; try (exfalso; lia);
      first [ (vm_compute in Hwr; discriminate Hwr)
            | (vm_compute in Hreg; injection Hreg as <- <-; split; vm_compute; discriminate) ].
  Qed.
End KernelProt.
