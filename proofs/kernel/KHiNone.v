(** * Interruptions, phase 2, lot L4 (c1) : [HiNone] au reset et sous le noyau.

    [HiNone s] ([KMemHi]) : aucun octet de RAM à partir de 0x10000 (RAM de 64 Kio, jalon 6b).
    - [hinone_img] : l'image [img_mem] n'a aucun octet à partir de 0x10000 ([KImageHex2.img_dom]) ; donc tout état de
      reset ([St … img_mem …]) et tout état de retour de [boot.s] ([StRet … img_mem …], mémoire égale à celle du
      reset) vérifie [HiNone] : [hinone_St], [hinone_StRet].
    - [hinone_ramonly] : [RamOnly] (pas de la phase utilisateur, trap compris : [TrapRam]) garde le domaine.
    - [hinone_highsame] : [HighSame] ([KIsoMem], égalité au-dessus de [pr_lo imgP] = 0x4000 ≤ 0x10000) transporte
      [HiNone] du départ à l'arrivée d'un cycle du noyau ; [highsame_of_frame] : [HighSame] se déduit du cadre
      « [tm x <> None -> m x = tm x] » et « [m x <> None -> tm x <> None] » au-dessus de [pr_lo]. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.Memory riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import KCompile KChain6 KImageStat KImageEx KImageHex KImageHex2 KReset KHwMem KIsoMem KMemHi.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelTrip processor.KernelUSysR processor.Transfer.
Require Import coqutil.Map.Interface coqutil.Map.Properties.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation mem32 := (@map.rep word Init.Byte.byte KCompile.mem32).

Lemma hinone_img : HiNoneM img_mem.
Proof.
  intros x Hx. pose proof (img_dom x) as D.
  set (o := map.get img_mem x) in *. clearbody o.
  destruct o as [b|]; [|reflexivity].
  exfalso. pose proof (D ltac:(discriminate)) as H2. lia.
Qed.

(** Un état de reset de la phase 0, ou de retour de [boot.s], dont la mémoire est [img_mem] : [HiNone]. *)
Lemma hinone_StRet regs xa lg h s : StRet regs img_mem xa lg h s -> HiNone s.
Proof.
  intros (_ & m & mc & -> & _ & _ & _ & Hm & _). unfold HiNone. cbn [getMachine mpbase]. rewrite Hm. exact hinone_img.
Qed.

Lemma hinone_St pc regs xa lg h s : St pc regs img_mem xa lg h s -> HiNone s.
Proof.
  intros (_ & m & mc & -> & _ & _ & _ & Hm & _). unfold HiNone. cbn [getMachine mpbase]. rewrite Hm. exact hinone_img.
Qed.

(** [RamOnly] garde le domaine, donc [HiNone]. *)
Lemma hinone_ramonly c mem0 xa0 mem xa : RamOnly c mem0 xa0 mem xa -> HiNoneM mem0 -> HiNoneM mem.
Proof. intros (Hd & _) H. exact (HiNone_dom _ _ Hd H). Qed.

(** Un cycle du noyau ([HighSame imgP t s], [t] l'arrivée du trap) transporte [HiNone] de [t] à [s]. *)
Lemma hinone_highsame (t s : MPrivMachine) : HighSame imgP t s -> HiNone t -> HiNone s.
Proof.
  intros H Ht x Hx. refine (eq_trans (H x _) (Ht x Hx)).
  cbn [pr_lo imgP]. lia.
Qed.

(** [HighSame] à partir du cadre du noyau, sans condition de domaine sur [m] hors de l'empreinte. *)
Lemma highsame_of_frame (lo : Z) (m tm : mem32) :
  (forall x : word, lo <= Zmod.unsigned x -> map.get tm x <> None -> map.get m x = map.get tm x) ->
  (forall x : word, lo <= Zmod.unsigned x -> map.get m x <> None -> map.get tm x <> None) ->
  forall x : word, lo <= Zmod.unsigned x -> map.get m x = map.get tm x.
Proof.
  intros H1 H2 x Hx. destruct (map.get tm x) as [v|] eqn:E.
  - rewrite (H1 x Hx ltac:(rewrite E; discriminate)); exact E.
  - destruct (map.get m x) as [w|] eqn:E2; [|reflexivity].
    exfalso. exact (H2 x Hx ltac:(rewrite E2; discriminate) E).
Qed.

(** Sans [HighSame] : si le cadre ne crée pas de domaine, [HiNone] se conserve. *)
Lemma hinone_of_frame (m tm : mem32) :
  (forall x : word, 0x10000 <= Zmod.unsigned x -> map.get m x <> None -> map.get tm x <> None) ->
  HiNoneM tm -> HiNoneM m.
Proof.
  intros H Ht x Hx. destruct (map.get m x) eqn:E; [|reflexivity].
  exfalso. exact (H x Hx ltac:(rewrite E; discriminate) (Ht x Hx)).
Qed.

Print Assumptions hinone_img.
Print Assumptions hinone_StRet.
Print Assumptions hinone_highsame.
