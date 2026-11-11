(** * T8 : acces memoire entre la memoire a blocs de CompCert et la memoire plate d'octets de riscv-coq.

    Formes : [Plbu] contre [Lbu] (octet lu) et [Psw] contre [Sw] (mot ecrit, petit-boutiste), plus les lemmes de memoire
    plate ([storew], [rdb_storew_in], [rdb_storew_out]).  La memoire plate est rangee dans la fonction des registres aux
    indices [MB + adresse] (T8Sim.v) ; [mrel] dit que tout octet que CompCert peut lire (Mem.load Mint8unsigned) est le
    meme dans la memoire plate a l'adresse [addr b o].  Hypotheses explicites sur la disposition [addr] :
    - [Hlin] : l'adresse d'un bloc est lineaire modulo 2^32 ;
    - [Hsep] : deux pointeurs valides distincts ont des adresses distinctes modulo 2^32 (separation) ;
    - [Hrng] : le mot ecrit ne depasse pas 2^32 ; [Archi.big_endian = false] pour l'ordre des octets de [Mem.store].
    CE QUE C'EST PAS : la composition de ces pas sur une execution, le cadre de pile ([Pallocframe]), les autres tailles
    d'acces, les acces aux peripheriques (volatile : sans semantique dans CompCert), [ecall]. *)

(** * T8 : accès mémoire (octet lu, mot écrit) entre la mémoire à blocs de CompCert et la mémoire plate de riscv-coq. *)

From Coq Require Import ZArith List Lia.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import t8.T8Validate t8.T8Sim t8.T8Link.
Require Import compcert.lib.Coqlib compcert.lib.Integers compcert.common.AST compcert.common.Values
  compcert.common.Memdata compcert.common.Globalenvs compcert.common.Memory compcert.riscV.Asm.
Import ListNotations.
Local Open Scope Z_scope.

Lemma step_lbu s rd rs1 imm P :
  T8Sim.step (Lbu rd rs1 imm) s P =
  P (adv (setr s rd (@Utility.uInt8ToReg W _ (Zmod.of_Z (2^8) (rdb s (Utility.add (getr s rs1) (ZToReg imm))))))).
Proof. unfold T8Sim.step, run. simpl. unfold adv, setr. destruct (rd =? 0); reflexivity. Qed.

Lemma step_sw s rs1 rs2 imm P :
  T8Sim.step (Sw rs1 rs2 imm) s P =
  P (adv (storew s (Utility.add (getr s rs1) (ZToReg imm)) (@Utility.regToInt32 W _ (getr s rs2)))).
Proof. unfold T8Sim.step, run. simpl. unfold adv, storew, wrb. reflexivity. Qed.

(** * Relation memoire : tout octet que CompCert peut lire est le meme dans la memoire plate *)

Definition mrel (addr: block -> Z -> Z) (m: Memory.Mem.mem) (s: st) : Prop :=
  forall b o n, Mem.load Mint8unsigned m b o = Some (Vint n) -> rdb s (ZToReg (addr b o)) = Int.unsigned n.

(** Arithmetique d'adresse : l'adresse effective de riscv-coq est celle du bloc a [Ptrofs.add o n]. *)
Lemma eff_addr (addr: block -> Z -> Z) (Hp: Archi.ptr64 = false) (b: block) (o n: ptrofs)
  (Hlin: forall z, (ZToReg (addr b z) : W) = ZToReg (addr b 0 + z)) :
  Utility.add (ZToReg (addr b (Ptrofs.unsigned o)) : W) (ZToReg (Ptrofs.signed n)) = ZToReg (addr b (Ptrofs.unsigned (Ptrofs.add o n))).
Proof.
  rewrite (Hlin (Ptrofs.unsigned (Ptrofs.add o n))), (Hlin (Ptrofs.unsigned o)).
  unfold Utility.add. simpl.
  change (ZToReg (addr b 0 + Ptrofs.unsigned o)) with (Zmod.of_Z (2^32) (addr b 0 + Ptrofs.unsigned o)).
  change (ZToReg (Ptrofs.signed n)) with (Zmod.of_Z (2^32) (Ptrofs.signed n)).
  change (ZToReg (addr b 0 + _)) with (Zmod.of_Z (2^32) (addr b 0 + Ptrofs.unsigned (Ptrofs.add o n))).
  rewrite <- Zmod.of_Z_add. apply Zmod.of_Z_inj.
  apply Zbits.eqmod_mod_eq; [reflexivity|].
  change (Z.pow_pos 2 32) with 4294967296.
  assert (Hm: Ptrofs.modulus = 4294967296) by (apply ptrofs_modulus32; exact Hp).
  pose proof (Ptrofs.eqm_signed_unsigned n) as E1. unfold Ptrofs.eqm in E1. rewrite Hm in E1.
  pose proof (Ptrofs.eqm_unsigned_repr (Ptrofs.unsigned o + Ptrofs.unsigned n)) as E2. unfold Ptrofs.eqm in E2. rewrite Hm in E2.
  rewrite Ptrofs.add_unsigned.
  apply Zbits.eqmod_trans with (addr b 0 + Ptrofs.unsigned o + Ptrofs.unsigned n).
  - apply Zbits.eqmod_add; [apply Zbits.eqmod_refl | exact E1].
  - replace (addr b 0 + Ptrofs.unsigned o + Ptrofs.unsigned n) with (addr b 0 + (Ptrofs.unsigned o + Ptrofs.unsigned n)) by lia.
    apply Zbits.eqmod_add; [apply Zbits.eqmod_refl | exact E2].
Qed.

Lemma byte_range (k: int) m b o : Mem.load Mint8unsigned m b o = Some (Vint k) -> 0 <= Int.unsigned k < 256.
Proof.
  intros H. apply Mem.load_cast in H. simpl in H. injection H as E.
  pose proof (Int.zero_ext_range 8 k ltac:(unfold Int.zwordsize; simpl; lia)) as R.
  rewrite <- E in R. rewrite two_p_equiv in R. simpl in R. lia.
Qed.

Lemma sim_lbu (addr: block -> Z -> Z) (Hp: Archi.ptr64 = false) ge f m rs s rd ra n b o k
  (S: srel addr rs s) (M: mrel addr m s) (Hra: rs (IR ra) = Vptr b o)
  (Hld: Mem.load Mint8unsigned m b (Ptrofs.unsigned (Ptrofs.add o n)) = Some (Vint k))
  (Hlin: forall z, (ZToReg (addr b z) : W) = ZToReg (addr b 0 + z))
  (H4: forall b0 o0, rs PC = Vptr b0 o0 -> addr b0 (Ptrofs.unsigned o0 + 1) = addr b0 (Ptrofs.unsigned o0) + 4 /\ Ptrofs.unsigned o0 + 1 < M32) :
  exec_instr ge f (Plbu rd ra (Ofsimm n)) rs m = Next (nextinstr (rs#(IR rd) <- (Vint k))) m /\
  (forall Q, T8Sim.step (Lbu (rnum rd) (rnum ra) (Ptrofs.signed n)) s Q = Q (adv (setr s (rnum rd) (ZToReg (Int.unsigned k))))) /\
  srel addr (nextinstr (rs#(IR rd) <- (Vint k))) (adv (setr s (rnum rd) (ZToReg (Int.unsigned k)))).
Proof.
  pose proof S as S0. destruct S as (R & RP & Pr).
  split; [|split].
  - cbn [exec_instr]. unfold exec_load. cbn [eval_offset]. rewrite Hra. cbn [Val.offset_ptr Mem.loadv]. rewrite Hld. destruct (zle (Ptrofs.unsigned (Ptrofs.add o n) + size_chunk Mint8unsigned) Ptrofs.modulus) as [_|C]; [reflexivity | exfalso; pose proof (Ptrofs.unsigned_range (Ptrofs.add o n)); simpl in C; lia].
  - intros Q. rewrite step_lbu. rewrite (RP ra b o Hra), (eff_addr addr Hp b o n Hlin), (M _ _ _ Hld).
    pose proof (byte_range k _ _ _ Hld) as Hk.
    f_equal. f_equal. f_equal. unfold Utility.uInt8ToReg. simpl.
    rewrite Zmod.unsigned_of_Z. rewrite Z.mod_small by (change (2^8) with 256; lia). reflexivity.
  - apply lift_alu; [exact Hp | exact S0 | exact H4].
Qed.

(** * Ecriture d'un mot : effet sur la memoire plate *)

Lemma baddr_inj A j j' : 0 <= j < 4 -> 0 <= j' < 4 -> baddr A j = baddr A j' -> j = j'.
Proof.
  unfold baddr. intros H1 H2 H. assert (E: (A + j) mod 4294967296 = (A + j') mod 4294967296) by lia.
  rewrite !Z.mod_eq in E by lia. lia.
Qed.

Lemma wrb_get_same s idx v : regs (wrb s idx v) idx = (ZToReg v : W).
Proof. unfold wrb. simpl. rewrite Z.eqb_refl. reflexivity. Qed.

Lemma wrb_get_other s idx idx' v : idx' <> idx -> regs (wrb s idx v) idx' = regs s idx'.
Proof. intros H. unfold wrb. simpl. apply Z.eqb_neq in H. rewrite H. reflexivity. Qed.

Lemma unsigned_zreg k : Zmod.unsigned (ZToReg k : W) = k mod 4294967296.
Proof. change (ZToReg k) with (Zmod.of_Z (2^32) k). rewrite Zmod.unsigned_of_Z. reflexivity. Qed.

(** Un mot ecrit en [a] se relit octet par octet. *)
Lemma rdb_storew_in s a v j :
  0 <= j < 4 ->
  rdb (storew s a v) (ZToReg (Zmod.unsigned a + j)) = Zmod.unsigned v / 256 ^ j mod 256.
Proof.
  intros Hj. unfold rdb, storew. set (A := Zmod.unsigned a). set (V := Zmod.unsigned v).
  assert (HV: 0 <= V) by (subst V; pose proof (Zmod.unsigned_range v); lia).
  rewrite unsigned_zreg.
  assert (Hidx: MB + (A + j) mod 4294967296 = baddr A j) by reflexivity.
  rewrite Hidx.
  assert (N: forall j1 j2, 0 <= j1 < 4 -> 0 <= j2 < 4 -> j1 <> j2 -> baddr A j1 <> baddr A j2).
  { intros j1 j2 H1 H2 Hne Heq. apply (baddr_inj A j1 j2 H1 H2) in Heq. congruence. }
  assert (Hsm: forall x, 0 <= x -> Zmod.unsigned (ZToReg (x mod 256) : W) = x mod 256).
  { intros x Hx. rewrite unsigned_zreg. apply Z.mod_small. pose proof (Z.mod_pos_bound x 256 ltac:(lia)).
    pose proof (Z.mod_pos_bound (x mod 256) 4294967296 ltac:(lia)). lia. }
  assert (Hj4: j = 0 \/ j = 1 \/ j = 2 \/ j = 3) by lia.
  destruct Hj4 as [-> | [-> | [-> | ->]]].
  - rewrite (wrb_get_other _ _ _ _ (N 0 3 ltac:(lia) ltac:(lia) ltac:(lia))).
    rewrite (wrb_get_other _ _ _ _ (N 0 2 ltac:(lia) ltac:(lia) ltac:(lia))).
    rewrite (wrb_get_other _ _ _ _ (N 0 1 ltac:(lia) ltac:(lia) ltac:(lia))).
    rewrite wrb_get_same. rewrite (Hsm V HV). replace (256 ^ 0) with 1 by reflexivity. rewrite Z.div_1_r. reflexivity.
  - rewrite (wrb_get_other _ _ _ _ (N 1 3 ltac:(lia) ltac:(lia) ltac:(lia))).
    rewrite (wrb_get_other _ _ _ _ (N 1 2 ltac:(lia) ltac:(lia) ltac:(lia))).
    rewrite wrb_get_same. rewrite (Hsm (V / 256) ltac:(apply Z.div_pos; lia)). replace (256 ^ 1) with 256 by reflexivity. reflexivity.
  - rewrite (wrb_get_other _ _ _ _ (N 2 3 ltac:(lia) ltac:(lia) ltac:(lia))).
    rewrite wrb_get_same. rewrite (Hsm (V / 65536) ltac:(apply Z.div_pos; lia)).
    replace (256 ^ 2) with 65536 by reflexivity. reflexivity.
  - rewrite wrb_get_same. rewrite (Hsm (V / 16777216) ltac:(apply Z.div_pos; lia)).
    replace (256 ^ 3) with 16777216 by reflexivity. reflexivity.
Qed.

(** Un octet dont l'adresse n'est dans aucune des quatre positions ecrites est inchange. *)
Lemma rdb_storew_out s a v w :
  (forall j, 0 <= j < 4 -> Zmod.unsigned w <> (Zmod.unsigned a + j) mod 4294967296) ->
  rdb (storew s a v) w = rdb s w.
Proof.
  intros H. unfold rdb, storew. set (A := Zmod.unsigned a).
  assert (Hn: forall j, 0 <= j < 4 -> MB + Zmod.unsigned w <> baddr A j).
  { intros j Hj Heq. apply (H j Hj). unfold baddr in Heq. subst A. lia. }
  rewrite (wrb_get_other _ _ _ _ (Hn 3 ltac:(lia))).
  rewrite (wrb_get_other _ _ _ _ (Hn 2 ltac:(lia))).
  rewrite (wrb_get_other _ _ _ _ (Hn 1 ltac:(lia))).
  rewrite (wrb_get_other _ _ _ _ (Hn 0 ltac:(lia))).
  reflexivity.
Qed.

(** [getr] ne voit pas la memoire : les indices de registres sont sous [MB]. *)
Lemma getr_wrb s idx v r : 0 <= r < MB -> MB <= idx -> getr (wrb s idx v) r = getr s r.
Proof.
  intros Hr Hi. unfold getr. destruct (r =? 0); [reflexivity|].
  rewrite wrb_get_other; [reflexivity | lia].
Qed.

Lemma getr_storew s a v r : 0 <= r < MB -> getr (storew s a v) r = getr s r.
Proof.
  intros Hr. unfold storew. unfold baddr.
  assert (Hb: forall A k, MB <= MB + (A + k) mod 4294967296) by (intros; pose proof (Z.mod_pos_bound (A + k) 4294967296 ltac:(lia)); lia).
  rewrite !getr_wrb by (try assumption; apply Hb). reflexivity.
Qed.

Lemma pc_storew s a v : pc (storew s a v) = pc s.
Proof. reflexivity. Qed.

(** * Mot ecrit : les octets de CompCert apres [Mem.store Mint32] *)

Lemma encode_int4 (Hbe: Archi.big_endian = false) x :
  encode_int 4 x = [Byte.repr x; Byte.repr (x / 256); Byte.repr (x / 65536); Byte.repr (x / 16777216)].
Proof.
  unfold encode_int, rev_if_be. rewrite Hbe. simpl.
  rewrite !Z.div_div by lia. reflexivity.
Qed.

Lemma byte_decode x k : Vint k = decode_val Mint8unsigned [Byte x] -> Int.unsigned k = Byte.unsigned x.
Proof.
  intros H. unfold decode_val in H. simpl in H. unfold decode_int, rev_if_be in H.
  pose proof (Byte.unsigned_range x) as Rx. change Byte.modulus with 256 in Rx.
  destruct Archi.big_endian; simpl in H; injection H as E;
  (rewrite E; rewrite Int.zero_ext_mod by (unfold Int.zwordsize; simpl; lia);
   rewrite Int.unsigned_repr by (unfold Int.max_unsigned; simpl; lia);
   rewrite two_p_equiv; simpl; rewrite Z.mod_small by lia; lia).
Qed.

Lemma load_store_in (Hbe: Archi.big_endian = false) m m' b A0 (v k: int) j :
  Mem.store Mint32 m b A0 (Vint v) = Some m' -> 0 <= j < 4 ->
  Mem.load Mint8unsigned m' b (A0 + j) = Some (Vint k) ->
  Int.unsigned k = Int.unsigned v / 256 ^ j mod 256.
Proof.
  intros Hs Hj Hl.
  pose proof (Mem.load_result _ _ _ _ _ Hl) as E.
  rewrite (Mem.store_mem_contents _ _ _ _ _ _ Hs) in E. rewrite Maps.PMap.gss in E.
  set (c := Maps.PMap.get b (Mem.mem_contents m)) in *.
  assert (Hev: encode_val Mint32 (Vint v) = [Byte (Byte.repr (Int.unsigned v)); Byte (Byte.repr (Int.unsigned v / 256));
    Byte (Byte.repr (Int.unsigned v / 65536)); Byte (Byte.repr (Int.unsigned v / 16777216))]).
  { unfold encode_val. rewrite encode_int4 by exact Hbe. reflexivity. }
  pose proof (Mem.getN_setN_same (encode_val Mint32 (Vint v)) A0 c) as Hg.
  remember (Mem.setN (encode_val Mint32 (Vint v)) A0 c) as C eqn:HC.
  rewrite Hev in Hg. cbn [length] in Hg. cbn [Mem.getN] in Hg.
  injection Hg as G0 G1 G2 G3.
  change (size_chunk_nat Mint8unsigned) with 1%nat in E. cbn [Mem.getN] in E.
  assert (Hj4: j = 0 \/ j = 1 \/ j = 2 \/ j = 3) by lia.
  pose proof (Int.unsigned_range v) as Rv. change Int.modulus with 4294967296 in Rv.
  assert (Hm: forall z, 0 <= z -> Byte.unsigned (Byte.repr z) = z mod 256).
  { intros z Hz. rewrite Byte.unsigned_repr_eq. reflexivity. }
  destruct Hj4 as [-> | [-> | [-> | ->]]].
  - replace (A0 + 0) with A0 in E by lia. rewrite G0 in E. apply byte_decode in E. rewrite E, Hm by lia.
    replace (256 ^ 0) with 1 by reflexivity. rewrite Z.div_1_r. reflexivity.
  - rewrite G1 in E. apply byte_decode in E. rewrite E, Hm by (apply Z.div_pos; lia).
    replace (256 ^ 1) with 256 by reflexivity. reflexivity.
  - replace (A0 + 2) with (A0 + 1 + 1) in E by lia. rewrite G2 in E. apply byte_decode in E. rewrite E, Hm by (apply Z.div_pos; lia).
    replace (256 ^ 2) with 65536 by reflexivity. reflexivity.
  - replace (A0 + 3) with (A0 + 1 + 1 + 1) in E by lia. rewrite G3 in E. apply byte_decode in E. rewrite E, Hm by (apply Z.div_pos; lia).
    replace (256 ^ 3) with 16777216 by reflexivity. reflexivity.
Qed.

(** * Validite des pointeurs lus / ecrits *)

Lemma valid_ptr_of_load m chunk b o v : Mem.load chunk m b o = Some v -> Mem.valid_pointer m b o = true.
Proof.
  intros H. apply Mem.load_valid_access in H. apply Mem.valid_access_perm with (k := Cur) in H.
  apply Mem.valid_pointer_nonempty_perm. eapply Mem.perm_implies; [exact H | constructor].
Qed.

Lemma valid_ptr_of_store m m' chunk b o v j : Mem.store chunk m b o v = Some m' ->
  0 <= j < size_chunk chunk -> Mem.valid_pointer m b (o + j) = true.
Proof.
  intros H Hj. pose proof (Mem.store_valid_access_3 _ _ _ _ _ _ H) as VA.
  destruct VA as [RP _]. apply Mem.valid_pointer_nonempty_perm.
  eapply Mem.perm_implies; [apply RP; lia | constructor].
Qed.

Lemma rnum_small r : 0 <= rnum r < 32.
Proof. destruct r; simpl; lia. Qed.

(** * [Psw] contre [Sw] *)

Lemma regToInt32_id (x: W) : @Utility.regToInt32 W _ x = x.
Proof. unfold Utility.regToInt32. simpl. change (Z.pow_pos 2 32) with (2^32). apply Zmod.of_Z_unsigned. Qed.

Lemma rdb_adv x w : rdb (adv x) w = rdb x w.
Proof. reflexivity. Qed.

Lemma addr_cong (addr: block -> Z -> Z) b A0 j
  (Hlin: forall z, (ZToReg (addr b z) : W) = ZToReg (addr b 0 + z)) :
  (Zmod.unsigned (ZToReg (addr b A0) : W) + j) mod 4294967296 = addr b (A0 + j) mod 4294967296.
Proof.
  rewrite unsigned_zreg.
  assert (H1: addr b A0 mod 4294967296 = (addr b 0 + A0) mod 4294967296).
  { pose proof (Hlin A0) as E. change (ZToReg (addr b A0)) with (Zmod.of_Z (2^32) (addr b A0)) in E.
    change (ZToReg (addr b 0 + A0)) with (Zmod.of_Z (2^32) (addr b 0 + A0)) in E.
    apply Zmod.of_Z_inj in E. exact E. }
  assert (H2: addr b (A0 + j) mod 4294967296 = (addr b 0 + (A0 + j)) mod 4294967296).
  { pose proof (Hlin (A0 + j)) as E. change (ZToReg (addr b (A0 + j))) with (Zmod.of_Z (2^32) (addr b (A0 + j))) in E.
    change (ZToReg (addr b 0 + (A0 + j))) with (Zmod.of_Z (2^32) (addr b 0 + (A0 + j))) in E.
    apply Zmod.of_Z_inj in E. exact E. }
  rewrite H1, H2. rewrite Z.add_mod_idemp_l by lia. f_equal. lia.
Qed.

Lemma sim_sw (addr: block -> Z -> Z) (Hp: Archi.ptr64 = false) (Hbe: Archi.big_endian = false)
  ge f m m' rs s ra rsrc n b o v
  (S: srel addr rs s) (M: mrel addr m s) (Hra: rs (IR ra) = Vptr b o) (Hv: rs (IR rsrc) = Vint v)
  (Hst: Mem.store Mint32 m b (Ptrofs.unsigned (Ptrofs.add o n)) (Vint v) = Some m')
  (Hrng: Ptrofs.unsigned (Ptrofs.add o n) + 4 <= 4294967296)
  (Hlin: forall z, (ZToReg (addr b z) : W) = ZToReg (addr b 0 + z))
  (Hsep: forall b1 o1 b2 o2, Mem.valid_pointer m b1 o1 = true -> Mem.valid_pointer m b2 o2 = true ->
     (b1, o1) <> (b2, o2) -> addr b1 o1 mod 4294967296 <> addr b2 o2 mod 4294967296)
  (H4: forall b0 o0, rs PC = Vptr b0 o0 -> addr b0 (Ptrofs.unsigned o0 + 1) = addr b0 (Ptrofs.unsigned o0) + 4 /\ Ptrofs.unsigned o0 + 1 < M32) :
  let EA := (ZToReg (addr b (Ptrofs.unsigned (Ptrofs.add o n))) : W) in
  exec_instr ge f (Psw rsrc ra (Ofsimm n)) rs m = Next (nextinstr rs) m' /\
  (forall Q, T8Sim.step (Sw (rnum ra) (rnum rsrc) (Ptrofs.signed n)) s Q = Q (adv (storew s EA (ZToReg (Int.unsigned v))))) /\
  srel addr (nextinstr rs) (adv (storew s EA (ZToReg (Int.unsigned v)))) /\
  mrel addr m' (adv (storew s EA (ZToReg (Int.unsigned v)))).
Proof.
  intros EA.
  pose proof S as S0. destruct S as (R & RP & Pr).
  split; [|split; [|split]].
  - cbn [exec_instr]. unfold exec_store. cbn [eval_offset]. rewrite Hra, Hv. cbn [Val.offset_ptr Mem.storev].
    rewrite Hst. destruct (zle (Ptrofs.unsigned (Ptrofs.add o n) + size_chunk Mint32) Ptrofs.modulus) as [_|C];
      [reflexivity | exfalso; rewrite (ptrofs_modulus32 Hp) in C; simpl in C; lia].
  - intros Q. rewrite step_sw. rewrite (RP ra b o Hra), (eff_addr addr Hp b o n Hlin), (R _ v Hv).
    f_equal. f_equal. f_equal. apply regToInt32_id.
  - apply (next_srel addr Hp rs rs s (storew s EA (ZToReg (Int.unsigned v)))).
    + reflexivity.
    + apply pc_storew.
    + intros r n0 H. rewrite getr_storew by (pose proof (rnum_small r); unfold MB; lia). apply R. exact H.
    + intros r b0 o0 H. rewrite getr_storew by (pose proof (rnum_small r); unfold MB; lia). apply RP. exact H.
    + exact Pr.
    + exact H4.
  - intros b' o' k Hl.
    set (A0 := Ptrofs.unsigned (Ptrofs.add o n)) in *.
    assert (Hrdb_out: forall (Hout: b' <> b \/ o' + 1 <= A0 \/ A0 + 4 <= o'),
      rdb (adv (storew s EA (ZToReg (Int.unsigned v)))) (ZToReg (addr b' o')) = Int.unsigned k).
    { intros Hout. rewrite Mem.load_store_other with (1 := Hst) (chunk' := Mint8unsigned) in Hl by (simpl; exact Hout).
      rewrite rdb_adv. rewrite rdb_storew_out.
      - apply M. exact Hl.
      - intros j Hj Heq. rewrite unsigned_zreg in Heq.
        unfold EA in Heq. rewrite (addr_cong addr b A0 j Hlin) in Heq.
        apply (Hsep b' o' b (A0 + j)).
        + eapply valid_ptr_of_load; exact Hl.
        + eapply valid_ptr_of_store; [exact Hst | simpl; lia].
        + intros Hp'. injection Hp' as E1 E2. subst b'. lia.
        + exact Heq. }
    destruct (eq_block b' b) as [Eb|Nb].
    + subst b'. destruct (zle A0 o') as [Hge|Hlt]; [destruct (zlt o' (A0 + 4)) as [Hlt|Hge4]|].
      * (* dans le mot ecrit *)
        set (j := o' - A0).
        assert (Hj: 0 <= j < 4) by (subst j; lia).
        assert (Hl': Mem.load Mint8unsigned m' b (A0 + j) = Some (Vint k)) by (replace (A0 + j) with o' by (subst j; lia); exact Hl).
        pose proof (load_store_in Hbe m m' b A0 v k j Hst Hj Hl') as Hk.
        rewrite rdb_adv.
        assert (Hw: (ZToReg (addr b o') : W) = ZToReg (Zmod.unsigned EA + j)).
        { apply zreg_inj. unfold M32. unfold EA. rewrite (addr_cong addr b A0 j Hlin).
          replace (A0 + j) with o' by (subst j; lia). reflexivity. }
        rewrite Hw. rewrite rdb_storew_in by exact Hj.
        rewrite unsigned_zreg. pose proof (Int.unsigned_range v). change Int.modulus with 4294967296 in H.
        rewrite (Z.mod_small (Int.unsigned v) 4294967296) by lia. symmetry. exact Hk.
      * apply Hrdb_out. right. right. lia.
      * apply Hrdb_out. right. left. lia.
    + apply Hrdb_out. left. exact Nb.
Qed.
