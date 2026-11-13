(** * T8 : un pas de CompCert contre les cycles de riscv-coq, formes mémoire comprises.

    Réunit [T8Link.sim_instr] (registres, sauts, [lla]) et [T8Mem] ([lbu], [sw], [Pallocframe]) : pour une instruction d'une
    fonction validée, dont les opérandes satisfont [ops_ok] ou [memops_ok], le pas [Asm.exec_instr] et l'exécution de son
    expansion par riscv-coq donnent des états en relation, registres, compteur de programme et mémoire ([srel] et [mrel]). *)

From Coq Require Import ZArith List Lia.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem.
Require Import compcert.lib.Coqlib compcert.lib.Integers compcert.common.AST compcert.common.Values
  compcert.common.Memdata compcert.common.Globalenvs compcert.common.Memory compcert.riscV.Asm.
Import ListNotations.
Local Open Scope Z_scope.

Lemma signed_s32 (Hp: Archi.ptr64 = false) (p: ptrofs) : Ptrofs.signed p = T8Validate.s32 (Ptrofs.intval p).
Proof.
  unfold Ptrofs.signed, T8Validate.s32. pose proof (Ptrofs.intrange p) as R.
  assert (Hm: Ptrofs.modulus = 4294967296) by (apply ptrofs_modulus32; exact Hp).
  assert (Hh: Ptrofs.half_modulus = 2147483648) by (unfold Ptrofs.half_modulus; rewrite Hm; reflexivity).
  rewrite Hm in R. rewrite Hh. rewrite Hm.
  rewrite (Z.mod_small (Ptrofs.intval p) 4294967296) by lia.
  unfold Ptrofs.unsigned.
  destruct (zlt (Ptrofs.intval p) 2147483648) as [L|L]; destruct (Ptrofs.intval p >=? 2147483648) eqn:E;
    rewrite Z.geb_leb in E; first [apply Z.leb_le in E | apply Z.leb_nle in E]; lia.
Qed.

Lemma mrel_rdb addr m s s' : (forall w, rdb s' w = rdb s w) -> mrel addr m s -> mrel addr m s'.
Proof. intros H M b o k Hl. rewrite H. apply M. exact Hl. Qed.

(** Opérandes mémoire que la simulation sait traiter. *)
Definition memops_ok (addr: block -> Z -> Z) (m: Memory.Mem.mem) (rs: regset) (ins: instruction) : Prop :=
  match ins with
  | Plbu _ ra (Ofsimm n) => exists b o k, rs (IR ra) = Vptr b o /\
      Mem.load Mint8unsigned m b (Ptrofs.unsigned (Ptrofs.add o n)) = Some (Vint k) /\
      (forall z, (ZToReg (addr b z) : W) = ZToReg (addr b 0 + z))
  | Psw rsrc ra (Ofsimm n) => exists b o, rs (IR ra) = Vptr b o /\
      (forall z, (ZToReg (addr b z) : W) = ZToReg (addr b 0 + z)) /\
      Ptrofs.unsigned (Ptrofs.add o n) + 4 <= 4294967296 /\
      (forall b1 o1 b2 o2, Mem.valid_pointer m b1 o1 = true -> Mem.valid_pointer m b2 o2 = true ->
         (b1, o1) <> (b2, o2) -> addr b1 o1 mod 4294967296 <> addr b2 o2 mod 4294967296) /\
      ((exists v m', rs (IR rsrc) = Vint v /\ Mem.store Mint32 m b (Ptrofs.unsigned (Ptrofs.add o n)) (Vint v) = Some m') \/
       (exists bv ov m', rs (IR rsrc) = Vptr bv ov /\ Mem.store Mint32 m b (Ptrofs.unsigned (Ptrofs.add o n)) (Vptr bv ov) = Some m') \/
       (exists m', rs (IR rsrc) = Vundef /\ Mem.store Mint32 m b (Ptrofs.unsigned (Ptrofs.add o n)) Vundef = Some m'))
  | Psw_a rsrc ra (Ofsimm n) => exists b o, rs (IR ra) = Vptr b o /\
      (forall z, (ZToReg (addr b z) : W) = ZToReg (addr b 0 + z)) /\
      Ptrofs.unsigned (Ptrofs.add o n) + 4 <= 4294967296 /\
      (forall b1 o1 b2 o2, Mem.valid_pointer m b1 o1 = true -> Mem.valid_pointer m b2 o2 = true ->
         (b1, o1) <> (b2, o2) -> addr b1 o1 mod 4294967296 <> addr b2 o2 mod 4294967296) /\
      ((exists v m', rs (IR rsrc) = Vint v /\ Mem.store Many32 m b (Ptrofs.unsigned (Ptrofs.add o n)) (Vint v) = Some m') \/
       (exists bv ov m', rs (IR rsrc) = Vptr bv ov /\ Mem.store Many32 m b (Ptrofs.unsigned (Ptrofs.add o n)) (Vptr bv ov) = Some m') \/
       (exists m', rs (IR rsrc) = Vundef /\ Mem.store Many32 m b (Ptrofs.unsigned (Ptrofs.add o n)) Vundef = Some m'))
  | Paddw _ a c => exists bb o n, rs##a = Vptr bb o /\ rs##c = Vint n /\
      (forall z, (ZToReg (addr bb z) : W) = ZToReg (addr bb 0 + z))
  | Pallocframe sz pos => exists bsp osp m1 stk m2, rs (IR X2) = Vptr bsp osp /\
      Mem.alloc m 0 sz = (m1, stk) /\
      Mem.store Mint32 m1 stk (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero pos)) (Vptr bsp osp) = Some m2 /\
      Ptrofs.unsigned (Ptrofs.add Ptrofs.zero pos) + 4 <= 4294967296 /\
      (ZToReg (addr stk 0) : W) = Utility.add (ZToReg (addr bsp (Ptrofs.unsigned osp))) (ZToReg (- sz)) /\
      (forall z, (ZToReg (addr stk z) : W) = ZToReg (addr stk 0 + z)) /\
      (forall b1 o1 b2 o2, Mem.valid_pointer m1 b1 o1 = true -> Mem.valid_pointer m1 b2 o2 = true ->
         (b1, o1) <> (b2, o2) -> addr b1 o1 mod 4294967296 <> addr b2 o2 mod 4294967296)
  | _ => False
  end.

Section Step.
Variables (ge: genv) (f: function) (bf: block) (a0: Z) (symtab ls: list (positive * Z)) (L: list Instruction)
          (symaddr: block -> Z -> Z) (m: Memory.Mem.mem).
Variable Hp : Archi.ptr64 = false.
Variable Hbe : Archi.big_endian = false.
Variable Hlay : layout a0 (fn_code f) = Some ls.
Variable Ha0 : a0 mod 4 = 0.
Variable Hrange : forall i, 0 <= iaddr a0 (fn_code f) i < M32.
Variable Hlen : Z.of_nat (length (fn_code f)) < M32.
Local Notation addr := (laddr bf a0 (fn_code f) symaddr).
Local Notation env := (mkenv (assoc symtab) (assoc ls)).

Lemma sim_instr_all rs s o ins l
  (S: srel addr rs s) (M: mrel addr m s) (HPC: rs PC = Vptr bf o)
  (Hi: nth_error (fn_code f) (Z.to_nat (Ptrofs.unsigned o)) = Some ins)
  (Hl: expand env (addr bf (Ptrofs.unsigned o)) ins = Some l)
  (Hops: ops_ok ge addr symtab rs ins \/ memops_ok addr m rs ins) :
  exists rs' m' s', exec_instr ge f ins rs m = Next rs' m' /\ (forall Q, steps l s Q = Q s') /\
    srel addr rs' s' /\ mrel addr m' s'.
Proof.
  destruct Hops as [Hops|Hops].
  - destruct (sim_instr ge f bf a0 symtab ls symaddr m Hp Hlay Ha0 Hrange Hlen rs s o ins l S HPC Hi Hl Hops)
      as (rs' & s' & Hex & Hst & Hs & Hr).
    exists rs', m, s'. split; [exact Hex | split; [exact Hst | split; [exact Hs | eapply mrel_rdb; eassumption]]].
  - destruct (nextaddr f bf a0 symaddr Hlen o ins Hi) as [Hn1 Hn2].
    pose proof S as S0.
    destruct ins; simpl in Hops; try (exfalso; exact Hops).
    + (* Paddw : pointeur + entier *)
      destruct Hops as (b & o1 & k & Hr1 & Hr2 & Hlin).
      rewrite expand_add in Hl. inversion Hl. subst l.
      assert (H4: forall b0 o0, rs PC = Vptr b0 o0 -> addr b0 (Ptrofs.unsigned o0 + 1) = addr b0 (Ptrofs.unsigned o0) + 4 /\ Ptrofs.unsigned o0 + 1 < M32).
      { intros b0 o0 H. rewrite HPC in H. inversion H. subst. split; [|exact Hn2]. rewrite Hn1. unfold sz. simpl. lia. }
      destruct (sim_add_ptr addr Hp ge f m rs s rd rs1 rs2 b o1 k S0 Hr1 Hr2 Hlin H4) as (Hex & Hst & Hs).
      exists (nextinstr (rs#(IR rd) <- (Vptr b (Ptrofs.add o1 (Ptrofs.of_int k))))), m,
        (adv (setr s (rnum rd) (ZToReg (addr b (Ptrofs.unsigned (Ptrofs.add o1 (Ptrofs.of_int k))))))).
      split; [exact Hex | split; [intros Q; rewrite steps_one; apply Hst | split; [exact Hs |]]].
      apply mrel_adv. apply mrel_setr; [pose proof (rnum_small rd); unfold MB; lia | exact M].
    + (* Plbu *)
      destruct ofs as [n|? ?]; [|exfalso; exact Hops].
      destruct Hops as (b & o1 & k & Hra & Hld & Hlin).
      cbn [expand ofs_val_e bind] in Hl. inversion Hl. subst l.
      assert (H4: forall b0 o0, rs PC = Vptr b0 o0 -> addr b0 (Ptrofs.unsigned o0 + 1) = addr b0 (Ptrofs.unsigned o0) + 4 /\ Ptrofs.unsigned o0 + 1 < M32).
      { intros b0 o0 H. rewrite HPC in H. inversion H. subst. split; [|exact Hn2]. rewrite Hn1. unfold sz. simpl. lia. }
      destruct (sim_lbu addr Hp ge f m rs s rd ra n b o1 k S0 M Hra Hld Hlin H4) as (Hex & Hst & Hs).
      rewrite (signed_s32 Hp n) in Hst.
      exists (nextinstr (rs#(IR rd) <- (Vint k))), m, (adv (setr s (rnum rd) (ZToReg (Int.unsigned k)))).
      split; [exact Hex | split; [intros Q; rewrite steps_one; apply Hst | split; [exact Hs |]]].
      apply mrel_adv. apply mrel_setr; [pose proof (rnum_small rd); unfold MB; lia | exact M].
    + (* Psw *)
      destruct ofs as [n|? ?]; [|exfalso; exact Hops].
      destruct Hops as (b & o1 & Hra & Hlin & Hrng & Hsep & [(v & m' & Hv & Hst) | [(bv & ov & m' & Hv & Hst) | (m' & Hv & Hst)]]).
      all: cbn [expand ofs_val_e bind] in Hl; inversion Hl; subst l.
      all: assert (H4: forall b0 o0, rs PC = Vptr b0 o0 -> addr b0 (Ptrofs.unsigned o0 + 1) = addr b0 (Ptrofs.unsigned o0) + 4 /\ Ptrofs.unsigned o0 + 1 < M32)
        by (intros b0 o0 H; rewrite HPC in H; inversion H; subst; split; [|exact Hn2]; rewrite Hn1; unfold sz; simpl; lia).
      * destruct (sim_sw addr Hp Hbe ge f m m' rs s ra rs0 n b o1 v S0 M Hra Hv Hst Hrng Hlin Hsep H4) as (Hex & Hst' & Hs & Hm).
        rewrite (signed_s32 Hp n) in Hst'.
        exists (nextinstr rs), m'. eexists.
        split; [exact Hex | split; [intros Q; rewrite steps_one; apply Hst' | split; [exact Hs | exact Hm]]].
      * destruct (sim_sw_ptr addr Hp ge f m m' rs s ra rs0 n b o1 bv ov S0 M Hra Hv Hst Hrng Hlin Hsep H4) as (Hex & Hst' & Hs & Hm).
        rewrite (signed_s32 Hp n) in Hst'.
        exists (nextinstr rs), m'. eexists.
        split; [exact Hex | split; [intros Q; rewrite steps_one; apply Hst' | split; [exact Hs | exact Hm]]].
      * destruct (sim_sw_undef addr Hp ge f m m' rs s ra rs0 n b o1 S0 M Hra Hv Hst Hrng Hlin Hsep H4) as (Hex & Hst' & Hs & Hm).
        rewrite (signed_s32 Hp n) in Hst'.
        exists (nextinstr rs), m'. eexists.
        split; [exact Hex | split; [intros Q; rewrite steps_one; apply Hst' | split; [exact Hs | exact Hm]]].
    + (* Psw_a *)
      destruct ofs as [n|? ?]; [|exfalso; exact Hops].
      destruct Hops as (b & o1 & Hra & Hlin & Hrng & Hsep & [(v & m' & Hv & Hst) | [(bv & ov & m' & Hv & Hst) | (m' & Hv & Hst)]]).
      all: cbn [expand ofs_val_e bind] in Hl; inversion Hl; subst l.
      all: assert (H4: forall b0 o0, rs PC = Vptr b0 o0 -> addr b0 (Ptrofs.unsigned o0 + 1) = addr b0 (Ptrofs.unsigned o0) + 4 /\ Ptrofs.unsigned o0 + 1 < M32)
        by (intros b0 o0 H; rewrite HPC in H; inversion H; subst; split; [|exact Hn2]; rewrite Hn1; unfold sz; simpl; lia).
      * destruct (many32_to_int32 m b _ (Vint v) m' Hst) as (mI & HI).
        destruct (sim_sw addr Hp Hbe ge f m mI rs s ra rs0 n b o1 v S0 M Hra Hv HI Hrng Hlin Hsep H4) as (Hex & Hst' & Hs & Hm).
        rewrite (signed_s32 Hp n) in Hst'.
        destruct (psw_a_of_psw addr Hp ge f m mI m' rs _ rs0 ra n b o1 (Vint v) Hra Hv HI Hst Hrng Hm) as (Hex2 & Hm2).
        exists (nextinstr rs), m'. eexists.
        split; [exact Hex2 | split; [intros Q; rewrite steps_one; apply Hst' | split; [exact Hs | exact Hm2]]].
      * destruct (many32_to_int32 m b _ (Vptr bv ov) m' Hst) as (mI & HI).
        destruct (sim_sw_ptr addr Hp ge f m mI rs s ra rs0 n b o1 bv ov S0 M Hra Hv HI Hrng Hlin Hsep H4) as (Hex & Hst' & Hs & Hm).
        rewrite (signed_s32 Hp n) in Hst'.
        destruct (psw_a_of_psw addr Hp ge f m mI m' rs _ rs0 ra n b o1 (Vptr bv ov) Hra Hv HI Hst Hrng Hm) as (Hex2 & Hm2).
        exists (nextinstr rs), m'. eexists.
        split; [exact Hex2 | split; [intros Q; rewrite steps_one; apply Hst' | split; [exact Hs | exact Hm2]]].
      * destruct (many32_to_int32 m b _ Vundef m' Hst) as (mI & HI).
        destruct (sim_sw_undef addr Hp ge f m mI rs s ra rs0 n b o1 S0 M Hra Hv HI Hrng Hlin Hsep H4) as (Hex & Hst' & Hs & Hm).
        rewrite (signed_s32 Hp n) in Hst'.
        destruct (psw_a_of_psw addr Hp ge f m mI m' rs _ rs0 ra n b o1 Vundef Hra Hv HI Hst Hrng Hm) as (Hex2 & Hm2).
        exists (nextinstr rs), m'. eexists.
        split; [exact Hex2 | split; [intros Q; rewrite steps_one; apply Hst' | split; [exact Hs | exact Hm2]]].
    + (* Pallocframe *)
      destruct Hops as (bsp & osp & m1 & stk & m2 & Hsp & Halloc & Hstore & Hrng & HstkA & Hlin & Hsep).
      cbn [expand] in Hl. inversion Hl. subst l.
      assert (H12: addr bf (Ptrofs.unsigned o + 1) = addr bf (Ptrofs.unsigned o) + 12 /\ Ptrofs.unsigned o + 1 < M32).
      { split; [|exact Hn2]. rewrite Hn1. unfold T8Link.sz. simpl. lia. }
      destruct (sim_allocframe addr Hp ge f m m1 m2 rs s sz pos bf o bsp osp stk S0 M HPC Hsp Halloc Hstore Hrng HstkA Hlin Hsep H12)
        as (Hex & Hst & Hs & Hm).
      rewrite (signed_s32 Hp pos) in Hst.
      exists (nextinstr (rs # (IR X30) <- (Vptr bsp osp) # (IR X2) <- (Vptr stk Ptrofs.zero) # (IR X31) <- Vundef)), m2. eexists.
      split; [exact Hex | split; [intros Q; exact (Hst Q) | split; [exact Hs | exact Hm]]].
Qed.

End Step.
