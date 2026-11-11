(** * T8 : simulation par instruction entre l'Asm de CompCert et riscv-coq.

    Formes couvertes (toutes celles des deux programmes sauf [lbu], [sw]) :
    - registres : [Pmv], [Paddiw], [Paddw], [Pluiw], [Pslliw] contre [Addi], [Add], [Lui], [Slli] (relation [rel] : le
      registre de CompCert qui contient [Vint n] correspond au mot [ZToReg (Int.unsigned n)]) ;
    - compteur de programme : [Pj_l] contre [Jal x0], [Pbeqw] contre [Beq] (cas pris et non pris), [Pjal_s] contre
      [Jal ra], [Ploadsymbol] contre [Auipc] puis [Addi] (deux cycles).  Le [PC] de CompCert est un pointeur
      [Vptr b o] ; la relation [srel] le relie au [pc] de riscv-coq par une fonction d'adresses [addr] (bloc, décalage
      d'instruction -> adresse plate) que les lemmes prennent en paramètre.  Les hypothèses sur [addr] (une instruction
      de taille 1 avance de 4, [Ploadsymbol] de 8, l'adresse d'une étiquette est celle du saut) sont exactement ce que
      T8Validate.v calcule ([layout]) ; elles ne sont pas encore démontrées à partir de lui ;
    - les lemmes [expand_*] relient les instructions riscv-coq simulées à la spécification [expand] de T8Validate.v.

    CE QUE C'EST : [ExecuteI.execute], le même programme monadique que celui du dépôt, interprété par [run]/[step] sur une
    machine réduite aux registres, [pc] et [npc] (cycle de riscv-coq : [npc := pc + 4] au début, [setPC] écrit [npc],
    [pc := npc] à la fin ; [ia] rend faux toute autre primitive).  Alignement vérifié : un saut vers une adresse non
    multiple de 4 déclencherait une exception, exclue par hypothèse.
    CE QUE CE N'EST PAS : l'interprétation de MinimalMMIO / PrivPlatform utilisée par KHw (les actions de registres et
    de [pc] y sont celles de [ia], vérifié par lecture, pas par un lemme) ; la mémoire ([lbu], [sw] : mémoire à blocs) ;
    [ecall] (appel externe) ; les valeurs autres que [Vint] et [Vptr] ; le lien [addr] <-> [layout]. *)
From Coq Require Import ZArith List Lia.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import t8.T8Validate.
Require Import compcert.lib.Coqlib compcert.lib.Integers compcert.common.Values compcert.common.Globalenvs compcert.riscV.Asm.
Import ListNotations.
Local Open Scope Z_scope.

Notation W := (bits 32).
Notation M := (free.free (@riscv_primitive 32 _) (@primitive_result 32 _)).

(** Machine minimale : registres et pc seulement ; tout autre primitif (mémoire, CSR…) est impossible ici. *)
Record st := mkst { regs : Z -> W; pc : W; npc : W }.

Definition setr (s: st) (r: Z) (v: W) : st :=
  if r =? 0 then s else mkst (fun x => if x =? r then v else regs s x) (pc s) (npc s).

Definition getr (s: st) (r: Z) : W := if r =? 0 then (ZToReg 0 : W) else regs s r.

(** Memoire plate d'octets, rangee dans la meme fonction que les registres, aux indices [MB + adresse] (les registres
    n'occupent que les indices 0..31 : [setr] et [getr] ne touchent pas a la memoire). *)
Definition MB : Z := 1099511627776.

Definition rdb (s: st) (a: W) : Z := Zmod.unsigned (regs s (MB + Zmod.unsigned a)).

Definition wrb (s: st) (idx v: Z) : st :=
  mkst (fun x => if x =? idx then (ZToReg v : W) else regs s x) (pc s) (npc s).

Definition baddr (A k: Z) : Z := MB + (A + k) mod 4294967296.

(** Ecriture d'un mot de 32 bits, petit-boutiste. *)
Definition storew (s: st) (a v: W) : st :=
  let A := Zmod.unsigned a in let V := Zmod.unsigned v in
  wrb (wrb (wrb (wrb s (baddr A 0) (V mod 256)) (baddr A 1) (V / 256 mod 256))
           (baddr A 2) (V / 65536 mod 256)) (baddr A 3) (V / 16777216 mod 256).

Definition ia (a: @riscv_primitive 32 _) : st -> (@primitive_result 32 _ a -> st -> Prop) -> Prop :=
  match a as a0 return st -> (@primitive_result 32 _ a0 -> st -> Prop) -> Prop with
  | GetRegister r => fun s P => P (getr s r) s
  | SetRegister r v => fun s P => P tt (setr s r v)
  | GetPC => fun s P => P (pc s) s
  | SetPC v => fun s P => P tt (mkst (regs s) (pc s) v)
  | LoadByte _ a => fun s P => P (Zmod.of_Z (2^8) (rdb s a)) s
  | StoreWord _ a v => fun s P => P tt (storew s a v)
  | _ => fun _ _ => False
  end.

Definition run {T} (m: M T) (s: st) (P: T -> st -> Prop) : Prop := free.interp ia m s P.

Lemma run_addi rd rs imm s P :
  run (@ExecuteI.execute M W _ _ _ _ (Addi rd rs imm)) s P =
  P tt (setr s rd (Utility.add (getr s rs) (ZToReg imm))).
Proof. reflexivity. Qed.

(** * Relation d'états : les registres entiers de CompCert (valeurs [Vint]) contre ceux de riscv-coq *)

Definition M32 : Z := 4294967296.

Lemma zreg_inj (x y: Z) : x mod M32 = y mod M32 -> (ZToReg x : W) = ZToReg y.
Proof. intros H. change (ZToReg x) with (Zmod.of_Z (2^32) x). change (ZToReg y) with (Zmod.of_Z (2^32) y).
  apply Zmod.of_Z_inj. exact H. Qed.

Lemma rnum_inj r1 r2 : rnum r1 = rnum r2 -> r1 = r2.
Proof. destruct r1, r2; simpl; intros; try reflexivity; discriminate. Qed.

Lemma rnum_pos r : rnum r =? 0 = false.
Proof. destruct r; reflexivity. Qed.

(** Un registre de CompCert qui contient [Vint n] correspond au mot [n] de riscv-coq. *)
Definition rel (rs: regset) (s: st) : Prop :=
  forall r n, rs (IR r) = Vint n -> getr s (rnum r) = ZToReg (Int.unsigned n).

Lemma rel_get0 rs s (R: rel rs s) r0 n : rs##r0 = Vint n -> getr s (r0num r0) = ZToReg (Int.unsigned n).
Proof. destruct r0; simpl.
  - intros H. inversion H. subst. reflexivity.
  - apply R. Qed.

Lemma setr_eq s r v : setr s (rnum r) v = mkst (fun x => if x =? rnum r then v else regs s x) (pc s) (npc s).
Proof. unfold setr. rewrite rnum_pos. reflexivity. Qed.

Lemma setr_get_same s r v : getr (setr s (rnum r) v) (rnum r) = v.
Proof. rewrite setr_eq. unfold getr. simpl. rewrite rnum_pos. rewrite Z.eqb_refl. reflexivity. Qed.

Lemma setr_get_other s r r' v : r <> r' -> getr (setr s (rnum r) v) (rnum r') = getr s (rnum r').
Proof. intros N. rewrite setr_eq. unfold getr. simpl. rewrite rnum_pos.
  destruct (rnum r' =? rnum r) eqn:E2; [apply Z.eqb_eq in E2; apply rnum_inj in E2; congruence | reflexivity]. Qed.
(** Une écriture de [Vint m] dans [rd] côté CompCert et du mot [m] dans [rd] côté riscv-coq conserve la relation. *)
Lemma rel_set rs s rd m (R: rel rs s) v :
  v = ZToReg (Int.unsigned m) ->
  rel (rs#(IR rd) <- (Vint m)) (setr s (rnum rd) v).
Proof.
  intros -> r n H. destruct (ireg_eq r rd).
  - subst. rewrite Pregmap.gss in H. inversion H. subst. apply setr_get_same.
  - rewrite Pregmap.gso in H by congruence. rewrite setr_get_other by congruence. apply R. exact H.
Qed.

(** * Simulation : [Paddiw] contre [Addi] *)

Lemma sim_addi ge f m rs s rd rs1 imm n P (R: rel rs s) (H: rs##rs1 = Vint n) :
  exists rs', exec_instr ge f (Paddiw rd rs1 imm) rs m = Next rs' m /\
  (run (@ExecuteI.execute M W _ _ _ _ (Addi (rnum rd) (r0num rs1) (Int.signed imm))) s P =
   P tt (setr s (rnum rd) (ZToReg (Int.unsigned (Int.add n imm))))) /\
  rel (rs#(IR rd) <- (Vint (Int.add n imm))) (setr s (rnum rd) (ZToReg (Int.unsigned (Int.add n imm)))).
Proof.
  eexists. split; [|split].
  - simpl. rewrite H. simpl. reflexivity.
  - rewrite run_addi. rewrite (rel_get0 rs s R rs1 n H). f_equal. f_equal.
    unfold Utility.add. simpl. 
    change (Zmod.add (ZToReg (Int.unsigned n)) (ZToReg (Int.signed imm))) with (Zmod.add (Zmod.of_Z (2^32) (Int.unsigned n)) (Zmod.of_Z (2^32) (Int.signed imm))).
    rewrite <- Zmod.of_Z_add. change (ZToReg _) with (Zmod.of_Z (2^32) (Int.unsigned (Int.add n imm))).
    apply Zmod.of_Z_inj. 
    apply Zbits.eqmod_mod_eq; [reflexivity|].
    change (Z.pow_pos 2 32) with Int.modulus.
    rewrite Int.add_unsigned.
    eapply Int.eqm_trans; [apply Int.eqm_add; [apply Int.eqm_refl | apply Int.eqm_signed_unsigned]|].
    apply Int.eqm_unsigned_repr.  - apply rel_set; [exact R|reflexivity].
Qed.
(** * [Pmv] contre [Addi rd, rs, 0] *)

Lemma run_add rd rs1 rs2 s P :
  run (@ExecuteI.execute M W _ _ _ _ (Decode.Add rd rs1 rs2)) s P =
  P tt (setr s rd (Utility.add (getr s rs1) (getr s rs2))).
Proof. reflexivity. Qed.

Lemma sim_mv ge f m rs s rd rs1 n P (R: rel rs s) (H: rs (IR rs1) = Vint n) :
  exists rs', exec_instr ge f (Pmv rd rs1) rs m = Next rs' m /\
  (run (@ExecuteI.execute M W _ _ _ _ (Addi (rnum rd) (rnum rs1) 0)) s P =
   P tt (setr s (rnum rd) (ZToReg (Int.unsigned n)))) /\
  rel (rs#(IR rd) <- (Vint n)) (setr s (rnum rd) (ZToReg (Int.unsigned n))).
Proof.
  eexists. split; [|split].
  - simpl. rewrite H. reflexivity.
  - rewrite run_addi. rewrite (R rs1 n H). f_equal. f_equal.
    unfold Utility.add. simpl.
    change (ZToReg 0) with (Zmod.of_Z (2^32) 0). rewrite <- Zmod.of_Z_add.
    apply Zmod.of_Z_inj. rewrite Z.add_0_r. reflexivity.
  - apply rel_set; [exact R|reflexivity].
Qed.

(** * [Paddw] contre [Add] *)

Lemma sim_add ge f m rs s rd rs1 rs2 n1 n2 P (R: rel rs s) (H1: rs##rs1 = Vint n1) (H2: rs##rs2 = Vint n2) :
  exists rs', exec_instr ge f (Paddw rd rs1 rs2) rs m = Next rs' m /\
  (run (@ExecuteI.execute M W _ _ _ _ (Decode.Add (rnum rd) (r0num rs1) (r0num rs2))) s P =
   P tt (setr s (rnum rd) (ZToReg (Int.unsigned (Int.add n1 n2))))) /\
  rel (rs#(IR rd) <- (Vint (Int.add n1 n2))) (setr s (rnum rd) (ZToReg (Int.unsigned (Int.add n1 n2)))).
Proof.
  eexists. split; [|split].
  - simpl. rewrite H1, H2. simpl. reflexivity.
  - rewrite run_add. rewrite (rel_get0 rs s R rs1 n1 H1), (rel_get0 rs s R rs2 n2 H2). f_equal. f_equal.
    unfold Utility.add. simpl.
    change (ZToReg (Int.unsigned n1)) with (Zmod.of_Z (2^32) (Int.unsigned n1)).
    change (ZToReg (Int.unsigned n2)) with (Zmod.of_Z (2^32) (Int.unsigned n2)).
    rewrite <- Zmod.of_Z_add. change (ZToReg _) with (Zmod.of_Z (2^32) (Int.unsigned (Int.add n1 n2))).
    apply Zmod.of_Z_inj. apply Zbits.eqmod_mod_eq; [reflexivity|].
    change (Z.pow_pos 2 32) with Int.modulus. rewrite Int.add_unsigned. apply Int.eqm_unsigned_repr.
  - apply rel_set; [exact R|reflexivity].
Qed.

(** * [Pluiw] contre [Lui] : [imm'] est la valeur déjà décalée que [expand] produit. *)

Lemma sim_lui ge f m rs s rd imm imm' P (R: rel rs s)
  (Himm: (Int.unsigned imm * 4096) mod M32 = imm' mod M32) :
  exists rs', exec_instr ge f (Pluiw rd imm) rs m = Next rs' m /\
  (run (@ExecuteI.execute M W _ _ _ _ (Lui (rnum rd) imm')) s P =
   P tt (setr s (rnum rd) (ZToReg (Int.unsigned (Int.shl imm (Int.repr 12)))))) /\
  rel (rs#(IR rd) <- (Vint (Int.shl imm (Int.repr 12)))) (setr s (rnum rd) (ZToReg (Int.unsigned (Int.shl imm (Int.repr 12))))).
Proof.
  eexists. split; [|split].
  - simpl. reflexivity.
  - cbn [run]. change (run (@ExecuteI.execute M W _ _ _ _ (Lui (rnum rd) imm')) s P) with (P tt (setr s (rnum rd) (ZToReg imm'))).
    f_equal. f_equal. apply zreg_inj. 
    unfold Int.shl. rewrite Int.unsigned_repr_eq. 
    assert (Int.unsigned (Int.repr 12) = 12) by reflexivity. rewrite H.
    rewrite Z.shiftl_mul_pow2 by lia. change (2^12) with 4096.
    change Int.modulus with M32. rewrite Z.mod_mod by (unfold M32; lia). symmetry; exact Himm.
  - apply rel_set; [exact R|reflexivity].
Qed.
(** * [Pslliw] contre [Slli] (décalage dans [0, 32)) *)

Lemma sim_slli ge f m rs s rd rs1 imm n P (R: rel rs s) (H: rs##rs1 = Vint n) (Hlt: Int.ltu imm Int.iwordsize = true) :
  exists rs', exec_instr ge f (Pslliw rd rs1 imm) rs m = Next rs' m /\
  (run (@ExecuteI.execute M W _ _ _ _ (Slli (rnum rd) (r0num rs1) (Int.unsigned imm))) s P =
   P tt (setr s (rnum rd) (ZToReg (Int.unsigned (Int.shl n imm))))) /\
  rel (rs#(IR rd) <- (Vint (Int.shl n imm))) (setr s (rnum rd) (ZToReg (Int.unsigned (Int.shl n imm)))).
Proof.
  eexists. split; [|split].
  - simpl. rewrite H. simpl. rewrite Hlt. reflexivity.
  - cbn [run].
    change (run (@ExecuteI.execute M W _ _ _ _ (Slli (rnum rd) (r0num rs1) (Int.unsigned imm))) s P)
      with (P tt (setr s (rnum rd) (@Utility.sll W _ (getr s (r0num rs1)) (Int.unsigned imm)))).
    rewrite (rel_get0 rs s R rs1 n H). f_equal. f_equal.
    unfold Utility.sll. simpl. unfold Zmod.slu.
    change (ZToReg (Int.unsigned n)) with (Zmod.of_Z (2^32) (Int.unsigned n)).
    change (ZToReg _) with (Zmod.of_Z (2^32) (Int.unsigned (Int.shl n imm))).
    apply Zmod.of_Z_inj. unfold Int.shl. rewrite Int.unsigned_repr_eq.
    rewrite Zmod.unsigned_of_Z. change Int.modulus with (2^32).
    pose proof (Int.unsigned_range imm) as Hr.
    rewrite Z.mod_mod by lia. rewrite !Z.shiftl_mul_pow2 by lia. rewrite Z.mul_mod_idemp_l by lia. reflexivity.
  - apply rel_set; [exact R|reflexivity].
Qed.
(** * Lien avec [expand] (T8Validate.v) : les instructions riscv-coq simulées sont celles que le validateur attend *)

Lemma expand_addi e pc rd rs imm :
  expand e pc (Paddiw rd rs imm) = Some [IInstruction (Addi (rnum rd) (r0num rs) (Int.signed imm))].
Proof. reflexivity. Qed.

Lemma expand_mv e pc rd rs : expand e pc (Pmv rd rs) = Some [IInstruction (Addi (rnum rd) (rnum rs) 0)].
Proof. reflexivity. Qed.

Lemma expand_add e pc rd rs1 rs2 :
  expand e pc (Paddw rd rs1 rs2) = Some [IInstruction (Decode.Add (rnum rd) (r0num rs1) (r0num rs2))].
Proof. reflexivity. Qed.

Lemma expand_slli e pc rd rs imm :
  expand e pc (Pslliw rd rs imm) = Some [IInstruction (Slli (rnum rd) (r0num rs) (Int.unsigned imm))].
Proof. reflexivity. Qed.

Lemma s32_mod n : (T8Validate.s32 n) mod M32 = n mod M32.
Proof.
  unfold T8Validate.s32. destruct (n mod 4294967296 >=? 2147483648) eqn:E.
  - replace (n mod 4294967296 - 4294967296) with (n mod 4294967296 + (-1) * 4294967296) by lia.
    unfold M32. rewrite Z.mod_add by lia. rewrite Z.mod_mod by lia. reflexivity.
  - unfold M32. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma expand_lui e pc rd imm :
  expand e pc (Pluiw rd imm) = Some [IInstruction (Lui (rnum rd) (T8Validate.s32 (Int.unsigned imm * 4096)))]
  /\ (Int.unsigned imm * 4096) mod M32 = (T8Validate.s32 (Int.unsigned imm * 4096)) mod M32.
Proof. split; [reflexivity | symmetry; apply s32_mod]. Qed.
(** * Compteur de programme *)

(** Cycle de riscv-coq : [startCycle] fixe [npc := pc + 4], [execute] lit [pc] et écrit [npc] par [setPC], [endCycleNormal]
    fait [pc := npc] (commentaire de MaterializeRiscvProgram.v). *)
Definition start (s: st) : st := mkst (regs s) (pc s) (Utility.add (pc s) (ZToReg 4)).
Definition fin (s: st) : st := mkst (regs s) (npc s) (npc s).
Definition step (i: InstructionI) (s: st) (P: st -> Prop) : Prop :=
  run (@ExecuteI.execute M W _ _ _ _ i) (start s) (fun _ s1 => P (fin s1)).

Lemma ptrofs_uns_repr (Hp: Archi.ptr64 = false) (z: Z) : 0 <= z < M32 -> Ptrofs.unsigned (Ptrofs.repr z) = z.
Proof. intros H. rewrite Ptrofs.unsigned_repr_eq, (ptrofs_modulus32 Hp). apply Z.mod_small. exact H. Qed.

Lemma remu_aligned (T: Z) : 0 <= T < M32 -> T mod 4 = 0 ->
  Utility.remu (ZToReg T : W) (ZToReg 4) = ZToReg 0.
Proof.
  intros H1 H2. unfold Utility.remu. simpl.
  change (ZToReg T) with (Zmod.of_Z (2^32) T). change (ZToReg 0) with (Zmod.of_Z (2^32) 0).
  transitivity (Zmod.of_Z (Z.pow_pos 2 32) (T mod 4)).
  - symmetry. apply (Zmod.of_Z_umod_small T 4); unfold M32 in H1; change (Z.pow_pos 2 32) with 4294967296; lia.
  - rewrite H2. reflexivity.
Qed.

Lemma step_jal0 s imm P
  (Hal: Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
  step (Jal 0 imm) s P = P (mkst (regs s) (Utility.add (pc s) (ZToReg imm)) (Utility.add (pc s) (ZToReg imm))).
Proof.
  unfold step, run. simpl.
  assert (E4: Zmod.unsigned (4 : Zmod (Z.pow_pos 2 32)) = 4) by reflexivity.
  unfold Utility.add in Hal. simpl in Hal.
  rewrite E4, Hal. simpl. reflexivity.
Qed.
(** * Relation complète : registres [Vint], registres pointeurs, compteur de programme *)

(** [addr b o] : adresse plate du décalage [o] du bloc [b] dans l'image liée (pour le bloc de code [bf], index d'instruction
    vers adresse ; deux instructions successives de taille 1 sont distantes de 4). *)
Definition relptr (addr: block -> Z -> Z) (rs: regset) (s: st) : Prop :=
  forall r b o, rs (IR r) = Vptr b o -> getr s (rnum r) = ZToReg (addr b (Ptrofs.unsigned o)).

Definition prel (addr: block -> Z -> Z) (rs: regset) (s: st) : Prop :=
  exists b o, rs PC = Vptr b o /\ pc s = ZToReg (addr b (Ptrofs.unsigned o)).

Definition srel addr rs s : Prop := rel rs s /\ relptr addr rs s /\ prel addr rs s.

Lemma getr_pc_indep s a b : getr (mkst (regs s) a b) = getr s.
Proof. reflexivity. Qed.

Lemma sim_j addr bf (Hp: Archi.ptr64 = false) ge f m rs s l pos o T
  (S: srel addr rs s) (HPC: rs PC = Vptr bf o) (Hl: label_pos l 0 (fn_code f) = Some pos)
  (Hpos: 0 <= pos < M32) (HT: addr bf pos = T) (HT0: 0 <= T < M32) (Hal: T mod 4 = 0) :
  exec_instr ge f (Pj_l l) rs m = Next (rs#PC <- (Vptr bf (Ptrofs.repr pos))) m /\
  (forall Q, step (Jal 0 (T - addr bf (Ptrofs.unsigned o))) s Q = Q (mkst (regs s) (ZToReg T) (ZToReg T))) /\
  srel addr (rs#PC <- (Vptr bf (Ptrofs.repr pos))) (mkst (regs s) (ZToReg T) (ZToReg T)).
Proof.
  destruct S as (R & RP & b' & o' & HPC' & Hpcs).
  rewrite HPC in HPC'. inversion HPC'. subst b' o'. clear HPC'.
  split; [|split].
  - simpl. unfold goto_label. rewrite Hl, HPC. reflexivity.
  - intros Q.
    assert (E: Utility.add (pc s) (ZToReg (T - addr bf (Ptrofs.unsigned o))) = ZToReg T).
    { rewrite Hpcs. unfold Utility.add. simpl.
      change (ZToReg _) with (Zmod.of_Z (2^32) (addr bf (Ptrofs.unsigned o))).
      change (ZToReg (T - _)) with (Zmod.of_Z (2^32) (T - addr bf (Ptrofs.unsigned o))).
      rewrite <- Zmod.of_Z_add. f_equal. lia. }
    rewrite step_jal0.
    + rewrite E. reflexivity.
    + rewrite E. change (ZToReg T) with (Zmod.of_Z (2^32) T). rewrite Zmod.unsigned_of_Z. rewrite (Z.mod_small T (2^32)) by (unfold M32 in HT0; change (2^32) with 4294967296; lia). exact Hal.
  - split; [|split].
    + intros r n H. rewrite Pregmap.gso in H by discriminate. apply R. exact H.
    + intros r b o0 H. rewrite Pregmap.gso in H by discriminate. apply RP. exact H.
    + exists bf, (Ptrofs.repr pos). rewrite Pregmap.gss. split; [reflexivity|]. simpl.
      rewrite (ptrofs_uns_repr Hp pos Hpos). rewrite HT. reflexivity.
Qed.
Definition adv (s: st) : st :=
  mkst (regs s) (Utility.add (pc s) (ZToReg 4)) (Utility.add (pc s) (ZToReg 4)).

Lemma rdb_adv x w : rdb (adv x) w = rdb x w.
Proof. reflexivity. Qed.

Lemma rdb_mkst x a b w : rdb (mkst (regs x) a b) w = rdb x w.
Proof. reflexivity. Qed.

Lemma rnum_small r : 0 <= rnum r < 32.
Proof. destruct r; simpl; lia. Qed.

Lemma rdb_setr s r v w : 0 <= r < MB -> rdb (setr s r v) w = rdb s w.
Proof.
  intros Hr. unfold rdb, setr. destruct (r =? 0); [reflexivity|].
  cbn [regs].
  assert (E: (MB + Zmod.unsigned w =? r) = false).
  { apply Z.eqb_neq. pose proof (Zmod.unsigned_range w). lia. }
  rewrite E. reflexivity.
Qed.

Lemma step_beq s a b imm P
  (Hal: Utility.reg_eqb (getr s a) (getr s b) = true ->
        Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
  step (Beq a b imm) s P =
  if Utility.reg_eqb (getr s a) (getr s b)
  then P (mkst (regs s) (Utility.add (pc s) (ZToReg imm)) (Utility.add (pc s) (ZToReg imm)))
  else P (adv s).
Proof.
  unfold step, run. simpl.
  assert (E4: Zmod.unsigned (4 : Zmod (Z.pow_pos 2 32)) = 4) by reflexivity.
  unfold Utility.reg_eqb in *. simpl in *.
  change (getr (start s) a) with (getr s a). change (getr (start s) b) with (getr s b).
  unfold when.
  lazymatch goal with |- context [Zmod.eqb ?x ?y] => destruct (Zmod.eqb x y) eqn:E end.
  - assert (Hal' := Hal). unfold Utility.add in Hal'. simpl in Hal'.
    assert (E': Zmod.eqb (getr s a) (getr s b) = true) by exact E.
    specialize (Hal' E'). simpl in E. rewrite E. rewrite E4, Hal'. simpl. reflexivity.
  - simpl in E. rewrite E. simpl. reflexivity.
Qed.
Lemma eqb_int (a b: int) : Zmod.eqb (ZToReg (Int.unsigned a) : W) (ZToReg (Int.unsigned b)) = Int.eq a b.
Proof.
  destruct (Int.eq a b) eqn:E.
  - pose proof (Int.eq_spec a b) as Sp. rewrite E in Sp. subst. apply Zmod.eqb_refl.
  - destruct (Zmod.eqb (ZToReg (Int.unsigned a) : W) (ZToReg (Int.unsigned b))) eqn:E2; [|reflexivity].
    apply Zmod.eqb_eq in E2. exfalso.
    assert (Hs: forall x: int, Zmod.unsigned (ZToReg (Int.unsigned x) : W) = Int.unsigned x).
    { intros x. change (ZToReg _) with (Zmod.of_Z (2^32) (Int.unsigned x)). rewrite Zmod.unsigned_of_Z.
      pose proof (Int.unsigned_range x) as R. apply Z.mod_small. change Int.modulus with (2^32) in R. exact R. }
    apply (f_equal Zmod.unsigned) in E2. rewrite !Hs in E2.
    unfold Int.eq in E. rewrite E2 in E. destruct (zeq (Int.unsigned b) (Int.unsigned b)); [discriminate | congruence].
Qed.
Lemma ptrofs_next_gen (Hp: Archi.ptr64 = false) o : Ptrofs.unsigned o + 1 < M32 -> Ptrofs.unsigned (Ptrofs.add o Ptrofs.one) = Ptrofs.unsigned o + 1.
Proof. intros H. rewrite Ptrofs.add_unsigned, Ptrofs.unsigned_one. apply ptrofs_uns_repr; [exact Hp|].
  pose proof (Ptrofs.unsigned_range o) as R. lia. Qed.
Lemma next_srel addr (Hp: Archi.ptr64 = false) rs0 rs1 s s2
  (Hpc: rs1 PC = rs0 PC) (Hs2: pc s2 = pc s) (R: rel rs1 s2) (RP: relptr addr rs1 s2) (Pr: prel addr rs0 s)
  (H4: forall b o, rs0 PC = Vptr b o -> addr b (Ptrofs.unsigned o + 1) = addr b (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  srel addr (nextinstr rs1) (adv s2).
Proof.
  split; [|split].
  - intros r n H. unfold nextinstr in H. rewrite Pregmap.gso in H by discriminate. apply R. exact H.
  - intros r b o H. unfold nextinstr in H. rewrite Pregmap.gso in H by discriminate. apply RP. exact H.
  - destruct Pr as (b & o & HPC & Hpcv). destruct (H4 b o HPC) as [Ha Hb].
    exists b, (Ptrofs.add o Ptrofs.one). unfold nextinstr. rewrite Pregmap.gss, Hpc, HPC. simpl. split; [reflexivity|].
    rewrite (ptrofs_next_gen Hp o Hb). unfold adv. simpl. rewrite Hs2, Hpcv, Ha. unfold Utility.add. simpl.
    change (ZToReg _) with (Zmod.of_Z (2^32) (addr b (Ptrofs.unsigned o))).
    change (ZToReg 4) with (Zmod.of_Z (2^32) 4). rewrite <- Zmod.of_Z_add. reflexivity.
Qed.
(** * [Pbeqw] contre [Beq] *)

Lemma sim_beq addr bf (Hp: Archi.ptr64 = false) ge f m rs s s1 s2 l pos o a b T
  (S: srel addr rs s) (HPC: rs PC = Vptr bf o) (H1: rs##s1 = Vint a) (H2: rs##s2 = Vint b)
  (Hl: label_pos l 0 (fn_code f) = Some pos) (Hpos: 0 <= pos < M32) (HT: addr bf pos = T) (HT0: 0 <= T < M32)
  (Hal: Int.eq a b = true -> T mod 4 = 0)
  (H4: addr bf (Ptrofs.unsigned o + 1) = addr bf (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exists rs' s', exec_instr ge f (Pbeqw s1 s2 l) rs m = Next rs' m /\
    (forall Q, step (Beq (r0num s1) (r0num s2) (T - addr bf (Ptrofs.unsigned o))) s Q = Q s') /\
    srel addr rs' s' /\ (forall w, rdb s' w = rdb s w).
Proof.
  pose proof S as S0. destruct S as (R & RP & b' & o' & HPC' & Hpcs).
  rewrite HPC in HPC'. inversion HPC'. subst b' o'. clear HPC'.
  assert (G: Utility.reg_eqb (getr s (r0num s1)) (getr s (r0num s2)) = Int.eq a b).
  { rewrite (rel_get0 rs s R s1 a H1), (rel_get0 rs s R s2 b H2). apply eqb_int. }
  destruct (Int.eq a b) eqn:Eab.
  - exists (rs#PC <- (Vptr bf (Ptrofs.repr pos))), (mkst (regs s) (ZToReg T) (ZToReg T)).
    split; [|split; [|split]].
    + simpl. rewrite H1, H2. simpl. unfold Val.cmpu_bool. simpl. unfold Int.cmpu. rewrite Eab.
      unfold eval_branch, goto_label. rewrite Hl, HPC. reflexivity.
    + intros Q.
      assert (E: Utility.add (pc s) (ZToReg (T - addr bf (Ptrofs.unsigned o))) = ZToReg T).
      { rewrite Hpcs. unfold Utility.add. simpl.
        change (ZToReg _) with (Zmod.of_Z (2^32) (addr bf (Ptrofs.unsigned o))).
        change (ZToReg (T - _)) with (Zmod.of_Z (2^32) (T - addr bf (Ptrofs.unsigned o))).
        rewrite <- Zmod.of_Z_add. f_equal. lia. }
      rewrite step_beq.
      * rewrite G, E. reflexivity.
      * intros _. rewrite E. change (ZToReg T) with (Zmod.of_Z (2^32) T). rewrite Zmod.unsigned_of_Z.
        rewrite (Z.mod_small T (2^32)) by (unfold M32 in HT0; change (2^32) with 4294967296; lia).
        exact (Hal eq_refl).
    + split; [|split].
      * intros r n H. rewrite Pregmap.gso in H by discriminate. apply R. exact H.
      * intros r b0 o0 H. rewrite Pregmap.gso in H by discriminate. apply RP. exact H.
      * exists bf, (Ptrofs.repr pos). rewrite Pregmap.gss. split; [reflexivity|]. simpl.
        rewrite (ptrofs_uns_repr Hp pos Hpos). rewrite HT. reflexivity.
    + intros w. reflexivity.
  - exists (nextinstr rs), (adv s). split; [|split; [|split]].
    + simpl. rewrite H1, H2. simpl. unfold Val.cmpu_bool. simpl. unfold Int.cmpu. rewrite Eab. reflexivity.
    + intros Q. rewrite step_beq.
      * rewrite G. reflexivity.
      * intros Hc. rewrite G in Hc. discriminate.
    + apply (next_srel addr Hp rs rs s s); try assumption; try reflexivity.
      * destruct S0 as (_ & _ & Pr). exact Pr.
      * intros b1 o1 H1'. rewrite HPC in H1'. inversion H1'. subst. exact H4.
    + intros w. apply rdb_adv.
Qed.
(** * [Pjal_s] contre [Jal ra] *)

Lemma step_jal s rd imm P
  (Hal: Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) :
  step (Jal rd imm) s P =
  P (mkst (regs (setr s rd (Utility.add (pc s) (ZToReg 4)))) (Utility.add (pc s) (ZToReg imm)) (Utility.add (pc s) (ZToReg imm))).
Proof.
  unfold step, run. simpl.
  assert (E4: Zmod.unsigned (4 : Zmod (Z.pow_pos 2 32)) = 4) by reflexivity.
  unfold Utility.add in Hal. simpl in Hal.
  rewrite E4, Hal. simpl. unfold setr. destruct (rd =? 0); reflexivity.
Qed.
Lemma sim_call addr (Hp: Archi.ptr64 = false) ge f m rs s sy sg o bf bs
  (S: srel addr rs s) (HPC: rs PC = Vptr bf o) (Hsym: Genv.find_symbol ge sy = Some bs)
  (HT0: 0 <= addr bs 0 < M32) (Hal: addr bs 0 mod 4 = 0)
  (H4: addr bf (Ptrofs.unsigned o + 1) = addr bf (Ptrofs.unsigned o) + 4 /\ Ptrofs.unsigned o + 1 < M32) :
  exec_instr ge f (Pjal_s sy sg) rs m =
    Next (rs#PC <- (Vptr bs Ptrofs.zero) # (IR X1) <- (Vptr bf (Ptrofs.add o Ptrofs.one))) m /\
  (forall Q, step (Jal (rnum X1) (addr bs 0 - addr bf (Ptrofs.unsigned o))) s Q =
     Q (mkst (regs (setr s (rnum X1) (Utility.add (pc s) (ZToReg 4)))) (ZToReg (addr bs 0)) (ZToReg (addr bs 0)))) /\
  srel addr (rs#PC <- (Vptr bs Ptrofs.zero) # (IR X1) <- (Vptr bf (Ptrofs.add o Ptrofs.one)))
       (mkst (regs (setr s (rnum X1) (Utility.add (pc s) (ZToReg 4)))) (ZToReg (addr bs 0)) (ZToReg (addr bs 0))).
Proof.
  destruct S as (R & RP & b' & o' & HPC' & Hpcs).
  rewrite HPC in HPC'. inversion HPC'. subst b' o'. clear HPC'.
  destruct H4 as [Ha Hb].
  assert (Hra: Utility.add (pc s) (ZToReg 4) = ZToReg (addr bf (Ptrofs.unsigned (Ptrofs.add o Ptrofs.one)))).
  { rewrite (ptrofs_next_gen Hp o Hb), Ha, Hpcs. unfold Utility.add. simpl.
    change (ZToReg _) with (Zmod.of_Z (2^32) (addr bf (Ptrofs.unsigned o))).
    change (ZToReg 4) with (Zmod.of_Z (2^32) 4). rewrite <- Zmod.of_Z_add. reflexivity. }
  assert (E: Utility.add (pc s) (ZToReg (addr bs 0 - addr bf (Ptrofs.unsigned o))) = ZToReg (addr bs 0)).
  { rewrite Hpcs. unfold Utility.add. simpl.
    change (ZToReg _) with (Zmod.of_Z (2^32) (addr bf (Ptrofs.unsigned o))).
    change (ZToReg (addr bs 0 - _)) with (Zmod.of_Z (2^32) (addr bs 0 - addr bf (Ptrofs.unsigned o))).
    rewrite <- Zmod.of_Z_add. f_equal. lia. }
  split; [|split].
  - simpl. unfold Genv.symbol_address. rewrite Hsym, HPC. simpl. reflexivity.
  - intros Q. rewrite step_jal.
    + rewrite E. reflexivity.
    + rewrite E. change (ZToReg (addr bs 0)) with (Zmod.of_Z (2^32) (addr bs 0)). rewrite Zmod.unsigned_of_Z.
      rewrite (Z.mod_small (addr bs 0) (2^32)) by (unfold M32 in HT0; change (2^32) with 4294967296; lia).
      exact Hal.
  - split; [|split].
    + intros r n H. destruct (ireg_eq r X1).
      * subst. rewrite Pregmap.gss in H. discriminate.
      * rewrite Pregmap.gso in H by congruence. rewrite Pregmap.gso in H by discriminate.
        rewrite getr_pc_indep. rewrite setr_get_other by congruence. apply R. exact H.
    + intros r b o0 H. destruct (ireg_eq r X1).
      * subst. rewrite Pregmap.gss in H. inversion H. subst. rewrite getr_pc_indep. rewrite setr_get_same. exact Hra.
      * rewrite Pregmap.gso in H by congruence. rewrite Pregmap.gso in H by discriminate.
        rewrite getr_pc_indep. rewrite setr_get_other by congruence. apply RP. exact H.    + exists bs, Ptrofs.zero. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gss. split; [reflexivity|]. simpl.
      rewrite Ptrofs.unsigned_zero. reflexivity.
Qed.
(** * [Ploadsymbol] contre [Auipc] puis [Addi] (deux cycles) *)

Lemma step_auipc s rd imm P :
  step (Auipc rd imm) s P = P (adv (setr s rd (Utility.add (ZToReg imm) (pc s)))).
Proof. unfold step, run. simpl. unfold adv, setr. destruct (rd =? 0); reflexivity. Qed.

Lemma step_addi s rd rs1 imm P :
  step (Addi rd rs1 imm) s P = P (adv (setr s rd (Utility.add (getr s rs1) (ZToReg imm)))).
Proof. unfold step, run. simpl. unfold adv, setr. destruct (rd =? 0); reflexivity. Qed.
Lemma getr_adv s r : getr (adv s) r = getr s r.
Proof. reflexivity. Qed.

Lemma pc_setr s r v : pc (setr s r v) = pc s.
Proof. unfold setr. destruct (r =? 0); reflexivity. Qed.

Definition lla_v1 (s: st) (hi: Z) : W := Utility.add (ZToReg hi : W) (pc s).
Definition lla_s (s: st) (rd: ireg) (hi lo: Z) : st :=
  adv (setr (adv (setr s (rnum rd) (lla_v1 s hi))) (rnum rd) (Utility.add (lla_v1 s hi) (ZToReg lo))).

Lemma sim_lla addr (Hp: Archi.ptr64 = false) ge f m rs s rd sy ofs o bf bs hi lo
  (S: srel addr rs s) (HPC: rs PC = Vptr bf o) (Hsym: Genv.find_symbol ge sy = Some bs)
  (Htarget: addr bf (Ptrofs.unsigned o) + hi + lo = addr bs (Ptrofs.unsigned ofs))
  (H8: addr bf (Ptrofs.unsigned o + 1) = addr bf (Ptrofs.unsigned o) + 8 /\ Ptrofs.unsigned o + 1 < M32) :
  exec_instr ge f (Ploadsymbol rd sy ofs) rs m = Next (nextinstr (rs#(IR rd) <- (Vptr bs ofs))) m /\
  (forall Q, step (Auipc (rnum rd) hi) s (fun s1 => step (Addi (rnum rd) (rnum rd) lo) s1 Q) = Q (lla_s s rd hi lo)) /\
  srel addr (nextinstr (rs#(IR rd) <- (Vptr bs ofs))) (lla_s s rd hi lo).
Proof.
  destruct S as (R & RP & b' & o' & HPC' & Hpcs).
  rewrite HPC in HPC'. inversion HPC'. subst b' o'. clear HPC'.
  destruct H8 as [Ha Hb].
  assert (Hv2: Utility.add (lla_v1 s hi) (ZToReg lo) = ZToReg (addr bs (Ptrofs.unsigned ofs))).
  { unfold lla_v1. rewrite Hpcs, <- Htarget. unfold Utility.add. simpl.
    change (ZToReg hi) with (Zmod.of_Z (2^32) hi). change (ZToReg lo) with (Zmod.of_Z (2^32) lo).
    change (ZToReg (addr bf _)) with (Zmod.of_Z (2^32) (addr bf (Ptrofs.unsigned o))).
    rewrite <- !Zmod.of_Z_add. apply zreg_inj. f_equal. f_equal. lia. }
  assert (Hpc2: pc (lla_s s rd hi lo) = ZToReg (addr bf (Ptrofs.unsigned (Ptrofs.add o Ptrofs.one)))).
  { unfold lla_s, adv. simpl. rewrite !pc_setr. rewrite (ptrofs_next_gen Hp o Hb), Ha, Hpcs. unfold Utility.add. simpl.
    change (ZToReg _) with (Zmod.of_Z (2^32) (addr bf (Ptrofs.unsigned o))).
    change (ZToReg 4) with (Zmod.of_Z (2^32) 4).
    rewrite <- !Zmod.of_Z_add. f_equal. lia. }
  split; [|split].
  - simpl. unfold Genv.symbol_address. rewrite Hsym. reflexivity.
  - intros Q. rewrite step_auipc, step_addi.
    unfold lla_s. f_equal.
    change (getr (adv (setr s (rnum rd) (lla_v1 s hi))) (rnum rd)) with (getr (setr s (rnum rd) (lla_v1 s hi)) (rnum rd)).
    rewrite getr_adv, setr_get_same. reflexivity.
  - split; [|split].
    + intros r n H. unfold nextinstr in H. rewrite Pregmap.gso in H by discriminate.
      destruct (ireg_eq r rd).
      * subst. rewrite Pregmap.gss in H. discriminate.
      * rewrite Pregmap.gso in H by congruence.
        unfold lla_s. change (getr (adv _) _) with (getr (setr (adv (setr s (rnum rd) (lla_v1 s hi))) (rnum rd) (Utility.add (lla_v1 s hi) (ZToReg lo))) (rnum r)).
        rewrite setr_get_other by congruence.
        change (getr (adv _) _) with (getr (setr s (rnum rd) (lla_v1 s hi)) (rnum r)).
        rewrite setr_get_other by congruence. apply R. exact H.
    + intros r b o0 H. unfold nextinstr in H. rewrite Pregmap.gso in H by discriminate.
      destruct (ireg_eq r rd).
      * subst. rewrite Pregmap.gss in H. inversion H. subst.
        unfold lla_s. change (getr (adv _) _) with (getr (setr (adv (setr s (rnum rd) (lla_v1 s hi))) (rnum rd) (Utility.add (lla_v1 s hi) (ZToReg lo))) (rnum rd)).
        rewrite setr_get_same. exact Hv2.
      * rewrite Pregmap.gso in H by congruence.
        unfold lla_s. change (getr (adv _) _) with (getr (setr (adv (setr s (rnum rd) (lla_v1 s hi))) (rnum rd) (Utility.add (lla_v1 s hi) (ZToReg lo))) (rnum r)).
        rewrite setr_get_other by congruence.
        change (getr (adv _) _) with (getr (setr s (rnum rd) (lla_v1 s hi)) (rnum r)).
        rewrite setr_get_other by congruence. apply RP. exact H.
    + exists bf, (Ptrofs.add o Ptrofs.one). unfold nextinstr. rewrite Pregmap.gss, Pregmap.gso by discriminate.
      rewrite HPC. simpl. split; [reflexivity | exact Hpc2].
Qed.
(** * Lien avec [expand] pour les formes à compteur de programme *)

Lemma expand_beq e pc a b l t : labs e l = Some t ->
  expand e pc (Pbeqw a b l) = Some [IInstruction (Beq (r0num a) (r0num b) (t - pc))].
Proof. intros H. simpl. rewrite H. reflexivity. Qed.

Lemma expand_j e pc l t : labs e l = Some t -> expand e pc (Pj_l l) = Some [IInstruction (Jal 0 (t - pc))].
Proof. intros H. simpl. rewrite H. reflexivity. Qed.

Lemma expand_call e pc sy sg t : syms e sy = Some t ->
  expand e pc (Pjal_s sy sg) = Some [IInstruction (Jal (rnum X1) (t - pc))].
Proof. intros H. simpl. rewrite H. reflexivity. Qed.

Lemma expand_lla e pc rd sy o a : syms e sy = Some a ->
  let d := a + T8Validate.s32 (Ptrofs.intval o) - pc in
  let hi := ((d + 2048) / 4096) * 4096 in
  expand e pc (Ploadsymbol rd sy o) = Some [IInstruction (Auipc (rnum rd) hi); IInstruction (Addi (rnum rd) (rnum rd) (d - hi))]
  /\ hi + (d - hi) = d.
Proof. intros H d hi. split; [simpl; rewrite H; reflexivity | lia]. Qed.