(** * T8 (lot L1, suite) : exécution CONCRÈTE du consommateur contre riscv-coq.

    Même méthode que T8Prod.v.  Programme : [main] = [code_main] de T8Consumer.v, [sys_recv] et [sys_yield] externes, aucune
    donnée.  État de départ « main appelée par un appelant » : [sp = Vptr bstk 0] (0x8000 = [__stack_top] de consumer.ld),
    [ra = Vptr bcrt 0] (0x300c, [_halt]), pas [Asm.initial_state].

    CHEMIN SUIVI : [sys_recv] rend [NO_MSG = 0xFFFFFFFF] ; le branchement [Pbeqw] est pris, l'écriture vers le port de sortie
    ([sw] à 0x1001200c, adresse [Vint] sans sens dans CompCert, décision L5) n'est PAS exécutée ; l'exécution va jusqu'au retour
    de [sys_yield].  L'autre branche (un message reçu) se termine sur cette écriture : elle est la BORNE de l'exécution, pas un
    théorème (le [sw] vers une adresse entière est bloquant dans [Asm.exec_instr]).

    CE QUE C'EST : [consumer_run_sim] ; [consumer_run_loop] conclut aussi [runx_ok ... rs0 m0 n R' mC] (R' est l'état d'arrivée
    d'une exécution de CompCert). CE QUE CE N'EST PAS : la branche avec message, le tour suivant de la boucle. *)

From Coq Require Import ZArith List Lia Bool String.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8Step t8.T8Run t8.T8Ext t8.T8Run2 t8.T8Consumer.
Require Import compcert.riscV.Machregs compcert.backend.Locations compcert.riscV.Conventions1.
Require Import compcert.lib.Coqlib compcert.lib.Integers compcert.common.AST compcert.common.Values
  compcert.common.Memdata compcert.common.Globalenvs compcert.common.Memory compcert.common.Events compcert.riscV.Asm.
Import ListNotations.
Local Open Scope Z_scope.
Open Scope string_scope.

Definition sig_recv := mksignature [Xint] Xint cc_default.
Definition sig_yield := mksignature [] Xvoid cc_default.
Definition ef_recv := EF_external "sys_recv" sig_recv.
Definition ef_yield := EF_external "sys_yield" sig_yield.

(** Blocs : main = 1, sys_recv = 2, sys_yield = 3, cadre de main = 4 ; blocs de l'appelant 100 (pile) et 101 (crt0). *)
Definition bmain : block := 1%positive.
Definition brecv : block := 2%positive.
Definition byield : block := 3%positive.
Definition bfr : block := 4%positive.
Definition bstk : block := 100%positive.
Definition bcrt : block := 101%positive.

Definition base (b: block) : Z :=
  if Pos.eqb b brecv then 12380 else if Pos.eqb b byield then 12400
  else if Pos.eqb b bstk then 32768 else if Pos.eqb b bcrt then 12300 else 32752.
Definition symaddr (b: block) (i: Z) : Z := base b + i.

Definition stub_dec (l: list Decode.Instruction) (a: Z) : Prop :=
  map (decode RV32IM) (words_from img (a - T8Consumer.base) (length l)) = l.
Lemma stub_recv_ok : stub_dec recv_code 12380. Proof. unfold stub_dec. vm_compute. reflexivity. Qed.
Lemma stub_yield_ok : stub_dec (void_code 0) 12400. Proof. unfold stub_dec. vm_compute. reflexivity. Qed.
Definition stubv (b: block) (k: Z) : Prop := b = byield /\ k = 0 /\ stub_dec (void_code 0) 12400.
Definition stubr (b: block) : Prop := b = brecv /\ stub_dec recv_code 12380.

Section Cons.
Variable Hp : Archi.ptr64 = false.

Definition fmain : function := mkfunction signature_main (code_main Hp).
Definition prog : Asm.program :=
  mkprogram [ (3%positive, Gfun (Internal fmain));
              (1%positive, Gfun (External ef_recv));
              (2%positive, Gfun (External ef_yield)) ]
            [3%positive] 3%positive.
Definition ge : genv := Genv.globalenv prog.

Lemma sym_recv : Genv.find_symbol ge 1%positive = Some brecv. Proof. vm_compute. reflexivity. Qed.
Lemma sym_yield : Genv.find_symbol ge 2%positive = Some byield. Proof. vm_compute. reflexivity. Qed.
Lemma fun_main : Genv.find_funct_ptr ge bmain = Some (Internal fmain). Proof. vm_compute. reflexivity. Qed.
Lemma fun_recv : Genv.find_funct_ptr ge brecv = Some (External ef_recv). Proof. vm_compute. reflexivity. Qed.
Lemma fun_yield : Genv.find_funct_ptr ge byield = Some (External ef_yield). Proof. vm_compute. reflexivity. Qed.
Lemma genv_next4 : Genv.genv_next ge = 4%positive. Proof. vm_compute. reflexivity. Qed.

Lemma init_mem_ex : exists m0, Genv.init_mem prog = Some m0.
Proof.
  apply Genv.init_mem_exists. intros id v Hin. simpl in Hin.
  destruct Hin as [E|[E|[E|[]]]]; discriminate.
Qed.

Notation addrf := (laddr bmain 12312 (code_main Hp) symaddr).

Section Mem0.
Variable m0 : mem.
Variable Hm0 : Genv.init_mem prog = Some m0.

Lemma nb0 : Mem.nextblock m0 = 4%positive.
Proof. rewrite <- (Genv.init_mem_genv_next prog Hm0). exact genv_next4. Qed.

Lemma perm0 b o k p : Mem.perm m0 b o k p -> (b = bmain \/ b = brecv \/ b = byield) /\ o = 0 /\ p = Nonempty.
Proof.
  intros H. pose proof (Mem.perm_valid_block _ _ _ _ _ H) as Hv. unfold Mem.valid_block in Hv. rewrite nb0 in Hv.
  assert (Hz: Z.pos b < 4) by exact Hv.
  assert (Hb: Z.pos b = 1 \/ Z.pos b = 2 \/ Z.pos b = 3) by (pose proof (Pos2Z.is_pos b); lia).
  destruct Hb as [E|[E|E]]; apply Pos2Z.inj in E; subst b.
  - destruct (Genv.init_mem_characterization_2 prog bmain fun_main Hm0) as [_ C].
    destruct (C _ _ _ H) as [-> ->]. split; [left; reflexivity | split; reflexivity].
  - destruct (Genv.init_mem_characterization_2 prog brecv fun_recv Hm0) as [_ C].
    destruct (C _ _ _ H) as [-> ->]. split; [right; left; reflexivity | split; reflexivity].
  - destruct (Genv.init_mem_characterization_2 prog byield fun_yield Hm0) as [_ C].
    destruct (C _ _ _ H) as [-> ->]. split; [right; right; reflexivity | split; reflexivity].
Qed.

(** Aucun octet n'est lisible dans [m0] : seules des fonctions (permission [Nonempty]) y sont. *)
Lemma load0 b o n : Mem.load Mint8unsigned m0 b o = Some (Vint n) -> False.
Proof.
  intros Hl. apply Mem.load_valid_access in Hl. pose proof (Mem.valid_access_perm _ _ _ _ Cur _ Hl) as Hp0.
  destruct (perm0 _ _ _ _ Hp0) as (_ & _ & E). discriminate E.
Qed.

Definition Sp (b: block) (o: Z) : Prop :=
  (b = bmain /\ o = 0) \/ (b = brecv /\ o = 0) \/ (b = byield /\ o = 0) \/ (b = bfr /\ 0 <= o < 16).
Definition Vinv (m: mem) : Prop := forall b o, Mem.perm m b o Cur Nonempty -> Sp b o.

Lemma Vinv0 : Vinv m0.
Proof.
  intros b o H. destruct (perm0 _ _ _ _ H) as [Hb [Ho _]]. unfold Sp.
  destruct Hb as [E|[E|E]]; subst; tauto.
Qed.

Lemma Vinv_alloc m m1 stk : Vinv m -> Mem.nextblock m = 4%positive -> Mem.alloc m 0 16 = (m1, stk) -> stk = bfr /\ Vinv m1.
Proof.
  intros V Hn Ha. pose proof (Mem.alloc_result _ _ _ _ _ Ha) as E. rewrite Hn in E. subst stk. split; [reflexivity|].
  intros b o H. pose proof (Mem.perm_alloc_inv _ _ _ _ _ Ha _ _ _ _ H) as Hi.
  revert Hi. unfold Sp, bfr. destruct (eq_block b 4%positive) as [->|N]; intros Hi.
  - cbn in Hi. right; right; right. split; [reflexivity | lia].
  - cbn in Hi. exact (V b o Hi).
Qed.

Lemma Vinv_store m m' c b o v : Vinv m -> Mem.store c m b o v = Some m' -> Vinv m'.
Proof. intros V H b' o' Hk. apply V. eapply Mem.perm_store_2; eauto. Qed.

Lemma laddr_other b i : b <> bmain -> addrf b i = symaddr b i.
Proof. intros N. unfold laddr. destruct (eq_block b bmain); [congruence | reflexivity]. Qed.
Lemma laddr_main0 : addrf bmain 0 = 12312.
Proof. unfold laddr. destruct (eq_block bmain bmain); [reflexivity | congruence]. Qed.

Ltac addr_norm :=
  repeat first [ rewrite laddr_main0
               | rewrite laddr_other by (unfold bmain, brecv, byield, bfr, bstk, bcrt; discriminate) ];
  cbv beta iota delta [symaddr base bmain brecv byield bfr bstk bcrt Pos.eqb].

Lemma sep_of m : Vinv m -> forall b1 o1 b2 o2, Mem.valid_pointer m b1 o1 = true -> Mem.valid_pointer m b2 o2 = true ->
  (b1, o1) <> (b2, o2) -> addrf b1 o1 mod 4294967296 <> addrf b2 o2 mod 4294967296.
Proof.
  intros V b1 o1 b2 o2 H1 H2 Hne.
  apply Mem.valid_pointer_nonempty_perm in H1. apply Mem.valid_pointer_nonempty_perm in H2.
  pose proof (V _ _ H1) as S1. pose proof (V _ _ H2) as S2. clear H1 H2 V.
  unfold Sp in S1, S2.
  destruct S1 as [(->&->)|[(->&->)|[(->&->)|(->&H)]]];
  destruct S2 as [(->&->)|[(->&->)|[(->&->)|(->&H')]]];
  addr_norm; intros Heq; repeat rewrite Z.mod_small in Heq by lia; first [ exfalso; lia | apply Hne; f_equal; lia ].
Qed.

(** * État de départ *)
Definition rs0 : regset :=
  ((Pregmap.init Vundef) # PC <- (Vptr bmain Ptrofs.zero)) # (IR X2) <- (Vptr bstk Ptrofs.zero) # (IR X1) <- (Vptr bcrt Ptrofs.zero).

Lemma rs0_ir r : rs0 (IR r) = if ireg_eq r X1 then Vptr bcrt Ptrofs.zero else if ireg_eq r X2 then Vptr bstk Ptrofs.zero else Vundef.
Proof.
  unfold rs0. destruct (ireg_eq r X1) as [->|N1].
  - rewrite Pregmap.gss. reflexivity.
  - rewrite Pregmap.gso by congruence. destruct (ireg_eq r X2) as [->|N2].
    + rewrite Pregmap.gss. reflexivity.
    + rewrite Pregmap.gso by congruence. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gi. reflexivity.
Qed.
Lemma rs0_pc : rs0 PC = Vptr bmain Ptrofs.zero.
Proof. unfold rs0. rewrite !Pregmap.gso by discriminate. rewrite Pregmap.gss. reflexivity. Qed.

Definition regs0 (x: Z) : W :=
  if Z.eqb x 1 then ZToReg 12300 else if Z.eqb x 2 then ZToReg 32768
  else if Z.leb (MB + 12288) x && Z.ltb x (MB + 12288 + Z.of_nat (length img)) then ZToReg (byte_at img (x - MB - 12288))
  else ZToReg 0.
Definition s0 : st := mkst regs0 (ZToReg 12312) (ZToReg 12312).

Lemma srel0 : srel addrf rs0 s0.
Proof.
  split; [|split].
  - intros r n H. rewrite rs0_ir in H. destruct (ireg_eq r X1); [discriminate|]. destruct (ireg_eq r X2); discriminate.
  - intros r b o H. rewrite rs0_ir in H. destruct (ireg_eq r X1) as [->|N1].
    + inversion H. subst. rewrite Ptrofs.unsigned_zero, laddr_other by (unfold bcrt, bmain; discriminate).
      unfold symaddr, base, bcrt, bstk, brecv, byield; simpl. reflexivity.
    + destruct (ireg_eq r X2) as [->|N2]; [|discriminate].
      inversion H. subst. rewrite Ptrofs.unsigned_zero, laddr_other by (unfold bstk, bmain; discriminate).
      unfold symaddr, base, bcrt, bstk, brecv, byield; simpl. reflexivity.
  - exists bmain, Ptrofs.zero. split; [exact rs0_pc|].
    rewrite Ptrofs.unsigned_zero, laddr_main0. reflexivity.
Qed.

Lemma mrel0 : mrel addrf m0 s0.
Proof. intros b o n Hl. exfalso. exact (load0 _ _ _ Hl). Qed.

(** Version de [srel0] pour tout état réduit [s] de mêmes [ra], [sp], [pc] que [s0] (lot a de EcallLink) ; [mrel0] vaut pour tout [s]. *)
Lemma srel0_gen s (H1 : getr s 1 = ZToReg 12300) (H2 : getr s 2 = ZToReg 32768) (Hpc : pc s = ZToReg 12312) : srel addrf rs0 s.
Proof.
  split; [|split].
  - intros r n H. rewrite rs0_ir in H. destruct (ireg_eq r X1); [discriminate|]. destruct (ireg_eq r X2); discriminate.
  - intros r b o H. rewrite rs0_ir in H. destruct (ireg_eq r X1) as [->|N1].
    + inversion H. subst. rewrite Ptrofs.unsigned_zero, laddr_other by (unfold bcrt, bmain; discriminate).
      unfold symaddr, base, bcrt, bstk, brecv, byield; simpl. exact H1.
    + destruct (ireg_eq r X2) as [->|N2]; [|discriminate].
      inversion H. subst. rewrite Ptrofs.unsigned_zero, laddr_other by (unfold bstk, bmain; discriminate).
      unfold symaddr, base, bcrt, bstk, brecv, byield; simpl. exact H2.
  - exists bmain, Ptrofs.zero. split; [exact rs0_pc|].
    rewrite Ptrofs.unsigned_zero, laddr_main0. exact Hpc.
Qed.

Lemma mrel0_any s : mrel addrf m0 s.
Proof. intros b o n Hl. exfalso. exact (load0 _ _ _ Hl). Qed.

(** * Mémoires et registres *)
Definition sto (m: mem) (b: block) (o: Z) (v: val) : mem :=
  match Mem.store Mint32 m b o v with Some m' => m' | None => m end.

Definition p0 : ptrofs := pofs Hp 0 eq_refl.
Definition p4 : ptrofs := pofs Hp 4 eq_refl.

Definition mA : mem := fst (Mem.alloc m0 0 16).
Definition mB : mem := sto mA bfr 0 (Vptr bstk Ptrofs.zero).
Definition mC : mem := sto mB bfr 4 (Vptr bcrt Ptrofs.zero).

Definition n0 : int := Int.add Int.zero (Int.repr 0).
Definition nm1 : int := Int.add Int.zero (Int.repr (-1)).

Definition Q0 : regset := rs0.
Definition Q1 : regset := nextinstr (Q0 # (IR X30) <- (Q0 (IR X2)) # (IR X2) <- (Vptr bfr Ptrofs.zero) # (IR X31) <- Vundef).
Definition Q2 : regset := nextinstr Q1.
Definition Q3 : regset := nextinstr Q2.
Definition Q4 : regset := nextinstr Q3.
Definition Q5 : regset := nextinstr (Q4 # (IR X10) <- (Val.add (Q4 ## X0) (Vint (Int.repr 0)))).
Definition Q6 : regset := (Q5 # PC <- (Genv.symbol_address ge 1%positive Ptrofs.zero)) # (IR X1) <- (Val.offset_ptr (Q5 PC) Ptrofs.one).
Definition Q7 : regset := (set_pair (loc_external_result (ef_sig ef_recv)) (Vint Int.mone) (undef_caller_save_regs Q6)) # PC <- (Q6 (IR X1)).
Definition Q8 : regset := nextinstr (Q7 # (IR X31) <- (Val.add (Q7 ## X0) (Vint (Int.repr (-1))))).
Definition Q9 : regset := Q8 # PC <- (Vptr bmain (Ptrofs.repr 13)).
Definition Q10 : regset := (Q9 # PC <- (Genv.symbol_address ge 2%positive Ptrofs.zero)) # (IR X1) <- (Val.offset_ptr (Q9 PC) Ptrofs.one).
Definition Qend : regset := (set_pair (loc_external_result (ef_sig ef_yield)) Vundef (undef_caller_save_regs Q10)) # PC <- (Q10 (IR X1)).

Lemma pu_zero p : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero p) = Ptrofs.unsigned p.
Proof. rewrite Ptrofs.add_zero_l. reflexivity. Qed.

Lemma alloc_eq : Mem.alloc m0 0 16 = (mA, bfr).
Proof.
  unfold mA. destruct (Mem.alloc m0 0 16) as [m1 b] eqn:E. simpl.
  pose proof (Mem.alloc_result _ _ _ _ _ E) as R. rewrite nb0 in R. subst b. reflexivity.
Qed.

Definition FPerm (m: mem) : Prop := forall o, 0 <= o < 16 -> Mem.perm m bfr o Cur Freeable.
Lemma FPerm_A : FPerm mA. Proof. intros o Ho. eapply Mem.perm_alloc_2; [exact alloc_eq | lia]. Qed.
Lemma store_ok m o v : FPerm m -> 0 <= o -> o + 4 <= 16 -> (4 | o) -> Mem.store Mint32 m bfr o v = Some (sto m bfr o v).
Proof.
  intros F H0 H1 Hd.
  destruct (Mem.valid_access_store m Mint32 bfr o v) as [m' E].
  - split; [|exact Hd]. intros x Hx. simpl in Hx. eapply Mem.perm_implies; [apply F; lia | constructor].
  - unfold sto. rewrite E. reflexivity.
Qed.
Lemma FPerm_sto m o v : FPerm m -> Mem.store Mint32 m bfr o v = Some (sto m bfr o v) -> FPerm (sto m bfr o v).
Proof. intros F E o' Ho. eapply Mem.perm_store_1; [exact E | apply F; exact Ho]. Qed.

Lemma st_B : Mem.store Mint32 mA bfr 0 (Vptr bstk Ptrofs.zero) = Some mB.
Proof. unfold mB. apply store_ok; try lia; [exact FPerm_A | exists 0; lia]. Qed.
Lemma FPerm_B : FPerm mB. Proof. unfold mB. apply FPerm_sto; [exact FPerm_A|]. exact st_B. Qed.
Lemma st_C : Mem.store Mint32 mB bfr 4 (Vptr bcrt Ptrofs.zero) = Some mC.
Proof. unfold mC. apply store_ok; try lia; [exact FPerm_B | exists 1; lia]. Qed.

Lemma Vinv_A : Vinv mA. Proof. destruct (Vinv_alloc m0 mA bfr Vinv0 nb0 alloc_eq) as [_ H]. exact H. Qed.
Lemma Vinv_B : Vinv mB. Proof. apply (Vinv_store mA mB Mint32 bfr 0 (Vptr bstk Ptrofs.zero) Vinv_A st_B). Qed.
Lemma Vinv_C : Vinv mC. Proof. apply (Vinv_store mB mC Mint32 bfr 4 (Vptr bcrt Ptrofs.zero) Vinv_B st_C). Qed.

Lemma lin b : b <> bmain -> forall z, (ZToReg (addrf b z) : W) = ZToReg (addrf b 0 + z).
Proof. intros N z. rewrite !laddr_other by exact N. unfold symaddr. f_equal. lia. Qed.

Lemma PCupd (rs: regset) r v : r <> PC -> (rs # r <- v) PC = rs PC.
Proof. intros N. apply Pregmap.gso. congruence. Qed.

Lemma pc_nx rs k k' : rs PC = Vptr bmain (Ptrofs.repr k) -> 0 <= k < 100 -> k' = k + 1 -> (nextinstr rs) PC = Vptr bmain (Ptrofs.repr k').
Proof.
  intros H Hk ->. unfold nextinstr. rewrite Pregmap.gss, H. simpl. f_equal.
  rewrite Ptrofs.add_unsigned. rewrite (ptrofs_uns_repr Hp k) by (unfold M32; lia). rewrite Ptrofs.unsigned_one. reflexivity.
Qed.
Ltac pcstep H := eapply pc_nx; [ repeat (rewrite PCupd by discriminate); exact H | lia | lia ].

Lemma padd1 k : 0 <= k < 100 -> Ptrofs.add (Ptrofs.repr k) Ptrofs.one = Ptrofs.repr (k+1).
Proof.
  intros Hk. rewrite Ptrofs.add_unsigned. rewrite (ptrofs_uns_repr Hp k) by (unfold M32; lia). rewrite Ptrofs.unsigned_one. reflexivity.
Qed.

Lemma PC0 : Q0 PC = Vptr bmain (Ptrofs.repr 0). Proof. unfold Q0. rewrite rs0_pc. reflexivity. Qed.
Lemma PC1 : Q1 PC = Vptr bmain (Ptrofs.repr 1). Proof. unfold Q1. pcstep PC0. Qed.
Lemma PC2 : Q2 PC = Vptr bmain (Ptrofs.repr 2). Proof. unfold Q2. pcstep PC1. Qed.
Lemma PC3 : Q3 PC = Vptr bmain (Ptrofs.repr 3). Proof. unfold Q3. pcstep PC2. Qed.
Lemma PC4 : Q4 PC = Vptr bmain (Ptrofs.repr 4). Proof. unfold Q4. pcstep PC3. Qed.
Lemma PC5 : Q5 PC = Vptr bmain (Ptrofs.repr 5). Proof. unfold Q5. pcstep PC4. Qed.

Lemma xos k rs m ins rs1 m1 n rs2 m2 :
  rs PC = Vptr bmain (Ptrofs.repr k) -> 0 <= k < 100 -> nth_error (code_main Hp) (Z.to_nat k) = Some ins ->
  (ops_ok ge addrf symtab rs ins \/ memops_ok addrf m rs ins) ->
  exec_instr ge fmain ins rs m = Next rs1 m1 ->
  runx_ok ge fmain bmain 12312 symtab symaddr stubv stubr rs1 m1 n rs2 m2 ->
  runx_ok ge fmain bmain 12312 symtab symaddr stubv stubr rs m (Datatypes.S n) rs2 m2.
Proof.
  intros HPC Hk Hn Hops Hex R.
  eapply XOS; [exact HPC | | exact Hops | exact Hex | exact R].
  rewrite (ptrofs_uns_repr Hp k) by (unfold M32; lia). exact Hn.
Qed.

Lemma R0_X2 : Q0 (IR X2) = Vptr bstk Ptrofs.zero. Proof. unfold Q0. rewrite rs0_ir. simpl. reflexivity. Qed.

Lemma step0 : exec_instr ge fmain (Pallocframe 16 p0) Q0 m0 = Next Q1 mB.
Proof.
  cbn [exec_instr]. rewrite alloc_eq. cbn [Val.offset_ptr]. unfold Mptr. rewrite Hp. cbn [Mem.storev].
  rewrite R0_X2. rewrite pu_zero. change (Ptrofs.unsigned p0) with 0.
  destruct (zle (0 + size_chunk Mint32) Ptrofs.modulus) as [_|C]; [|exfalso; rewrite (ptrofs_modulus32 Hp) in C; simpl in C; lia].
  rewrite st_B. reflexivity.
Qed.

Lemma add_zreg (x y: Z) : Utility.add (ZToReg x : W) (ZToReg y) = ZToReg (x + y).
Proof.
  unfold Utility.add. simpl.
  change (ZToReg x) with (Zmod.of_Z (2^32) x). change (ZToReg y) with (Zmod.of_Z (2^32) y).
  rewrite <- Zmod.of_Z_add. reflexivity.
Qed.
Lemma fr_ne : bfr <> bmain. Proof. unfold bfr, bmain; discriminate. Qed.

Lemma Q1_X1 : Q1 (IR X1) = Vptr bcrt Ptrofs.zero. Proof. reflexivity. Qed.
Lemma Q1_X2 : Q1 (IR X2) = Vptr bfr Ptrofs.zero. Proof. reflexivity. Qed.

Lemma h0 : memops_ok addrf m0 Q0 (Pallocframe 16 p0).
Proof.
  cbn [memops_ok]. exists bstk, Ptrofs.zero, mA, bfr, mB.
  split; [exact R0_X2|]. split; [exact alloc_eq|].
  split. { rewrite pu_zero. change (Ptrofs.unsigned p0) with 0. exact st_B. }
  split. { rewrite pu_zero. change (Ptrofs.unsigned p0) with 0. lia. }
  split.
  { rewrite Ptrofs.unsigned_zero. rewrite !laddr_other by (unfold bstk, bfr, bmain; discriminate).
    rewrite add_zreg. unfold symaddr, base, bfr, bstk, brecv, byield, bcrt, bmain. simpl. f_equal. }
  split; [apply lin; exact fr_ne|].
  exact (sep_of mA Vinv_A).
Qed.

Lemma h1 : memops_ok addrf mB Q1 (Psw X1 X2 (Ofsimm p4)).
Proof.
  cbn [memops_ok]. exists bfr, Ptrofs.zero. split; [exact Q1_X2|]. split; [apply lin; exact fr_ne|].
  split. { rewrite pu_zero. change (Ptrofs.unsigned p4) with 4. lia. }
  split; [exact (sep_of mB Vinv_B)|].
  right; left. exists bcrt, Ptrofs.zero, mC. split; [exact Q1_X1|].
  rewrite pu_zero. change (Ptrofs.unsigned p4) with 4. exact st_C.
Qed.

Lemma step1 : exec_instr ge fmain (Psw X1 X2 (Ofsimm p4)) Q1 mB = Next Q2 mC.
Proof.
  cbn [exec_instr]. unfold exec_store. cbn [eval_offset]. rewrite Q1_X2. cbn [Val.offset_ptr Mem.storev].
  rewrite pu_zero. change (Ptrofs.unsigned p4) with 4.
  change (Q1 X1) with (Q1 (IR X1)). rewrite Q1_X1.
  destruct (zle (4 + size_chunk Mint32) Ptrofs.modulus) as [_|C]; [|exfalso; rewrite (ptrofs_modulus32 Hp) in C; simpl in C; lia].
  rewrite st_C. reflexivity.
Qed.
Lemma step2 : exec_instr ge fmain (Pcfi_rel_offset (Int.repr 4)) Q2 mC = Next Q3 mC. Proof. reflexivity. Qed.
Lemma step3 : exec_instr ge fmain (Plabel 9%positive) Q3 mC = Next Q4 mC. Proof. reflexivity. Qed.
Lemma step4 : exec_instr ge fmain (Paddiw X10 X0 (Int.repr 0)) Q4 mC = Next Q5 mC. Proof. reflexivity. Qed.
Lemma step5 : exec_instr ge fmain (Pjal_s 1%positive signature_main) Q5 mC = Next Q6 mC. Proof. reflexivity. Qed.

Lemma h4 : ops_ok ge addrf symtab Q4 (Paddiw X10 X0 (Int.repr 0)).
Proof. cbn [ops_ok]. exists Int.zero. reflexivity. Qed.
Lemma h5 : ops_ok ge addrf symtab Q5 (Pjal_s 1%positive signature_main).
Proof.
  cbn [ops_ok]. exists brecv, 12380. split; [exact sym_recv|]. split; [reflexivity|].
  split. { rewrite laddr_other by (unfold brecv, bmain; discriminate). unfold symaddr, base, brecv. simpl. reflexivity. }
  split; [unfold M32; lia | reflexivity].
Qed.

Lemma symaddr_recv : Genv.symbol_address ge 1%positive Ptrofs.zero = Vptr brecv Ptrofs.zero.
Proof. unfold Genv.symbol_address. rewrite sym_recv. reflexivity. Qed.
Lemma symaddr_yield : Genv.symbol_address ge 2%positive Ptrofs.zero = Vptr byield Ptrofs.zero.
Proof. unfold Genv.symbol_address. rewrite sym_yield. reflexivity. Qed.

Lemma Q6_PC : Q6 PC = Vptr brecv Ptrofs.zero.
Proof. unfold Q6. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gss. exact symaddr_recv. Qed.
Lemma Q6_X1 : Q6 (IR X1) = Vptr bmain (Ptrofs.repr 6).
Proof. unfold Q6. rewrite Pregmap.gss. rewrite PC5. simpl. f_equal. rewrite (padd1 5) by lia. reflexivity. Qed.
Lemma Q5_X10 : Q5 (IR X10) = Vint n0. Proof. reflexivity. Qed.
Lemma Q6_X10 : Q6 (IR X10) = Vint n0. Proof. reflexivity. Qed.

Lemma addr_main6 : addrf bmain 6 = 12336.
Proof. unfold laddr. destruct (eq_block bmain bmain) as [_|C]; [|congruence]. vm_compute. reflexivity. Qed.
Lemma addr_main14 : addrf bmain 14 = 12364.
Proof. unfold laddr. destruct (eq_block bmain bmain) as [_|C]; [|congruence]. vm_compute. reflexivity. Qed.

Lemma args_recv : extcall_arguments Q6 mC (ef_sig ef_recv) [Vint n0].
Proof.
  unfold extcall_arguments.
  assert (E: loc_arguments (ef_sig ef_recv) = [One (R R10)]) by (vm_compute; reflexivity).
  rewrite E. constructor; [constructor; exact (extcall_arg_reg Q6 mC R10) |]. constructor.
Qed.
Lemma res_recv : loc_external_result (ef_sig ef_recv) = One (IR X10).
Proof. vm_compute. reflexivity. Qed.

Lemma PC7 : Q7 PC = Vptr bmain (Ptrofs.repr 6).
Proof. unfold Q7. rewrite Pregmap.gss. exact Q6_X1. Qed.
Lemma PC8 : Q8 PC = Vptr bmain (Ptrofs.repr 7). Proof. unfold Q8. pcstep PC7. Qed.
Lemma Q7_X10 : Q7 (IR X10) = Vint Int.mone.
Proof. unfold Q7. rewrite Pregmap.gso by discriminate. rewrite res_recv. cbn [set_pair]. rewrite Pregmap.gss. reflexivity. Qed.
Lemma Q8_X10 : Q8 (IR X10) = Vint Int.mone.
Proof. unfold Q8, nextinstr. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gso by discriminate. exact Q7_X10. Qed.
Lemma Q8_X31 : Q8 (IR X31) = Vint nm1. Proof. reflexivity. Qed.

Lemma h6 : ops_ok ge addrf symtab Q7 (Paddiw X31 X0 (Int.repr (-1))).
Proof. cbn [ops_ok]. exists Int.zero. reflexivity. Qed.
Lemma step6 : exec_instr ge fmain (Paddiw X31 X0 (Int.repr (-1))) Q7 mC = Next Q8 mC. Proof. reflexivity. Qed.

Lemma h7 : ops_ok ge addrf symtab Q8 (Pbeqw (X X10) (X X31) 2%positive).
Proof. cbn [ops_ok]. split; [exists Int.mone; exact Q8_X10 | exists nm1; exact Q8_X31]. Qed.
Lemma step7 : exec_instr ge fmain (Pbeqw (X X10) (X X31) 2%positive) Q8 mC = Next Q9 mC.
Proof.
  cbn [exec_instr]. change (Q8 ## (X X10)) with (Q8 (IR X10)). change (Q8 ## (X X31)) with (Q8 (IR X31)).
  rewrite Q8_X10, Q8_X31.
  assert (E: Val.cmpu_bool (Mem.valid_pointer mC) Ceq (Vint Int.mone) (Vint nm1) = Some true) by (vm_compute; reflexivity).
  rewrite E. unfold eval_branch, goto_label.
  assert (E2: label_pos 2%positive 0 (fn_code fmain) = Some 13) by (vm_compute; reflexivity).
  rewrite E2. rewrite PC8. reflexivity.
Qed.

Lemma PC9 : Q9 PC = Vptr bmain (Ptrofs.repr 13). Proof. unfold Q9. rewrite Pregmap.gss. reflexivity. Qed.

Lemma h13 : ops_ok ge addrf symtab Q9 (Pjal_s 2%positive signature_main).
Proof.
  cbn [ops_ok]. exists byield, 12400. split; [exact sym_yield|]. split; [reflexivity|].
  split. { rewrite laddr_other by (unfold byield, bmain; discriminate). unfold symaddr, base, byield, brecv. simpl. reflexivity. }
  split; [unfold M32; lia | reflexivity].
Qed.
Lemma step13 : exec_instr ge fmain (Pjal_s 2%positive signature_main) Q9 mC = Next Q10 mC. Proof. reflexivity. Qed.

Lemma Q10_PC : Q10 PC = Vptr byield Ptrofs.zero.
Proof. unfold Q10. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gss. exact symaddr_yield. Qed.
Lemma Q10_X1 : Q10 (IR X1) = Vptr bmain (Ptrofs.repr 14).
Proof. unfold Q10. rewrite Pregmap.gss. rewrite PC9. simpl. f_equal. rewrite (padd1 13) by lia. reflexivity. Qed.
Lemma args_yield : extcall_arguments Q10 mC (ef_sig ef_yield) [].
Proof.
  unfold extcall_arguments.
  assert (E: loc_arguments (ef_sig ef_yield) = []) by (vm_compute; reflexivity).
  rewrite E. constructor.
Qed.

Theorem consumer_runx (t1 t2: trace) (w: W)
  (Hext1 : external_call ef_recv ge [Vint n0] mC t1 (Vint Int.mone) mC)
  (Hext2 : external_call ef_yield ge [] mC t2 Vundef mC) :
  runx_ok ge fmain bmain 12312 symtab symaddr stubv stubr rs0 m0 11 Qend mC.
Proof.
  refine (xos 0 Q0 m0 (Pallocframe 16 p0) Q1 mB 10%nat Qend mC PC0 ltac:(lia) eq_refl (or_intror h0) step0 _).
  refine (xos 1 Q1 mB (Psw X1 X2 (Ofsimm p4)) Q2 mC 9%nat Qend mC PC1 ltac:(lia) eq_refl (or_intror h1) step1 _).
  refine (xos 2 Q2 mC (Pcfi_rel_offset (Int.repr 4)) Q3 mC 8%nat Qend mC PC2 ltac:(lia) eq_refl (or_introl I) step2 _).
  refine (xos 3 Q3 mC (Plabel 9%positive) Q4 mC 7%nat Qend mC PC3 ltac:(lia) eq_refl (or_introl I) step3 _).
  refine (xos 4 Q4 mC (Paddiw X10 X0 (Int.repr 0)) Q5 mC 6%nat Qend mC PC4 ltac:(lia) eq_refl (or_introl h4) step4 _).
  refine (xos 5 Q5 mC (Pjal_s 1%positive signature_main) Q6 mC 5%nat Qend mC PC5 ltac:(lia) eq_refl (or_introl h5) step5 _).
  refine (XOR ge fmain bmain 12312 symtab symaddr stubv stubr Q6 mC ef_recv [Vint n0] t1 brecv (Ptrofs.repr 6) Int.mone 4%nat Qend mC
            Q6_PC fun_recv args_recv res_recv Hext1 (conj eq_refl stub_recv_ok) Q6_X1 _ _ _).
  - rewrite (ptrofs_uns_repr Hp 6) by (unfold M32; lia). change (laddr bmain 12312 (fn_code fmain) symaddr bmain 6) with (addrf bmain 6). rewrite addr_main6. unfold M32. lia.
  - rewrite (ptrofs_uns_repr Hp 6) by (unfold M32; lia). change (laddr bmain 12312 (fn_code fmain) symaddr bmain 6) with (addrf bmain 6). rewrite addr_main6. reflexivity.
  - change (set_pair (One (IR X10)) (Vint Int.mone) (undef_caller_save_regs Q6)) with (set_pair (loc_external_result (ef_sig ef_recv)) (Vint Int.mone) (undef_caller_save_regs Q6)).
    refine (xos 6 Q7 mC (Paddiw X31 X0 (Int.repr (-1))) Q8 mC 3%nat Qend mC PC7 ltac:(lia) eq_refl (or_introl h6) step6 _).
    refine (xos 7 Q8 mC (Pbeqw (X X10) (X X31) 2%positive) Q9 mC 2%nat Qend mC PC8 ltac:(lia) eq_refl (or_introl h7) step7 _).
    refine (xos 13 Q9 mC (Pjal_s 2%positive signature_main) Q10 mC 1%nat Qend mC PC9 ltac:(lia) eq_refl (or_introl h13) step13 _).
    refine (XOV ge fmain bmain 12312 symtab symaddr stubv stubr Q10 mC ef_yield [] t2 byield (Ptrofs.repr 14) 0 w 0%nat Qend mC
            Q10_PC fun_yield args_yield Hext2 (conj eq_refl (conj eq_refl stub_yield_ok)) Q10_X1 _ _ _).
    + rewrite (ptrofs_uns_repr Hp 14) by (unfold M32; lia). change (laddr bmain 12312 (fn_code fmain) symaddr bmain 14) with (addrf bmain 14). rewrite addr_main14. unfold M32. lia.
    + rewrite (ptrofs_uns_repr Hp 14) by (unfold M32; lia). change (laddr bmain 12312 (fn_code fmain) symaddr bmain 14) with (addrf bmain 14). rewrite addr_main14. reflexivity.
    + exact (XO0 ge fmain bmain 12312 symtab symaddr stubv stubr Qend mC).
Qed.

(** Borne L5 (option A, écrite) : un [sw] dont le registre d adresse contient un entier est BLOQUANT dans [Asm.exec_instr] (Stuck).
    C est le cas de l écriture vers le port de sortie 0x1001200c du consommateur (adresse formée par [lui], valeur [Vint]) : la
    branche « message reçu » n a donc pas d exécution CompCert et n est pas un théorème de T8 ; elle reste hors périmètre. *)
Lemma sw_vint_stuck (ge: genv) (f: function) (rs: regset) (m: mem) (s: ireg) (a: ireg) (ofs: offset) (n: int) :
  rs a = Vint n -> exec_instr ge f (Psw s a ofs) rs m = Stuck.
Proof.
  intro H. cbn [exec_instr]. unfold exec_store. rewrite H. cbn. reflexivity.
Qed.

(** * Chemin « message reçu » : jusqu'à l'écriture vers le port, qui bloque (borne L5, option A)

    [sys_recv] rend un message [v <> NO_MSG] ; le branchement [Pbeqw] n'est pas pris ; [lui], [addi], [slli] forment l'adresse du
    port (0x1001200c, un [Vint]) et la donnée ; l'instruction suivante est le [sw] vers cette adresse, qui est bloquant dans
    [Asm.exec_instr] ([sw_vint_stuck]).  L'exécution de CompCert s'arrête donc ICI : ce qui suit (l'écriture vers le port et le
    reste de la boucle) n'a pas de sémantique CompCert.  Cet énoncé ne relie PAS cette exécution à riscv-coq (pas de [sim_runx]) :
    il dit seulement jusqu'où va l'exécution de CompCert et sur quelle instruction elle bloque. *)

Definition Qv7 (v: int) : regset := (set_pair (loc_external_result (ef_sig ef_recv)) (Vint v) (undef_caller_save_regs Q6)) # PC <- (Q6 (IR X1)).
Definition Qv8 (v: int) : regset := nextinstr ((Qv7 v) # (IR X31) <- (Val.add ((Qv7 v) ## X0) (Vint (Int.repr (-1))))).
Definition Qv9 (v: int) : regset := nextinstr (Qv8 v).
Definition Qv10 (v: int) : regset := nextinstr ((Qv9 v) # (IR X11) <- (Vint (Int.shl (Int.repr 65554) (Int.repr 12)))).
Definition Qv11 (v: int) : regset := nextinstr ((Qv10 v) # (IR X11) <- (Val.add ((Qv10 v) ## X11) (Vint (Int.repr 12)))).
Definition Qv12 (v: int) : regset := nextinstr ((Qv11 v) # (IR X12) <- (Val.shl ((Qv11 v) ## X10) (Vint (Int.repr 16)))).

Lemma PCv7 v : Qv7 v PC = Vptr bmain (Ptrofs.repr 6).
Proof. unfold Qv7. rewrite Pregmap.gss. exact Q6_X1. Qed.
Lemma PCv8 v : Qv8 v PC = Vptr bmain (Ptrofs.repr 7). Proof. unfold Qv8. pcstep (PCv7 v). Qed.
Lemma PCv9 v : Qv9 v PC = Vptr bmain (Ptrofs.repr 8). Proof. unfold Qv9. pcstep (PCv8 v). Qed.
Lemma PCv10 v : Qv10 v PC = Vptr bmain (Ptrofs.repr 9). Proof. unfold Qv10. pcstep (PCv9 v). Qed.
Lemma PCv11 v : Qv11 v PC = Vptr bmain (Ptrofs.repr 10). Proof. unfold Qv11. pcstep (PCv10 v). Qed.
Lemma PCv12 v : Qv12 v PC = Vptr bmain (Ptrofs.repr 11). Proof. unfold Qv12. pcstep (PCv11 v). Qed.

Lemma Qv7_X10 v : Qv7 v (IR X10) = Vint v.
Proof. unfold Qv7. rewrite Pregmap.gso by discriminate. rewrite res_recv. cbn [set_pair]. rewrite Pregmap.gss. reflexivity. Qed.
Lemma Qv8_X10 v : Qv8 v (IR X10) = Vint v.
Proof. unfold Qv8, nextinstr. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gso by discriminate. exact (Qv7_X10 v). Qed.
Lemma Qv8_X31 v : Qv8 v (IR X31) = Vint nm1.
Proof. unfold Qv8, nextinstr. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gss. reflexivity. Qed.
Lemma Qv10_X11 v : Qv10 v (IR X11) = Vint (Int.shl (Int.repr 65554) (Int.repr 12)).
Proof. unfold Qv10, nextinstr. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gss. reflexivity. Qed.
Lemma Qv10_X10 v : Qv10 v (IR X10) = Vint v.
Proof. unfold Qv10, nextinstr. repeat (rewrite Pregmap.gso by discriminate). unfold Qv9, nextinstr. repeat (rewrite Pregmap.gso by discriminate). exact (Qv8_X10 v). Qed.
Lemma Qv11_X11 v : Qv11 v (IR X11) = Vint (Int.add (Int.shl (Int.repr 65554) (Int.repr 12)) (Int.repr 12)).
Proof. unfold Qv11, nextinstr. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gss. cbn [Val.add]. change ((Qv10 v) ## (X X11)) with (Qv10 v (IR X11)). rewrite Qv10_X11. reflexivity. Qed.
Lemma Qv11_X10 v : Qv11 v (IR X10) = Vint v.
Proof. unfold Qv11, nextinstr. repeat (rewrite Pregmap.gso by discriminate). exact (Qv10_X10 v). Qed.
Lemma Qv12_X11 v : Qv12 v (IR X11) = Vint (Int.add (Int.shl (Int.repr 65554) (Int.repr 12)) (Int.repr 12)).
Proof. unfold Qv12, nextinstr. repeat (rewrite Pregmap.gso by discriminate). exact (Qv11_X11 v). Qed.

Lemma nm1_mone : nm1 = Int.mone.
Proof. pose proof (Int.eq_spec nm1 Int.mone) as H. assert (E: Int.eq nm1 Int.mone = true) by (vm_compute; reflexivity). rewrite E in H. exact H. Qed.

Lemma port_addr : Int.unsigned (Int.add (Int.shl (Int.repr 65554) (Int.repr 12)) (Int.repr 12)) = 268509196.
Proof. vm_compute. reflexivity. Qed.

Theorem consumer_msg_prefix (v: int) (Hv: Int.eq v Int.mone = false) (t1: trace)
  (Hext1 : external_call ef_recv ge [Vint n0] mC t1 (Vint v) mC) :
  runx_ok ge fmain bmain 12312 symtab symaddr stubv stubr rs0 m0 12 (Qv12 v) mC /\
  Qv12 v PC = Vptr bmain (Ptrofs.repr 11) /\
  Int.unsigned (Int.add (Int.shl (Int.repr 65554) (Int.repr 12)) (Int.repr 12)) = 268509196 /\
  exec_instr ge fmain (Psw X12 X11 (Ofsimm p0)) (Qv12 v) mC = Stuck.
Proof.
  split; [|split; [exact (PCv12 v)|split; [exact port_addr|]]].
  2: { apply (sw_vint_stuck ge fmain (Qv12 v) mC X12 X11 (Ofsimm p0) (Int.add (Int.shl (Int.repr 65554) (Int.repr 12)) (Int.repr 12))).
       exact (Qv12_X11 v). }
  refine (xos 0 Q0 m0 (Pallocframe 16 p0) Q1 mB 11%nat (Qv12 v) mC PC0 ltac:(lia) eq_refl (or_intror h0) step0 _).
  refine (xos 1 Q1 mB (Psw X1 X2 (Ofsimm p4)) Q2 mC 10%nat (Qv12 v) mC PC1 ltac:(lia) eq_refl (or_intror h1) step1 _).
  refine (xos 2 Q2 mC (Pcfi_rel_offset (Int.repr 4)) Q3 mC 9%nat (Qv12 v) mC PC2 ltac:(lia) eq_refl (or_introl I) step2 _).
  refine (xos 3 Q3 mC (Plabel 9%positive) Q4 mC 8%nat (Qv12 v) mC PC3 ltac:(lia) eq_refl (or_introl I) step3 _).
  refine (xos 4 Q4 mC (Paddiw X10 X0 (Int.repr 0)) Q5 mC 7%nat (Qv12 v) mC PC4 ltac:(lia) eq_refl (or_introl h4) step4 _).
  refine (xos 5 Q5 mC (Pjal_s 1%positive signature_main) Q6 mC 6%nat (Qv12 v) mC PC5 ltac:(lia) eq_refl (or_introl h5) step5 _).
  refine (XOR ge fmain bmain 12312 symtab symaddr stubv stubr Q6 mC ef_recv [Vint n0] t1 brecv (Ptrofs.repr 6) v 5%nat (Qv12 v) mC
            Q6_PC fun_recv args_recv res_recv Hext1 (conj eq_refl stub_recv_ok) Q6_X1 _ _ _).
  - rewrite (ptrofs_uns_repr Hp 6) by (unfold M32; lia). change (laddr bmain 12312 (fn_code fmain) symaddr bmain 6) with (addrf bmain 6). rewrite addr_main6. unfold M32. lia.
  - rewrite (ptrofs_uns_repr Hp 6) by (unfold M32; lia). change (laddr bmain 12312 (fn_code fmain) symaddr bmain 6) with (addrf bmain 6). rewrite addr_main6. reflexivity.
  - change (set_pair (One (IR X10)) (Vint v) (undef_caller_save_regs Q6)) with (set_pair (loc_external_result (ef_sig ef_recv)) (Vint v) (undef_caller_save_regs Q6)).
    change ((set_pair (loc_external_result (ef_sig ef_recv)) (Vint v) (undef_caller_save_regs Q6)) # PC <- (Q6 (IR X1))) with (Qv7 v).
    refine (xos 6 (Qv7 v) mC (Paddiw X31 X0 (Int.repr (-1))) (Qv8 v) mC 4%nat (Qv12 v) mC (PCv7 v) ltac:(lia) eq_refl (or_introl _) _ _).
    + cbn [ops_ok]. exists Int.zero. reflexivity.
    + reflexivity.
    + refine (xos 7 (Qv8 v) mC (Pbeqw (X X10) (X X31) 2%positive) (Qv9 v) mC 3%nat (Qv12 v) mC (PCv8 v) ltac:(lia) eq_refl (or_introl _) _ _).
      * cbn [ops_ok]. split; [exists v; exact (Qv8_X10 v) | exists nm1; exact (Qv8_X31 v)].
      * cbn [exec_instr]. change ((Qv8 v) ## (X X10)) with (Qv8 v (IR X10)). change ((Qv8 v) ## (X X31)) with (Qv8 v (IR X31)).
        rewrite (Qv8_X10 v), (Qv8_X31 v).
        assert (E: Val.cmpu_bool (Mem.valid_pointer mC) Ceq (Vint v) (Vint nm1) = Some false).
        { simpl. unfold Int.cmpu. rewrite nm1_mone. rewrite Hv. reflexivity. }
        rewrite E. unfold eval_branch. reflexivity.
      * refine (xos 8 (Qv9 v) mC (Pluiw X11 (Int.repr 65554)) (Qv10 v) mC 2%nat (Qv12 v) mC (PCv9 v) ltac:(lia) eq_refl (or_introl I) _ _).
        { reflexivity. }
        refine (xos 9 (Qv10 v) mC (Paddiw X11 (X X11) (Int.repr 12)) (Qv11 v) mC 1%nat (Qv12 v) mC (PCv10 v) ltac:(lia) eq_refl (or_introl _) _ _).
        { cbn [ops_ok]. exists (Int.shl (Int.repr 65554) (Int.repr 12)). exact (Qv10_X11 v). }
        { cbn [exec_instr]. change ((Qv10 v) ## (X X11)) with (Qv10 v (IR X11)). rewrite (Qv10_X11 v). reflexivity. }
        refine (xos 10 (Qv11 v) mC (Pslliw X12 (X X10) (Int.repr 16)) (Qv12 v) mC 0%nat (Qv12 v) mC (PCv11 v) ltac:(lia) eq_refl (or_introl _) _ _).
        { cbn [ops_ok]. split; [exists v; exact (Qv11_X10 v) | reflexivity]. }
        { cbn [exec_instr]. change ((Qv11 v) ## (X X10)) with (Qv11 v (IR X10)). rewrite (Qv11_X10 v). reflexivity. }
        exact (XO0 ge fmain bmain 12312 symtab symaddr stubv stubr (Qv12 v) mC).
Qed.

Lemma big_endian_false : Archi.big_endian = false.
Proof. vm_compute. reflexivity. Qed.

Theorem consumer_run_sim (t1 t2: trace)
  (Hext1 : external_call ef_recv ge [Vint n0] mC t1 (Vint Int.mone) mC)
  (Hext2 : external_call ef_yield ge [] mC t2 Vundef mC) :
  forall w : W, exists Ls : list seg,
    stepsSegs addrf Ls s0 (fun s2 => srel addrf Qend s2 /\ mrel addrf mC s2).
Proof.
  intros w. destruct (Consumer_main_link_hyps Hp) as (ls & L & Hlay & Hexp & Ha0 & Hlen & Hrange).
  destruct (sim_runx ge fmain bmain addr_main symtab ls L symaddr Hp big_endian_false Hlay Hexp Ha0 Hrange Hlen stubv stubr 11
              rs0 m0 Qend mC (consumer_runx t1 t2 w Hext1 Hext2)) as [Ls HLs].
  exists Ls. exact (HLs s0 srel0 mrel0).
Qed.

(** * Les tours suivants du consommateur (chemin « aucun message ») : un tour est un invariant ([PC] à l'étiquette 9) *)

Definition C5 (R: regset) : regset := nextinstr (R # (IR X10) <- (Val.add (R ## X0) (Vint (Int.repr 0)))).
Definition C6 (R: regset) : regset :=
  ((C5 R) # PC <- (Genv.symbol_address ge 1%positive Ptrofs.zero)) # (IR X1) <- (Val.offset_ptr ((C5 R) PC) Ptrofs.one).
Definition C7 (R: regset) : regset :=
  (set_pair (loc_external_result (ef_sig ef_recv)) (Vint Int.mone) (undef_caller_save_regs (C6 R))) # PC <- ((C6 R) (IR X1)).
Definition C8 (R: regset) : regset := nextinstr ((C7 R) # (IR X31) <- (Val.add ((C7 R) ## X0) (Vint (Int.repr (-1))))).
Definition C9 (R: regset) : regset := (C8 R) # PC <- (Vptr bmain (Ptrofs.repr 13)).
Definition C10 (R: regset) : regset :=
  ((C9 R) # PC <- (Genv.symbol_address ge 2%positive Ptrofs.zero)) # (IR X1) <- (Val.offset_ptr ((C9 R) PC) Ptrofs.one).
Definition C11 (R: regset) : regset :=
  (set_pair (loc_external_result (ef_sig ef_yield)) Vundef (undef_caller_save_regs (C10 R))) # PC <- ((C10 R) (IR X1)).
Definition C12 (R: regset) : regset := (C11 R) # PC <- (Vptr bmain (Ptrofs.repr 4)).

Section CTour.
Variable R : regset.
Hypothesis HR : R PC = Vptr bmain (Ptrofs.repr 4).

Lemma CPC5 : C5 R PC = Vptr bmain (Ptrofs.repr 5). Proof. unfold C5. pcstep HR. Qed.
Lemma CX10_5 : C6 R (IR X10) = Vint n0. Proof. reflexivity. Qed.
Lemma CPC6 : C6 R PC = Vptr brecv Ptrofs.zero.
Proof. unfold C6. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gss. exact symaddr_recv. Qed.
Lemma CX1_6 : C6 R (IR X1) = Vptr bmain (Ptrofs.repr 6).
Proof. unfold C6. rewrite Pregmap.gss. rewrite CPC5. simpl. f_equal. rewrite (padd1 5) by lia. reflexivity. Qed.
Lemma CPC7 : C7 R PC = Vptr bmain (Ptrofs.repr 6). Proof. unfold C7. rewrite Pregmap.gss. exact CX1_6. Qed.
Lemma CPC8 : C8 R PC = Vptr bmain (Ptrofs.repr 7). Proof. unfold C8. pcstep CPC7. Qed.
Lemma CX10_7 : C7 R (IR X10) = Vint Int.mone.
Proof. unfold C7. rewrite Pregmap.gso by discriminate. rewrite res_recv. cbn [set_pair]. rewrite Pregmap.gss. reflexivity. Qed.
Lemma CX10_8 : C8 R (IR X10) = Vint Int.mone.
Proof. unfold C8, nextinstr. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gso by discriminate. exact CX10_7. Qed.
Lemma CX31_8 : C8 R (IR X31) = Vint nm1. Proof. reflexivity. Qed.
Lemma CPC9 : C9 R PC = Vptr bmain (Ptrofs.repr 13). Proof. unfold C9. rewrite Pregmap.gss. reflexivity. Qed.
Lemma CPC10 : C10 R PC = Vptr byield Ptrofs.zero.
Proof. unfold C10. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gss. exact symaddr_yield. Qed.
Lemma CX1_10 : C10 R (IR X1) = Vptr bmain (Ptrofs.repr 14).
Proof. unfold C10. rewrite Pregmap.gss. rewrite CPC9. simpl. f_equal. rewrite (padd1 13) by lia. reflexivity. Qed.
Lemma CPC11 : C11 R PC = Vptr bmain (Ptrofs.repr 14). Proof. unfold C11. rewrite Pregmap.gss. exact CX1_10. Qed.
Lemma CPC12 : C12 R PC = Vptr bmain (Ptrofs.repr 4). Proof. unfold C12. rewrite Pregmap.gss. reflexivity. Qed.

Lemma cs4 : exec_instr ge fmain (Paddiw X10 X0 (Int.repr 0)) R mC = Next (C5 R) mC. Proof. reflexivity. Qed.
Lemma ch4 : ops_ok ge addrf symtab R (Paddiw X10 X0 (Int.repr 0)). Proof. cbn [ops_ok]. exists Int.zero. reflexivity. Qed.
Lemma ch5 : ops_ok ge addrf symtab (C5 R) (Pjal_s 1%positive signature_main).
Proof.
  cbn [ops_ok]. exists brecv, 12380. split; [exact sym_recv|]. split; [reflexivity|].
  split. { rewrite laddr_other by (unfold brecv, bmain; discriminate). unfold symaddr, base, brecv. simpl. reflexivity. }
  split; [unfold M32; lia | reflexivity].
Qed.
Lemma cs5 : exec_instr ge fmain (Pjal_s 1%positive signature_main) (C5 R) mC = Next (C6 R) mC. Proof. reflexivity. Qed.
Lemma cargs_recv : extcall_arguments (C6 R) mC (ef_sig ef_recv) [Vint n0].
Proof.
  unfold extcall_arguments.
  assert (E: loc_arguments (ef_sig ef_recv) = [One (Locations.R R10)]) by (vm_compute; reflexivity).
  rewrite E. constructor; [constructor; exact (extcall_arg_reg (C6 R) mC R10) |]. constructor.
Qed.
Lemma ch6 : ops_ok ge addrf symtab (C7 R) (Paddiw X31 X0 (Int.repr (-1))). Proof. cbn [ops_ok]. exists Int.zero. reflexivity. Qed.
Lemma cs6 : exec_instr ge fmain (Paddiw X31 X0 (Int.repr (-1))) (C7 R) mC = Next (C8 R) mC. Proof. reflexivity. Qed.
Lemma ch7 : ops_ok ge addrf symtab (C8 R) (Pbeqw (X X10) (X X31) 2%positive).
Proof. cbn [ops_ok]. split; [exists Int.mone; exact CX10_8 | exists nm1; exact CX31_8]. Qed.
Lemma cs7 : exec_instr ge fmain (Pbeqw (X X10) (X X31) 2%positive) (C8 R) mC = Next (C9 R) mC.
Proof.
  cbn [exec_instr]. change ((C8 R) ## (X X10)) with (C8 R (IR X10)). change ((C8 R) ## (X X31)) with (C8 R (IR X31)).
  rewrite CX10_8, CX31_8.
  assert (E: Val.cmpu_bool (Mem.valid_pointer mC) Ceq (Vint Int.mone) (Vint nm1) = Some true) by (vm_compute; reflexivity).
  rewrite E. unfold eval_branch, goto_label.
  assert (E2: label_pos 2%positive 0 (fn_code fmain) = Some 13) by (vm_compute; reflexivity).
  rewrite E2. rewrite CPC8. reflexivity.
Qed.
Lemma ch13 : ops_ok ge addrf symtab (C9 R) (Pjal_s 2%positive signature_main).
Proof.
  cbn [ops_ok]. exists byield, 12400. split; [exact sym_yield|]. split; [reflexivity|].
  split. { rewrite laddr_other by (unfold byield, bmain; discriminate). unfold symaddr, base, byield, brecv. simpl. reflexivity. }
  split; [unfold M32; lia | reflexivity].
Qed.
Lemma cs13 : exec_instr ge fmain (Pjal_s 2%positive signature_main) (C9 R) mC = Next (C10 R) mC. Proof. reflexivity. Qed.
Lemma cargs_yield : extcall_arguments (C10 R) mC (ef_sig ef_yield) [].
Proof.
  unfold extcall_arguments.
  assert (E: loc_arguments (ef_sig ef_yield) = []) by (vm_compute; reflexivity).
  rewrite E. constructor.
Qed.
Lemma ch14 : ops_ok ge addrf symtab (C11 R) (Pj_l 9%positive). Proof. cbn [ops_ok]. exact I. Qed.
Lemma cs14 : exec_instr ge fmain (Pj_l 9%positive) (C11 R) mC = Next (C12 R) mC.
Proof.
  cbn [exec_instr]. unfold goto_label. rewrite CPC11.
  assert (E: label_pos 9%positive 0 (fn_code fmain) = Some 4) by (vm_compute; reflexivity).
  rewrite E. reflexivity.
Qed.

Lemma ctour t1 t2 (w: W)
  (Hext1 : external_call ef_recv ge [Vint n0] mC t1 (Vint Int.mone) mC)
  (Hext2 : external_call ef_yield ge [] mC t2 Vundef mC) n rs2 m2
  (K: runx_ok ge fmain bmain 12312 symtab symaddr stubv stubr (C12 R) mC n rs2 m2) :
  runx_ok ge fmain bmain 12312 symtab symaddr stubv stubr R mC (8 + n)%nat rs2 m2.
Proof.
  refine (xos 4 R mC _ (C5 R) mC (7+n)%nat rs2 m2 HR ltac:(lia) eq_refl (or_introl ch4) cs4 _).
  refine (xos 5 (C5 R) mC _ (C6 R) mC (6+n)%nat rs2 m2 CPC5 ltac:(lia) eq_refl (or_introl ch5) cs5 _).
  refine (XOR ge fmain bmain 12312 symtab symaddr stubv stubr (C6 R) mC ef_recv [Vint n0] t1 brecv (Ptrofs.repr 6) Int.mone (5+n)%nat rs2 m2
            CPC6 fun_recv cargs_recv res_recv Hext1 (conj eq_refl stub_recv_ok) CX1_6 _ _ _).
  - rewrite (ptrofs_uns_repr Hp 6) by (unfold M32; lia). change (laddr bmain 12312 (fn_code fmain) symaddr bmain 6) with (addrf bmain 6). rewrite addr_main6. unfold M32. lia.
  - rewrite (ptrofs_uns_repr Hp 6) by (unfold M32; lia). change (laddr bmain 12312 (fn_code fmain) symaddr bmain 6) with (addrf bmain 6). rewrite addr_main6. reflexivity.
  - refine (xos 6 (C7 R) mC _ (C8 R) mC (4+n)%nat rs2 m2 CPC7 ltac:(lia) eq_refl (or_introl ch6) cs6 _).
    refine (xos 7 (C8 R) mC _ (C9 R) mC (3+n)%nat rs2 m2 CPC8 ltac:(lia) eq_refl (or_introl ch7) cs7 _).
    refine (xos 13 (C9 R) mC _ (C10 R) mC (2+n)%nat rs2 m2 CPC9 ltac:(lia) eq_refl (or_introl ch13) cs13 _).
    refine (XOV ge fmain bmain 12312 symtab symaddr stubv stubr (C10 R) mC ef_yield [] t2 byield (Ptrofs.repr 14) 0 w (1+n)%nat rs2 m2
            CPC10 fun_yield cargs_yield Hext2 (conj eq_refl (conj eq_refl stub_yield_ok)) CX1_10 _ _ _).
    + rewrite (ptrofs_uns_repr Hp 14) by (unfold M32; lia). change (laddr bmain 12312 (fn_code fmain) symaddr bmain 14) with (addrf bmain 14). rewrite addr_main14. unfold M32. lia.
    + rewrite (ptrofs_uns_repr Hp 14) by (unfold M32; lia). change (laddr bmain 12312 (fn_code fmain) symaddr bmain 14) with (addrf bmain 14). rewrite addr_main14. reflexivity.
    + refine (xos 14 (C11 R) mC _ (C12 R) mC n rs2 m2 CPC11 ltac:(lia) eq_refl (or_introl ch14) cs14 _).
      exact K.
Qed.
End CTour.

Lemma cprelude n rs2 m2 (K: runx_ok ge fmain bmain 12312 symtab symaddr stubv stubr Q4 mC n rs2 m2) :
  runx_ok ge fmain bmain 12312 symtab symaddr stubv stubr rs0 m0 (4 + n)%nat rs2 m2.
Proof.
  refine (xos 0 Q0 m0 (Pallocframe 16 p0) Q1 mB (3+n)%nat rs2 m2 PC0 ltac:(lia) eq_refl (or_intror h0) step0 _).
  refine (xos 1 Q1 mB (Psw X1 X2 (Ofsimm p4)) Q2 mC (2+n)%nat rs2 m2 PC1 ltac:(lia) eq_refl (or_intror h1) step1 _).
  refine (xos 2 Q2 mC (Pcfi_rel_offset (Int.repr 4)) Q3 mC (1+n)%nat rs2 m2 PC2 ltac:(lia) eq_refl (or_introl I) step2 _).
  refine (xos 3 Q3 mC (Plabel 9%positive) Q4 mC n rs2 m2 PC3 ltac:(lia) eq_refl (or_introl I) step3 _).
  exact K.
Qed.

Lemma ctours (wf: nat -> W)
  (Hr : exists t, external_call ef_recv ge [Vint n0] mC t (Vint Int.mone) mC)
  (Hy : exists t, external_call ef_yield ge [] mC t Vundef mC) :
  forall (k c: nat) (R: regset), R PC = Vptr bmain (Ptrofs.repr 4) ->
   exists R', R' PC = Vptr bmain (Ptrofs.repr 4) /\ forall n rs2 m2,
     runx_ok ge fmain bmain 12312 symtab symaddr stubv stubr R' mC n rs2 m2 ->
     runx_ok ge fmain bmain 12312 symtab symaddr stubv stubr R mC (k * 8 + n)%nat rs2 m2.
Proof.
  destruct Hr as [t1 Hr]. destruct Hy as [t2 Hy].
  induction k as [|k IH]; intros c R HR.
  - exists R. split; [exact HR|]. intros n rs2 m2 K. exact K.
  - destruct (IH (Datatypes.S (Datatypes.S c)) (C12 R) (CPC12 R)) as (R2 & H2 & K2).
    exists R2. split; [exact H2|]. intros n rs2 m2 K.
    exact (ctour R HR t1 t2 (wf c) Hr Hy (k * 8 + n)%nat rs2 m2 (K2 n rs2 m2 K)).
Qed.

(** Nombre quelconque de tours du chemin « aucun message » : après le démarrage (4 pas) et [k] tours de 8 pas, l'état de CompCert est
    à l'étiquette 9 et le calcul de riscv-coq est en relation avec lui.  Le chemin avec message (écriture vers 0x1001200c) est exclu. *)
Theorem consumer_run_loop (wf: nat -> W)
  (Hr : exists t, external_call ef_recv ge [Vint n0] mC t (Vint Int.mone) mC)
  (Hy : exists t, external_call ef_yield ge [] mC t Vundef mC) (k: nat) :
  exists (R': regset) (Ls: list seg), R' PC = Vptr bmain (Ptrofs.repr 4) /\
    runx_ok ge fmain bmain 12312 symtab symaddr stubv stubr rs0 m0 (4 + (k * 8 + 0)) R' mC /\
    stepsSegs addrf Ls s0 (fun s2 => srel addrf R' s2 /\ mrel addrf mC s2).
Proof.
  destruct (ctours wf Hr Hy k 0%nat Q4 PC4) as (R' & HR & K).
  assert (Rn := cprelude (k * 8 + 0)%nat R' mC (K 0%nat R' mC (XO0 ge fmain bmain 12312 symtab symaddr stubv stubr R' mC))).
  destruct (Consumer_main_link_hyps Hp) as (ls & L & Hlay & Hexp & Ha0 & Hlen & Hrange).
  destruct (sim_runx ge fmain bmain addr_main symtab ls L symaddr Hp big_endian_false Hlay Hexp Ha0 Hrange Hlen stubv stubr
              (4 + (k * 8 + 0)) rs0 m0 R' mC Rn) as [Ls HLs].
  exists R', Ls. split; [exact HR | split; [exact Rn | exact (HLs s0 srel0 mrel0)]].
Qed.

End Mem0.

Theorem consumer_init_mem : exists m0, Genv.init_mem prog = Some m0.
Proof. exact init_mem_ex. Qed.

End Cons.
