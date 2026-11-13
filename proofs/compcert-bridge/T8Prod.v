(** * T8 (lot L1, seconde moitié) : exécution CONCRÈTE du producteur contre riscv-coq.

    Le programme Asm est construit ici (main = [code_main] de T8Producer.v, [sys_send] et [sys_yield] externes, [msg] = les 21 octets
    contrôlés contre le binaire par [Producer_msg_data]) ; son [genv] est [Genv.globalenv], sa mémoire initiale [Genv.init_mem].
    L'état de départ n'est PAS [Asm.initial_state] (qui met [sp] et [ra] à [Vnullptr]) : c'est « main appelée par un appelant »,
    [sp = Vptr bstk 0] (bloc de pile de l'appelant, vide, adresse plate [__stack_top = 0x6000]) et [ra = Vptr bcrt 0]
    (adresse plate de [_halt], 0x200c), comme au démarrage du matériel (crt0.s).

    CE QUE C'EST : [producer_run_sim] ; les théorèmes de boucle ([producer_run_loop]) concluent aussi [runx_ok ... rs0 m0 n S' mD], donc S' est
    l'état d'arrivée d'une exécution de CompCert, et non un état quelconque ; ops_ok / memops_ok démontrés sur les valeurs réelles (aucune hypothèse de forme).
    CE QUE CE N'EST PAS : voir docs/t8-plan.md (la suite de l'exécution, l'instance de [external_functions_sem]). *)

From Coq Require Import ZArith List Lia Bool String.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8Step t8.T8Run t8.T8Ext t8.T8Run2 t8.T8Producer.
Require Import compcert.riscV.Machregs compcert.backend.Locations compcert.riscV.Conventions1.
Require Import compcert.lib.Coqlib compcert.lib.Integers compcert.common.AST compcert.common.Values
  compcert.common.Memdata compcert.common.Globalenvs compcert.common.Memory compcert.common.Events compcert.riscV.Asm.
Import ListNotations.
Local Open Scope Z_scope.
Open Scope string_scope.

Definition sig_send := mksignature [Xint; Xint] Xvoid cc_default.
Definition sig_yield := mksignature [] Xvoid cc_default.
Definition ef_send := EF_external "sys_send" sig_send.
Definition ef_yield := EF_external "sys_yield" sig_yield.
Definition msg_init : list init_data := map (fun z => Init_int8 (Int.repr z)) bytes_msg.

(** Blocs (ordre des définitions du programme : main = 1, msg = 2, sys_send = 3, sys_yield = 4, premier bloc alloué = 5 : le
    cadre de pile de main), blocs de l'appelant (pile 100, crt0 101). *)
Definition bmain : block := 1%positive.
Definition bmsg : block := 2%positive.
Definition bsend : block := 3%positive.
Definition byield : block := 4%positive.
Definition bfr : block := 5%positive.
Definition bstk : block := 100%positive.
Definition bcrt : block := 101%positive.

(** Placement plat : msg à 0x20a0, stubs aux adresses de T8Producer.symtab, pile de l'appelant à 0x6000, crt0/_halt à 0x200c,
    cadre de main sous [__stack_top] (0x6000 - 16). *)
Definition base (b: block) : Z :=
  if Pos.eqb b bmsg then 8352 else if Pos.eqb b bsend then 8304 else if Pos.eqb b byield then 8336
  else if Pos.eqb b bstk then 24576 else if Pos.eqb b bcrt then 8204 else 24560.
Definition symaddr (b: block) (i: Z) : Z := base b + i.

Section Prod.
Variable Hp : Archi.ptr64 = false.

Definition fmain : function := mkfunction signature_main (code_main Hp).
Definition prog : Asm.program :=
  mkprogram [ (4%positive, Gfun (Internal fmain));
              (1%positive, Gvar (mkglobvar tt msg_init true false));
              (2%positive, Gfun (External ef_send));
              (3%positive, Gfun (External ef_yield)) ]
            [4%positive] 4%positive.
Definition ge : genv := Genv.globalenv prog.

Lemma sym_main : Genv.find_symbol ge 4%positive = Some bmain. Proof. vm_compute. reflexivity. Qed.
Lemma sym_msg : Genv.find_symbol ge 1%positive = Some bmsg. Proof. vm_compute. reflexivity. Qed.
Lemma sym_send : Genv.find_symbol ge 2%positive = Some bsend. Proof. vm_compute. reflexivity. Qed.
Lemma sym_yield : Genv.find_symbol ge 3%positive = Some byield. Proof. vm_compute. reflexivity. Qed.
Lemma fun_main : Genv.find_funct_ptr ge bmain = Some (Internal fmain). Proof. vm_compute. reflexivity. Qed.
Lemma fun_send : Genv.find_funct_ptr ge bsend = Some (External ef_send). Proof. vm_compute. reflexivity. Qed.
Lemma fun_yield : Genv.find_funct_ptr ge byield = Some (External ef_yield). Proof. vm_compute. reflexivity. Qed.
Lemma genv_next5 : Genv.genv_next ge = 5%positive. Proof. vm_compute. reflexivity. Qed.

Lemma init_mem_ex : exists m0, Genv.init_mem prog = Some m0.
Proof.
  apply Genv.init_mem_exists. intros id v Hin. simpl in Hin.
  destruct Hin as [E|[E|[E|[E|[]]]]]; try discriminate.
  inversion E. subst v. split.
  - unfold msg_init. vm_compute. repeat first [exact I | apply Z.divide_1_l | split].
  - intros i o Hi. unfold msg_init in Hi. apply in_map_iff in Hi as (z & Hz & _). discriminate.
Qed.

Notation addrf := (laddr bmain 8216 (code_main Hp) symaddr).

(** * Octets d'un message d'init_data *)

Lemma lsid_bytes (ge0: genv) m b : forall (l: list Z) p,
  Genv.load_store_init_data ge0 m b p (map (fun z => Init_int8 (Int.repr z)) l) ->
  forall i, 0 <= i < Z.of_nat (length l) ->
  Mem.load Mint8unsigned m b (p + i) = Some (Vint (Int.zero_ext 8 (Int.repr (nth (Z.to_nat i) l 0)))).
Proof.
  induction l as [|z r IH]; intros p H i Hi; simpl in Hi; [lia|].
  simpl in H. destruct H as [H1 H2].
  destruct (Z.eq_dec i 0) as [->|Ne].
  - rewrite Z.add_0_r. simpl. exact H1.
  - specialize (IH (p+1) H2 (i-1) ltac:(lia)). replace (p + 1 + (i-1)) with (p+i) in IH by lia.
    replace (Z.to_nat i) with (Datatypes.S (Z.to_nat (i-1))) by lia. simpl. exact IH.
Qed.

Lemma zx8 z : 0 <= z < 256 -> Int.unsigned (Int.zero_ext 8 (Int.repr z)) = z.
Proof.
  intros H. rewrite Int.zero_ext_mod by (unfold Int.zwordsize; simpl; lia).
  rewrite Int.unsigned_repr by (unfold Int.max_unsigned; simpl; lia).
  rewrite two_p_equiv; simpl. apply Z.mod_small. lia.
Qed.

Lemma bytes_msg_range : Forall (fun z => 0 <= z < 256) bytes_msg.
Proof.
  apply Forall_forall. intros z Hz.
  assert (Hb: forallb (fun z => Z.leb 0 z && Z.ltb z 256) bytes_msg = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hb. specialize (Hb z Hz). apply andb_true_iff in Hb as [H1 H2].
  apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.
Lemma bytes_msg_len : length bytes_msg = 21%nat. Proof. reflexivity. Qed.
Lemma var_msg : Genv.find_var_info ge bmsg = Some (mkglobvar tt msg_init true false). Proof. vm_compute. reflexivity. Qed.
Lemma size_msg : init_data_list_size msg_init = 21. Proof. vm_compute. reflexivity. Qed.

Lemma msg_byte_range j : (j < 21)%nat -> 0 <= nth j bytes_msg 0 < 256.
Proof.
  intros Hj. apply (proj1 (Forall_forall _ _) bytes_msg_range). apply nth_In. rewrite bytes_msg_len. exact Hj.
Qed.

(** Les 21 octets de msg dans le binaire : [Producer_msg_data] (réexprimé par indice, vérifié par calcul). *)
Lemma img_msg : forall j, (j < 21)%nat -> byte_at img (8352 - 8192 + Z.of_nat j) = nth j bytes_msg 0.
Proof.
  intros j Hj. do 21 (destruct j as [|j]; [vm_compute; reflexivity|]). lia.
Qed.

(** * Faits sur la mémoire initiale [m0 = Genv.init_mem prog] *)

Section Mem0.
Variable m0 : mem.
Variable Hm0 : Genv.init_mem prog = Some m0.

Lemma nb0 : Mem.nextblock m0 = 5%positive.
Proof. rewrite <- (Genv.init_mem_genv_next prog Hm0). exact genv_next5. Qed.

Lemma perm0 b o k p : Mem.perm m0 b o k p ->
  ((b = bmain \/ b = bsend \/ b = byield) /\ o = 0 /\ p = Nonempty) \/ (b = bmsg /\ 0 <= o < 21 /\ perm_order Readable p).
Proof.
  intros H. pose proof (Mem.perm_valid_block _ _ _ _ _ H) as Hv. unfold Mem.valid_block in Hv. rewrite nb0 in Hv.
  assert (Hz: Z.pos b < 5) by exact Hv.
  assert (Hb: Z.pos b = 1 \/ Z.pos b = 2 \/ Z.pos b = 3 \/ Z.pos b = 4) by (pose proof (Pos2Z.is_pos b); lia).
  destruct Hb as [E|[E|[E|E]]]; apply Pos2Z.inj in E; subst b.
  - destruct (Genv.init_mem_characterization_2 prog bmain fun_main Hm0) as [_ C].
    destruct (C _ _ _ H) as [-> ->]. left. split; [left; reflexivity | split; reflexivity].
  - pose proof (Genv.init_mem_characterization prog bmsg var_msg Hm0) as (_ & C & _).
    destruct (C _ _ _ H) as [R P]. cbn [gvar_init] in R. rewrite size_msg in R. cbn [Genv.perm_globvar gvar_volatile gvar_readonly] in P. right. split; [reflexivity|]. split; [exact R | exact P].
  - destruct (Genv.init_mem_characterization_2 prog bsend fun_send Hm0) as [_ C].
    destruct (C _ _ _ H) as [-> ->]. left. split; [right; left; reflexivity | split; reflexivity].
  - destruct (Genv.init_mem_characterization_2 prog byield fun_yield Hm0) as [_ C].
    destruct (C _ _ _ H) as [-> ->]. left. split; [right; right; reflexivity | split; reflexivity].
Qed.

(** Un octet que CompCert peut lire dans [m0] est un octet du message. *)
Lemma load0 b o n : Mem.load Mint8unsigned m0 b o = Some (Vint n) ->
  b = bmsg /\ 0 <= o < 21 /\ Int.unsigned n = nth (Z.to_nat o) bytes_msg 0.
Proof.
  intros Hl. pose proof Hl as Hl0.
  apply Mem.load_valid_access in Hl. pose proof (Mem.valid_access_perm _ _ _ _ Cur _ Hl) as Hp0.
  destruct (perm0 _ _ _ _ Hp0) as [[_ [_ E]]|(Eb & Ho & Hord)].
  - exfalso. discriminate E.
  - subst b. split; [reflexivity|]. split; [exact Ho|].
    pose proof (Genv.init_mem_characterization prog bmsg var_msg Hm0) as (_ & _ & L & _).
    pose proof (L eq_refl) as L1. change (gvar_init _) with msg_init in L1. unfold msg_init in L1.
    pose proof (lsid_bytes ge m0 bmsg bytes_msg 0 L1 o ltac:(rewrite bytes_msg_len; simpl; lia)) as L2.
    rewrite Z.add_0_l in L2. rewrite Hl0 in L2. inversion L2. subst n.
    apply zx8. apply msg_byte_range. lia.
Qed.

(** Ensemble des pointeurs valides de toute mémoire de l'exécution. *)
Definition Sp (b: block) (o: Z) : Prop :=
  (b = bmain /\ o = 0) \/ (b = bsend /\ o = 0) \/ (b = byield /\ o = 0) \/ (b = bmsg /\ 0 <= o < 21) \/ (b = bfr /\ 0 <= o < 16).
Definition Vinv (m: mem) : Prop := forall b o, Mem.perm m b o Cur Nonempty -> Sp b o.

Lemma Vinv0 : Vinv m0.
Proof.
  intros b o H. destruct (perm0 _ _ _ _ H) as [[Hb [Ho _]]|(Eb & Ho)]; unfold Sp.
  - destruct Hb as [E|[E|E]]; subst; tauto.
  - subst. tauto.
Qed.

Lemma Vinv_alloc m m1 stk : Vinv m -> Mem.nextblock m = 5%positive -> Mem.alloc m 0 16 = (m1, stk) -> stk = bfr /\ Vinv m1.
Proof.
  intros V Hn Ha. pose proof (Mem.alloc_result _ _ _ _ _ Ha) as E. rewrite Hn in E. subst stk. split; [reflexivity|].
  intros b o H. pose proof (Mem.perm_alloc_inv _ _ _ _ _ Ha _ _ _ _ H) as Hi.
  revert Hi. unfold Sp, bfr. destruct (eq_block b 5%positive) as [->|N]; intros Hi.
  - cbn in Hi. right; right; right; right. split; [reflexivity | lia].
  - cbn in Hi. exact (V b o Hi).
Qed.

Lemma Vinv_store m m' c b o v : Vinv m -> Mem.store c m b o v = Some m' -> Vinv m'.
Proof. intros V H b' o' Hk. apply V. eapply Mem.perm_store_2; eauto. Qed.

Lemma laddr_other b i : b <> bmain -> addrf b i = symaddr b i.
Proof. intros N. unfold laddr. destruct (eq_block b bmain); [congruence | reflexivity]. Qed.

Lemma laddr_main0 : addrf bmain 0 = 8216.
Proof. unfold laddr. destruct (eq_block bmain bmain); [reflexivity | congruence]. Qed.

Ltac addr_norm :=
  repeat first [ rewrite laddr_main0
               | rewrite laddr_other by (unfold bmain, bsend, byield, bmsg, bfr, bstk, bcrt; discriminate) ];
  cbv beta iota delta [symaddr base bmain bsend byield bmsg bfr bstk bcrt Pos.eqb].

(** Séparation : deux pointeurs valides distincts ont des adresses plates distinctes (mod 2^32). *)
Lemma sep_of m : Vinv m -> forall b1 o1 b2 o2, Mem.valid_pointer m b1 o1 = true -> Mem.valid_pointer m b2 o2 = true ->
  (b1, o1) <> (b2, o2) -> addrf b1 o1 mod 4294967296 <> addrf b2 o2 mod 4294967296.
Proof.
  intros V b1 o1 b2 o2 H1 H2 Hne.
  apply Mem.valid_pointer_nonempty_perm in H1. apply Mem.valid_pointer_nonempty_perm in H2.
  pose proof (V _ _ H1) as S1. pose proof (V _ _ H2) as S2. clear H1 H2 V.
  unfold Sp in S1, S2.
  destruct S1 as [(->&->)|[(->&->)|[(->&->)|[(->&H)|(->&H)]]]];
  destruct S2 as [(->&->)|[(->&->)|[(->&->)|[(->&H')|(->&H')]]]];
  addr_norm; intros Heq; repeat rewrite Z.mod_small in Heq by lia; try first [ exfalso; lia | apply Hne; f_equal; lia ].

Qed.

(** * État de départ : « main appelée par un appelant » (PAS [Asm.initial_state] : sp et ra y sont [Vnullptr]) *)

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

(** Mémoire plate de départ : image du binaire chargée à 0x2000, plus les registres [ra = 0x200c] et [sp = 0x6000]. *)
Definition regs0 (x: Z) : W :=
  if Z.eqb x 1 then ZToReg 8204 else if Z.eqb x 2 then ZToReg 24576
  else if Z.leb (MB + 8192) x && Z.ltb x (MB + 8192 + Z.of_nat (length img)) then ZToReg (byte_at img (x - MB - 8192))
  else ZToReg 0.
Definition s0 : st := mkst regs0 (ZToReg 8216) (ZToReg 8216).

Lemma img_len : (181 <= length img)%nat. Proof. vm_compute. repeat constructor. Qed.

Lemma srel0 : srel addrf rs0 s0.
Proof.
  split; [|split].
  - intros r n H. rewrite rs0_ir in H. destruct (ireg_eq r X1); [discriminate|]. destruct (ireg_eq r X2); discriminate.
  - intros r b o H. rewrite rs0_ir in H. destruct (ireg_eq r X1) as [->|N1].
    + inversion H. subst. rewrite Ptrofs.unsigned_zero, laddr_other by (unfold bcrt, bmain; discriminate).
      unfold symaddr, base, bcrt, bstk, bmsg, bsend, byield; simpl. reflexivity.
    + destruct (ireg_eq r X2) as [->|N2]; [|discriminate].
      inversion H. subst. rewrite Ptrofs.unsigned_zero, laddr_other by (unfold bstk, bmain; discriminate).
      unfold symaddr, base, bcrt, bstk, bmsg, bsend, byield; simpl. reflexivity.
  - exists bmain, Ptrofs.zero. split; [exact rs0_pc|].
    rewrite Ptrofs.unsigned_zero, laddr_main0. reflexivity.
Qed.

Lemma mrel0 : mrel addrf m0 s0.
Proof.
  intros b o n Hl. destruct (load0 _ _ _ Hl) as (-> & Ho & Hn).
  rewrite laddr_other by (unfold bmsg, bmain; discriminate).
  unfold symaddr, base, bmsg. simpl Pos.eqb.
  unfold rdb. rewrite unsigned_zreg. rewrite (Z.mod_small (8352 + o) 4294967296) by lia.
  cbn [regs s0]. unfold s0, regs0. cbn [regs].
  assert (E1: Z.eqb (MB + (8352 + o)) 1 = false) by (apply Z.eqb_neq; unfold MB; lia).
  assert (E2: Z.eqb (MB + (8352 + o)) 2 = false) by (apply Z.eqb_neq; unfold MB; lia).
  rewrite E1, E2.
  pose proof img_len as HL. apply inj_le in HL.
  assert (E3: Z.leb (MB + 8192) (MB + (8352 + o)) && Z.ltb (MB + (8352 + o)) (MB + 8192 + Z.of_nat (length img)) = true).
  { apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
  rewrite E3.
  replace (MB + (8352 + o) - MB - 8192) with (8352 - 8192 + Z.of_nat (Z.to_nat o)) by lia.
  rewrite (img_msg (Z.to_nat o) ltac:(lia)).
  rewrite unsigned_zreg. rewrite Z.mod_small; [symmetry; exact Hn|].
  pose proof (msg_byte_range (Z.to_nat o) ltac:(lia)). lia.
Qed.

(** Versions de [srel0] / [mrel0] pour tout état réduit [s] qui a les mêmes [ra], [sp], [pc] et les mêmes octets du binaire que
    [s0] (lot a de EcallLink : [s] = état atteint après le crt0 depuis l'état utilisateur initial de la machine réelle). *)
Lemma srel0_gen s (H1 : getr s 1 = ZToReg 8204) (H2 : getr s 2 = ZToReg 24576) (Hpc : pc s = ZToReg 8216) : srel addrf rs0 s.
Proof.
  split; [|split].
  - intros r n H. rewrite rs0_ir in H. destruct (ireg_eq r X1); [discriminate|]. destruct (ireg_eq r X2); discriminate.
  - intros r b o H. rewrite rs0_ir in H. destruct (ireg_eq r X1) as [->|N1].
    + inversion H. subst. rewrite Ptrofs.unsigned_zero, laddr_other by (unfold bcrt, bmain; discriminate).
      unfold symaddr, base, bcrt, bstk, bmsg, bsend, byield; simpl. exact H1.
    + destruct (ireg_eq r X2) as [->|N2]; [|discriminate].
      inversion H. subst. rewrite Ptrofs.unsigned_zero, laddr_other by (unfold bstk, bmain; discriminate).
      unfold symaddr, base, bcrt, bstk, bmsg, bsend, byield; simpl. exact H2.
  - exists bmain, Ptrofs.zero. split; [exact rs0_pc|].
    rewrite Ptrofs.unsigned_zero, laddr_main0. exact Hpc.
Qed.

Lemma mrel0_gen s (Hb : forall k, 0 <= k < Z.of_nat (length img) -> rdb s (ZToReg (8192 + k)) = byte_at img k) : mrel addrf m0 s.
Proof.
  intros b o n Hl. destruct (load0 _ _ _ Hl) as (-> & Ho & Hn).
  rewrite laddr_other by (unfold bmsg, bmain; discriminate).
  unfold symaddr, base, bmsg. simpl Pos.eqb. cbv iota.
  pose proof img_len as HL. apply inj_le in HL.
  replace (8352 + o) with (8192 + (8352 - 8192 + Z.of_nat (Z.to_nat o))) by lia.
  rewrite (Hb (8352 - 8192 + Z.of_nat (Z.to_nat o)) ltac:(lia)).
  rewrite (img_msg (Z.to_nat o) ltac:(lia)).
  symmetry. exact Hn.
Qed.

(** * Mémoires et registres de l'exécution (formes copiées de [Asm.exec_instr]) *)

Definition sto (m: mem) (b: block) (o: Z) (v: val) : mem :=
  match Mem.store Mint32 m b o v with Some m' => m' | None => m end.

Definition p0 : ptrofs := pofs Hp 0 eq_refl.
Definition p4 : ptrofs := pofs Hp 4 eq_refl.
Definition p8 : ptrofs := pofs Hp 8 eq_refl.

Definition mA : mem := fst (Mem.alloc m0 0 16).
Definition mB : mem := sto mA bfr 0 (Vptr bstk Ptrofs.zero).
Definition mC : mem := sto mB bfr 4 (Vptr bcrt Ptrofs.zero).
(** [Psw_a] (sauvegarde de [s0]) : store [Many32], donc des fragments [Vundef] et non quatre [Undef]. *)
Definition stoM (m: mem) (b: block) (o: Z) (v: val) : mem :=
  match Mem.store Many32 m b o v with Some m' => m' | None => m end.
Definition mD : mem := stoM mC bfr 8 Vundef.

Definition kmsg : int := Int.zero_ext 8 (Int.repr 72).
Definition n0 : int := Int.add Int.zero (Int.repr 0).

Definition Q0 : regset := rs0.
Definition Q1 : regset := nextinstr (Q0 # (IR X30) <- (Q0 (IR X2)) # (IR X2) <- (Vptr bfr Ptrofs.zero) # (IR X31) <- Vundef).
Definition Q2 : regset := nextinstr Q1.
Definition Q3 : regset := nextinstr Q2.
Definition Q4 : regset := nextinstr Q3.
Definition Q5 : regset := nextinstr (Q4 # (IR X8) <- (Val.add (Q4 ## X0) (Vint (Int.repr 0)))).
Definition Q6 : regset := nextinstr Q5.
Definition Q7 : regset := nextinstr (Q6 # (IR X10) <- (Val.add (Q6 ## X0) (Vint (Int.repr 0)))).
Definition Q8 : regset := nextinstr (Q7 # (IR X11) <- (Genv.symbol_address ge 1%positive p0)).
Definition Q9 : regset := nextinstr (Q8 # (IR X13) <- (Val.add (Q8 ## (X X11)) (Q8 ## (X X8)))).
Definition Q10 : regset := nextinstr (Q9 # (IR X11) <- (Vint kmsg)).
Definition Q11 : regset := (Q10 # PC <- (Genv.symbol_address ge 2%positive Ptrofs.zero)) # (IR X1) <- (Val.offset_ptr (Q10 PC) Ptrofs.one).
Definition Qend : regset :=
  (set_pair (loc_external_result (ef_sig ef_send)) Vundef (undef_caller_save_regs Q11)) # PC <- (Q11 (IR X1)).

Lemma pu_zero p : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero p) = Ptrofs.unsigned p.
Proof. rewrite Ptrofs.add_zero_l. reflexivity. Qed.

Lemma alloc_eq : Mem.alloc m0 0 16 = (mA, bfr).
Proof.
  unfold mA. destruct (Mem.alloc m0 0 16) as [m1 b] eqn:E. simpl.
  pose proof (Mem.alloc_result _ _ _ _ _ E) as R. rewrite nb0 in R. subst b. reflexivity.
Qed.

Definition FPerm (m: mem) : Prop := forall o, 0 <= o < 16 -> Mem.perm m bfr o Cur Freeable.

Lemma FPerm_A : FPerm mA.
Proof. intros o Ho. eapply Mem.perm_alloc_2; [exact alloc_eq | lia]. Qed.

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
Proof.
  unfold mB. apply store_ok; try lia; [exact FPerm_A | exists 0; lia].
Qed.
Lemma FPerm_B : FPerm mB.
Proof. unfold mB. apply FPerm_sto; [exact FPerm_A|]. exact st_B. Qed.
Lemma st_C : Mem.store Mint32 mB bfr 4 (Vptr bcrt Ptrofs.zero) = Some mC.
Proof.
  unfold mC. apply store_ok; try lia; [exact FPerm_B | exists 1; lia].
Qed.
Lemma FPerm_C : FPerm mC.
Proof. unfold mC. apply FPerm_sto; [exact FPerm_B|]. exact st_C. Qed.
Lemma st_D : Mem.store Many32 mC bfr 8 Vundef = Some mD.
Proof.
  unfold mD, stoM.
  destruct (Mem.valid_access_store mC Many32 bfr 8 Vundef) as [m' E].
  - split; [|exists 2; simpl; lia]. intros x Hx. simpl in Hx. eapply Mem.perm_implies; [apply FPerm_C; lia | constructor].
  - rewrite E. reflexivity.
Qed.

Lemma Vinv_A : Vinv mA. Proof. destruct (Vinv_alloc m0 mA bfr Vinv0 nb0 alloc_eq) as [_ H]. exact H. Qed.
Lemma Vinv_B : Vinv mB. Proof. apply (Vinv_store mA mB Mint32 bfr 0 (Vptr bstk Ptrofs.zero) Vinv_A st_B). Qed.
Lemma Vinv_C : Vinv mC. Proof. apply (Vinv_store mB mC Mint32 bfr 4 (Vptr bcrt Ptrofs.zero) Vinv_B st_C). Qed.
Lemma Vinv_D : Vinv mD. Proof. apply (Vinv_store mC mD Many32 bfr 8 Vundef Vinv_C st_D). Qed.

Lemma lin b : b <> bmain -> forall z, (ZToReg (addrf b z) : W) = ZToReg (addrf b 0 + z).
Proof.
  intros N z. rewrite !laddr_other by exact N. unfold symaddr. f_equal. lia.
Qed.

(** Les octets de msg ne changent pas entre [m0] et [mD] (seul le cadre de pile est écrit). *)
Lemma load_mD o : Mem.load Mint8unsigned mD bmsg o = Mem.load Mint8unsigned m0 bmsg o.
Proof.
  assert (Hn: bmsg <> bfr) by (unfold bmsg, bfr; discriminate).
  rewrite (Mem.load_store_other _ _ _ _ _ _ st_D Mint8unsigned bmsg o (or_introl Hn)).
  rewrite (Mem.load_store_other _ _ _ _ _ _ st_C Mint8unsigned bmsg o (or_introl Hn)).
  rewrite (Mem.load_store_other _ _ _ _ _ _ st_B Mint8unsigned bmsg o (or_introl Hn)).
  apply (Mem.load_alloc_unchanged _ _ _ _ _ alloc_eq).
  unfold Mem.valid_block. rewrite nb0. unfold bmsg. exact eq_refl.
Qed.

Lemma load_msg0 : Mem.load Mint8unsigned mD bmsg 0 = Some (Vint kmsg).
Proof.
  rewrite load_mD.
  pose proof (Genv.init_mem_characterization prog bmsg var_msg Hm0) as (_ & _ & L & _).
  pose proof (L eq_refl) as L1. change (gvar_init _) with msg_init in L1. unfold msg_init in L1.
  pose proof (lsid_bytes ge m0 bmsg bytes_msg 0 L1 0 ltac:(rewrite bytes_msg_len; simpl; lia)) as L2.
  rewrite Z.add_0_l in L2. rewrite L2. reflexivity.
Qed.
(** * PC, registres et pas *)

(** Les octets des routines [sys_*] du binaire (à partir de [T8Producer.base]) décodés par [decode RV32IM] sont [void_code k]
    ([li a7,k ; ecall ; ret]) : le prédicat des blocs externes n'est plus une hypothèse, c'est un fait du binaire. *)
Definition stub_dec (l: list Decode.Instruction) (a: Z) : Prop :=
  map (decode RV32IM) (words_from img (a - T8Producer.base) (length l)) = l.
Lemma stub_send_ok : stub_dec (void_code 1) 8304. Proof. unfold stub_dec. vm_compute. reflexivity. Qed.
Lemma stub_yield_ok : stub_dec (void_code 0) 8336. Proof. unfold stub_dec. vm_compute. reflexivity. Qed.
Definition stubv (b: block) (k: Z) : Prop :=
  (b = bsend /\ k = 1 /\ stub_dec (void_code 1) 8304) \/ (b = byield /\ k = 0 /\ stub_dec (void_code 0) 8336).
Definition stubr (b: block) : Prop := False.

Lemma PCupd (rs: regset) r v : r <> PC -> (rs # r <- v) PC = rs PC.
Proof. intros N. apply Pregmap.gso. congruence. Qed.

Lemma pc_nx rs k k' : rs PC = Vptr bmain (Ptrofs.repr k) -> 0 <= k < 100 -> k' = k + 1 -> (nextinstr rs) PC = Vptr bmain (Ptrofs.repr k').
Proof.
  intros H Hk ->. unfold nextinstr. rewrite Pregmap.gss, H. simpl. f_equal.
  rewrite Ptrofs.add_unsigned. rewrite (ptrofs_uns_repr Hp k) by (unfold M32; lia). rewrite Ptrofs.unsigned_one. reflexivity.
Qed.

Ltac pcstep H := eapply pc_nx; [ repeat (rewrite PCupd by discriminate); exact H | lia | lia ].

Lemma PC0 : Q0 PC = Vptr bmain (Ptrofs.repr 0). Proof. unfold Q0. rewrite rs0_pc. reflexivity. Qed.
Lemma PC1 : Q1 PC = Vptr bmain (Ptrofs.repr 1). Proof. unfold Q1. pcstep PC0. Qed.
Lemma PC2 : Q2 PC = Vptr bmain (Ptrofs.repr 2). Proof. unfold Q2. pcstep PC1. Qed.
Lemma PC3 : Q3 PC = Vptr bmain (Ptrofs.repr 3). Proof. unfold Q3. pcstep PC2. Qed.
Lemma PC4 : Q4 PC = Vptr bmain (Ptrofs.repr 4). Proof. unfold Q4. pcstep PC3. Qed.
Lemma PC5 : Q5 PC = Vptr bmain (Ptrofs.repr 5). Proof. unfold Q5. pcstep PC4. Qed.
Lemma PC6 : Q6 PC = Vptr bmain (Ptrofs.repr 6). Proof. unfold Q6. pcstep PC5. Qed.
Lemma PC7 : Q7 PC = Vptr bmain (Ptrofs.repr 7). Proof. unfold Q7. pcstep PC6. Qed.
Lemma PC8 : Q8 PC = Vptr bmain (Ptrofs.repr 8). Proof. unfold Q8. pcstep PC7. Qed.
Lemma PC9 : Q9 PC = Vptr bmain (Ptrofs.repr 9). Proof. unfold Q9. pcstep PC8. Qed.
Lemma PC10 : Q10 PC = Vptr bmain (Ptrofs.repr 10). Proof. unfold Q10. pcstep PC9. Qed.

Lemma xos k rs m ins rs1 m1 n rs2 m2 :
  rs PC = Vptr bmain (Ptrofs.repr k) -> 0 <= k < 100 -> nth_error (code_main Hp) (Z.to_nat k) = Some ins ->
  (ops_ok ge addrf symtab rs ins \/ memops_ok addrf m rs ins) ->
  exec_instr ge fmain ins rs m = Next rs1 m1 ->
  runx_ok ge fmain bmain 8216 symtab symaddr stubv stubr rs1 m1 n rs2 m2 ->
  runx_ok ge fmain bmain 8216 symtab symaddr stubv stubr rs m (Datatypes.S n) rs2 m2.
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

Lemma symaddr_msg : Genv.symbol_address ge 1%positive p0 = Vptr bmsg p0.
Proof. unfold Genv.symbol_address. rewrite sym_msg. reflexivity. Qed.
Lemma symaddr_send : Genv.symbol_address ge 2%positive Ptrofs.zero = Vptr bsend Ptrofs.zero.
Proof. unfold Genv.symbol_address. rewrite sym_send. reflexivity. Qed.

Lemma R1_X1 : Q1 (IR X1) = Vptr bcrt Ptrofs.zero. Proof. reflexivity. Qed.
Lemma R1_X2 : Q1 (IR X2) = Vptr bfr Ptrofs.zero. Proof. reflexivity. Qed.
Lemma R3_X8 : Q3 (IR X8) = Vundef. Proof. reflexivity. Qed.
Lemma R3_X2 : Q3 (IR X2) = Vptr bfr Ptrofs.zero. Proof. reflexivity. Qed.
Lemma R8_X11 : Q8 (IR X11) = Vptr bmsg p0. Proof. unfold Q8, nextinstr. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gss. exact symaddr_msg. Qed.
Lemma R8_X8 : Q8 (IR X8) = Vint n0. Proof. reflexivity. Qed.
Lemma R9_X13 : Q9 (IR X13) = Vptr bmsg (Ptrofs.add p0 (Ptrofs.of_int n0)).
Proof.
  unfold Q9, nextinstr. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gss.
  change (Q8 ## (X X11)) with (Q8 (IR X11)). change (Q8 ## (X X8)) with (Q8 (IR X8)).
  rewrite R8_X11, R8_X8. simpl. rewrite Hp. reflexivity.
Qed.
Lemma R10_X10 : Q10 (IR X10) = Vint n0. Proof. reflexivity. Qed.
Lemma R10_X11 : Q10 (IR X11) = Vint kmsg. Proof. reflexivity. Qed.

Lemma pua a b : 0 <= Ptrofs.unsigned a + Ptrofs.unsigned b < M32 -> Ptrofs.unsigned (Ptrofs.add a b) = Ptrofs.unsigned a + Ptrofs.unsigned b.
Proof. intros H. rewrite Ptrofs.add_unsigned. apply ptrofs_uns_repr; [exact Hp | exact H]. Qed.

Lemma addr9 : Ptrofs.unsigned (Ptrofs.add (Ptrofs.add p0 (Ptrofs.of_int n0)) p0) = 0.
Proof.
  assert (E1: Ptrofs.unsigned (Ptrofs.of_int n0) = 0) by reflexivity.
  assert (E0: Ptrofs.unsigned p0 = 0) by reflexivity.
  assert (Ei: Ptrofs.unsigned (Ptrofs.add p0 (Ptrofs.of_int n0)) = 0).
  { rewrite pua; [|rewrite E1, E0; unfold M32; lia]. rewrite E1, E0. reflexivity. }
  rewrite pua; [|rewrite Ei, E0; unfold M32; lia]. rewrite Ei, E0. reflexivity.
Qed.

(** Pas 1 à 10 *)
Lemma step1 : exec_instr ge fmain (Psw X1 X2 (Ofsimm p4)) Q1 mB = Next Q2 mC.
Proof.
  cbn [exec_instr]. unfold exec_store. cbn [eval_offset]. rewrite R1_X2. cbn [Val.offset_ptr Mem.storev].
  rewrite pu_zero. change (Ptrofs.unsigned p4) with 4.
  change (Q1 X1) with (Q1 (IR X1)). rewrite R1_X1.
  destruct (zle (4 + size_chunk Mint32) Ptrofs.modulus) as [_|C]; [|exfalso; rewrite (ptrofs_modulus32 Hp) in C; simpl in C; lia].
  rewrite st_C. reflexivity.
Qed.
Lemma step2 : exec_instr ge fmain (Pcfi_rel_offset (Int.repr 4)) Q2 mC = Next Q3 mC.
Proof. reflexivity. Qed.
Lemma step3 : exec_instr ge fmain (Psw_a X8 X2 (Ofsimm p8)) Q3 mC = Next Q4 mD.
Proof.
  cbn [exec_instr]. unfold exec_store. cbn [eval_offset]. rewrite R3_X2. cbn [Val.offset_ptr Mem.storev].
  rewrite pu_zero. change (Ptrofs.unsigned p8) with 8.
  change (Q3 X8) with (Q3 (IR X8)). rewrite R3_X8.
  destruct (zle (8 + size_chunk Many32) Ptrofs.modulus) as [_|C]; [|exfalso; rewrite (ptrofs_modulus32 Hp) in C; simpl in C; lia].
  rewrite st_D. reflexivity.
Qed.
Lemma step4 : exec_instr ge fmain (Paddiw X8 X0 (Int.repr 0)) Q4 mD = Next Q5 mD. Proof. reflexivity. Qed.
Lemma step5 : exec_instr ge fmain (Plabel 14%positive) Q5 mD = Next Q6 mD. Proof. reflexivity. Qed.
Lemma step6 : exec_instr ge fmain (Paddiw X10 X0 (Int.repr 0)) Q6 mD = Next Q7 mD. Proof. reflexivity. Qed.
Lemma step7 : exec_instr ge fmain (Ploadsymbol X11 1%positive p0) Q7 mD = Next Q8 mD. Proof. reflexivity. Qed.
Lemma step8 : exec_instr ge fmain (Paddw X13 (X X11) (X X8)) Q8 mD = Next Q9 mD. Proof. reflexivity. Qed.
Lemma step9 : exec_instr ge fmain (Plbu X11 X13 (Ofsimm p0)) Q9 mD = Next Q10 mD.
Proof.
  cbn [exec_instr]. unfold exec_load. cbn [eval_offset]. change (Q9 X13) with (Q9 (IR X13)). rewrite R9_X13.
  cbn [Val.offset_ptr Mem.loadv]. rewrite addr9. rewrite load_msg0.
  destruct (zle (0 + size_chunk Mint8unsigned) Ptrofs.modulus) as [_|C]; [|exfalso; rewrite (ptrofs_modulus32 Hp) in C; simpl in C; lia].
  reflexivity.
Qed.
Lemma step10 : exec_instr ge fmain (Pjal_s 2%positive signature_main) Q10 mD = Next Q11 mD. Proof. reflexivity. Qed.

(** * Opérandes réels : [ops_ok] / [memops_ok] démontrés sur les valeurs de l'exécution *)

Lemma add_zreg (x y: Z) : Utility.add (ZToReg x : W) (ZToReg y) = ZToReg (x + y).
Proof.
  unfold Utility.add. simpl.
  change (ZToReg x) with (Zmod.of_Z (2^32) x). change (ZToReg y) with (Zmod.of_Z (2^32) y).
  rewrite <- Zmod.of_Z_add. reflexivity.
Qed.

Lemma fr_ne : bfr <> bmain. Proof. unfold bfr, bmain; discriminate. Qed.
Lemma msg_ne : bmsg <> bmain. Proof. unfold bmsg, bmain; discriminate. Qed.

Lemma h0 : memops_ok addrf m0 Q0 (Pallocframe 16 p0).
Proof.
  cbn [memops_ok]. exists bstk, Ptrofs.zero, mA, bfr, mB.
  split; [exact R0_X2|]. split; [exact alloc_eq|].
  split. { rewrite pu_zero. change (Ptrofs.unsigned p0) with 0. exact st_B. }
  split. { rewrite pu_zero. change (Ptrofs.unsigned p0) with 0. lia. }
  split.
  { rewrite Ptrofs.unsigned_zero. rewrite !laddr_other by (unfold bstk, bfr, bmain; discriminate).
    rewrite add_zreg. unfold symaddr, base, bfr, bstk, bmsg, bsend, byield, bcrt, bmain. simpl. f_equal. }
  split; [apply lin; exact fr_ne|].
  exact (sep_of mA Vinv_A).
Qed.

Lemma h1 : memops_ok addrf mB Q1 (Psw X1 X2 (Ofsimm p4)).
Proof.
  cbn [memops_ok]. exists bfr, Ptrofs.zero. split; [exact R1_X2|]. split; [apply lin; exact fr_ne|].
  split. { rewrite pu_zero. change (Ptrofs.unsigned p4) with 4. lia. }
  split; [exact (sep_of mB Vinv_B)|].
  right; left. exists bcrt, Ptrofs.zero, mC. split; [exact R1_X1|].
  rewrite pu_zero. change (Ptrofs.unsigned p4) with 4. exact st_C.
Qed.

Lemma h3 : memops_ok addrf mC Q3 (Psw_a X8 X2 (Ofsimm p8)).
Proof.
  cbn [memops_ok]. exists bfr, Ptrofs.zero. split; [exact R3_X2|]. split; [apply lin; exact fr_ne|].
  split. { rewrite pu_zero. change (Ptrofs.unsigned p8) with 8. lia. }
  split; [exact (sep_of mC Vinv_C)|].
  right; right. exists mD. split; [exact R3_X8|].
  rewrite pu_zero. change (Ptrofs.unsigned p8) with 8. exact st_D.
Qed.

Lemma h4 : ops_ok ge addrf symtab Q4 (Paddiw X8 X0 (Int.repr 0)).
Proof. cbn [ops_ok]. exists Int.zero. reflexivity. Qed.
Lemma h6 : ops_ok ge addrf symtab Q6 (Paddiw X10 X0 (Int.repr 0)).
Proof. cbn [ops_ok]. exists Int.zero. reflexivity. Qed.

Lemma h7 : ops_ok ge addrf symtab Q7 (Ploadsymbol X11 1%positive p0).
Proof.
  cbn [ops_ok]. exists bmsg, 8352. split; [exact sym_msg|]. split; [reflexivity|].
  split. { intros z. rewrite laddr_other by exact msg_ne. unfold symaddr, base, bmsg. simpl. reflexivity. }
  split; [reflexivity|]. change (Ptrofs.unsigned p0) with 0. lia.
Qed.

Lemma h8 : memops_ok addrf mD Q8 (Paddw X13 (X X11) (X X8)).
Proof.
  cbn [memops_ok]. exists bmsg, p0, n0. split; [exact R8_X11|]. split; [exact R8_X8|].
  apply lin. exact msg_ne.
Qed.

Lemma h9 : memops_ok addrf mD Q9 (Plbu X11 X13 (Ofsimm p0)).
Proof.
  cbn [memops_ok]. exists bmsg, (Ptrofs.add p0 (Ptrofs.of_int n0)), kmsg.
  split; [exact R9_X13|]. split; [rewrite addr9; exact load_msg0|]. apply lin. exact msg_ne.
Qed.

Lemma h10 : ops_ok ge addrf symtab Q10 (Pjal_s 2%positive signature_main).
Proof.
  cbn [ops_ok]. exists bsend, 8304. split; [exact sym_send|]. split; [reflexivity|].
  split. { rewrite laddr_other by (unfold bsend, bmain; discriminate). unfold symaddr, base, bsend, bmsg. simpl. reflexivity. }
  split; [unfold M32; lia | reflexivity].
Qed.

Lemma R11_PC : Q11 PC = Vptr bsend Ptrofs.zero.
Proof. unfold Q11. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gss. exact symaddr_send. Qed.

Lemma padd1 k : 0 <= k < 100 -> Ptrofs.add (Ptrofs.repr k) Ptrofs.one = Ptrofs.repr (k+1).
Proof.
  intros Hk. rewrite Ptrofs.add_unsigned. rewrite (ptrofs_uns_repr Hp k) by (unfold M32; lia). rewrite Ptrofs.unsigned_one. reflexivity.
Qed.

Lemma R11_X1 : Q11 (IR X1) = Vptr bmain (Ptrofs.repr 11).
Proof.
  unfold Q11. rewrite Pregmap.gss. rewrite PC10. simpl. f_equal. rewrite (padd1 10) by lia. reflexivity.
Qed.

Lemma addr_main11 : addrf bmain 11 = 8264.
Proof. unfold laddr. destruct (eq_block bmain bmain) as [_|C]; [|congruence]. vm_compute. reflexivity. Qed.

Lemma args_send : extcall_arguments Q11 mD (ef_sig ef_send) [Vint n0; Vint kmsg].
Proof.
  unfold extcall_arguments.
  assert (E: loc_arguments (ef_sig ef_send) = [One (R R10); One (R R11)]) by (vm_compute; reflexivity).
  rewrite E.
  constructor; [constructor; exact (extcall_arg_reg Q11 mD R10) |].
  constructor; [constructor; exact (extcall_arg_reg Q11 mD R11) |].
  constructor.
Qed.

(** * L'exécution de CompCert : de l'entrée de main au retour du premier [sys_send] (12 pas : 11 instructions et l'étape externe) *)

Theorem producer_runx_k (t: trace) (w: W)
  (Hext : external_call ef_send ge [Vint n0; Vint kmsg] mD t Vundef mD)
  (n: nat) rs2 m2 (K: runx_ok ge fmain bmain 8216 symtab symaddr stubv stubr Qend mD n rs2 m2) :
  runx_ok ge fmain bmain 8216 symtab symaddr stubv stubr rs0 m0 (12 + n)%nat rs2 m2.
Proof.
  refine (xos 0 Q0 m0 (Pallocframe 16 p0) Q1 mB (11+n)%nat rs2 m2 PC0 ltac:(lia) eq_refl (or_intror h0) step0 _).
  refine (xos 1 Q1 mB (Psw X1 X2 (Ofsimm p4)) Q2 mC (10+n)%nat rs2 m2 PC1 ltac:(lia) eq_refl (or_intror h1) step1 _).
  refine (xos 2 Q2 mC (Pcfi_rel_offset (Int.repr 4)) Q3 mC (9+n)%nat rs2 m2 PC2 ltac:(lia) eq_refl (or_introl I) step2 _).
  refine (xos 3 Q3 mC (Psw_a X8 X2 (Ofsimm p8)) Q4 mD (8+n)%nat rs2 m2 PC3 ltac:(lia) eq_refl (or_intror h3) step3 _).
  refine (xos 4 Q4 mD (Paddiw X8 X0 (Int.repr 0)) Q5 mD (7+n)%nat rs2 m2 PC4 ltac:(lia) eq_refl (or_introl h4) step4 _).
  refine (xos 5 Q5 mD (Plabel 14%positive) Q6 mD (6+n)%nat rs2 m2 PC5 ltac:(lia) eq_refl (or_introl I) step5 _).
  refine (xos 6 Q6 mD (Paddiw X10 X0 (Int.repr 0)) Q7 mD (5+n)%nat rs2 m2 PC6 ltac:(lia) eq_refl (or_introl h6) step6 _).
  refine (xos 7 Q7 mD (Ploadsymbol X11 1%positive p0) Q8 mD (4+n)%nat rs2 m2 PC7 ltac:(lia) eq_refl (or_introl h7) step7 _).
  refine (xos 8 Q8 mD (Paddw X13 (X X11) (X X8)) Q9 mD (3+n)%nat rs2 m2 PC8 ltac:(lia) eq_refl (or_intror h8) step8 _).
  refine (xos 9 Q9 mD (Plbu X11 X13 (Ofsimm p0)) Q10 mD (2+n)%nat rs2 m2 PC9 ltac:(lia) eq_refl (or_intror h9) step9 _).
  refine (xos 10 Q10 mD (Pjal_s 2%positive signature_main) Q11 mD (1+n)%nat rs2 m2 PC10 ltac:(lia) eq_refl (or_introl h10) step10 _).
  refine (XOV ge fmain bmain 8216 symtab symaddr stubv stubr Q11 mD ef_send [Vint n0; Vint kmsg] t bsend (Ptrofs.repr 11) 1 w n rs2 m2
            R11_PC fun_send args_send Hext (or_introl (conj eq_refl (conj eq_refl stub_send_ok))) R11_X1 _ _ _).
  - rewrite (ptrofs_uns_repr Hp 11) by (unfold M32; lia). change (laddr bmain 8216 (fn_code fmain) symaddr bmain 11) with (addrf bmain 11). rewrite addr_main11. unfold M32. lia.
  - rewrite (ptrofs_uns_repr Hp 11) by (unfold M32; lia). change (laddr bmain 8216 (fn_code fmain) symaddr bmain 11) with (addrf bmain 11). rewrite addr_main11. reflexivity.
  - exact K.
Qed.

Theorem producer_runx (t: trace) (w: W)
  (Hext : external_call ef_send ge [Vint n0; Vint kmsg] mD t Vundef mD) :
  runx_ok ge fmain bmain 8216 symtab symaddr stubv stubr rs0 m0 12 Qend mD.
Proof. exact (producer_runx_k t w Hext 0%nat Qend mD (XO0 ge fmain bmain 8216 symtab symaddr stubv stubr Qend mD)). Qed.

(** État d'arrivée de CompCert : retour dans main à l'instruction suivant l'appel, [sp] = le cadre de main, [x8] = 0. *)
Lemma Qend_PC : Qend PC = Vptr bmain (Ptrofs.repr 11).
Proof. unfold Qend. rewrite Pregmap.gss. exact R11_X1. Qed.
Lemma Qend_X2 : Qend (IR X2) = Vptr bfr Ptrofs.zero.
Proof. reflexivity. Qed.
Lemma Qend_X8 : Qend (IR X8) = Vint n0.
Proof. reflexivity. Qed.

Lemma big_endian_false : Archi.big_endian = false.
Proof. vm_compute. reflexivity. Qed.

(** * Théorème : l'exécution concrète du producteur, jusqu'au retour du premier [sys_send], simulée par riscv-coq *)

Theorem producer_run_sim (t: trace)
  (Hext : external_call ef_send ge [Vint n0; Vint kmsg] mD t Vundef mD) :
  forall w : W, exists Ls : list seg,
    stepsSegs addrf Ls s0 (fun s2 => srel addrf Qend s2 /\ mrel addrf mD s2).
Proof.
  intros w. destruct (Producer_main_link_hyps Hp) as (ls & L & Hlay & Hexp & Ha0 & Hlen & Hrange).
  destruct (sim_runx ge fmain bmain addr_main symtab ls L symaddr Hp big_endian_false Hlay Hexp Ha0 Hrange Hlen stubv stubr 12
              rs0 m0 Qend mD (producer_runx t w Hext)) as [Ls HLs].
  exists Ls. exact (HLs s0 srel0 mrel0).
Qed.

(** * Suite : premier tour de la boucle, jusqu'au retour de [sys_yield] (étiquette 14 non encore reprise) *)

Definition p1 : ptrofs := pofs Hp 1 eq_refl.
Definition kmsg1 : int := Int.zero_ext 8 (Int.repr 101).

Definition Q12 : regset := nextinstr (Qend # (IR X12) <- (Genv.symbol_address ge 1%positive p0)).
Definition Q13 : regset := nextinstr (Q12 # (IR X15) <- (Val.add (Q12 ## (X X12)) (Q12 ## (X X8)))).
Definition Q14 : regset := nextinstr (Q13 # (IR X14) <- (Vint kmsg1)).
Definition Q15 : regset := nextinstr Q14.
Definition Q16 : regset := nextinstr (Q15 # (IR X8) <- (Val.add (Q15 ## (X X8)) (Vint (Int.repr 1)))).
Definition Q17 : regset := Q16 # PC <- (Vptr bmain (Ptrofs.repr 20)).
Definition Q18 : regset := (Q17 # PC <- (Genv.symbol_address ge 3%positive Ptrofs.zero)) # (IR X1) <- (Val.offset_ptr (Q17 PC) Ptrofs.one).
Definition Qend2 : regset :=
  (set_pair (loc_external_result (ef_sig ef_yield)) Vundef (undef_caller_save_regs Q18)) # PC <- (Q18 (IR X1)).

Lemma PC12 : Q12 PC = Vptr bmain (Ptrofs.repr 12). Proof. unfold Q12. pcstep Qend_PC. Qed.
Lemma PC13 : Q13 PC = Vptr bmain (Ptrofs.repr 13). Proof. unfold Q13. pcstep PC12. Qed.
Lemma PC14 : Q14 PC = Vptr bmain (Ptrofs.repr 14). Proof. unfold Q14. pcstep PC13. Qed.
Lemma PC15 : Q15 PC = Vptr bmain (Ptrofs.repr 15). Proof. unfold Q15. pcstep PC14. Qed.
Lemma PC16 : Q16 PC = Vptr bmain (Ptrofs.repr 16). Proof. unfold Q16. pcstep PC15. Qed.

Lemma h11 : ops_ok ge addrf symtab Qend (Ploadsymbol X12 1%positive p0).
Proof.
  cbn [ops_ok]. exists bmsg, 8352. split; [exact sym_msg|]. split; [reflexivity|].
  split. { intros z. rewrite laddr_other by exact msg_ne. unfold symaddr, base, bmsg. simpl. reflexivity. }
  split; [reflexivity|]. change (Ptrofs.unsigned p0) with 0. lia.
Qed.
Lemma step11 : exec_instr ge fmain (Ploadsymbol X12 1%positive p0) Qend mD = Next Q12 mD. Proof. reflexivity. Qed.

Lemma Q12_X12 : Q12 (IR X12) = Vptr bmsg p0.
Proof. unfold Q12, nextinstr. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gss. exact symaddr_msg. Qed.
Lemma Q12_X8 : Q12 (IR X8) = Vint n0. Proof. reflexivity. Qed.
Lemma h12 : memops_ok addrf mD Q12 (Paddw X15 (X X12) (X X8)).
Proof.
  cbn [memops_ok]. exists bmsg, p0, n0. split; [exact Q12_X12|]. split; [exact Q12_X8|].
  apply lin. exact msg_ne.
Qed.
Lemma step12 : exec_instr ge fmain (Paddw X15 (X X12) (X X8)) Q12 mD = Next Q13 mD. Proof. reflexivity. Qed.

Lemma Q13_X15 : Q13 (IR X15) = Vptr bmsg (Ptrofs.add p0 (Ptrofs.of_int n0)).
Proof.
  unfold Q13, nextinstr. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gss.
  change (Q12 ## (X X12)) with (Q12 (IR X12)). change (Q12 ## (X X8)) with (Q12 (IR X8)).
  rewrite Q12_X12, Q12_X8. simpl. rewrite Hp. reflexivity.
Qed.

Lemma addr13 : Ptrofs.unsigned (Ptrofs.add (Ptrofs.add p0 (Ptrofs.of_int n0)) p1) = 1.
Proof.
  assert (E1: Ptrofs.unsigned (Ptrofs.of_int n0) = 0) by reflexivity.
  assert (E0: Ptrofs.unsigned p0 = 0) by reflexivity.
  assert (E2: Ptrofs.unsigned p1 = 1) by reflexivity.
  assert (Ei: Ptrofs.unsigned (Ptrofs.add p0 (Ptrofs.of_int n0)) = 0).
  { rewrite pua; [|rewrite E1, E0; unfold M32; lia]. rewrite E1, E0. reflexivity. }
  rewrite pua; [|rewrite Ei, E2; unfold M32; lia]. rewrite Ei, E2. reflexivity.
Qed.

Lemma load_msg1 : Mem.load Mint8unsigned mD bmsg 1 = Some (Vint kmsg1).
Proof.
  rewrite load_mD.
  pose proof (Genv.init_mem_characterization prog bmsg var_msg Hm0) as (_ & _ & L & _).
  pose proof (L eq_refl) as L1. change (gvar_init _) with msg_init in L1. unfold msg_init in L1.
  pose proof (lsid_bytes ge m0 bmsg bytes_msg 0 L1 1 ltac:(rewrite bytes_msg_len; simpl; lia)) as L2.
  rewrite Z.add_0_l in L2. rewrite L2. reflexivity.
Qed.

Lemma h13 : memops_ok addrf mD Q13 (Plbu X14 X15 (Ofsimm p1)).
Proof.
  cbn [memops_ok]. exists bmsg, (Ptrofs.add p0 (Ptrofs.of_int n0)), kmsg1.
  split; [exact Q13_X15|]. split; [rewrite addr13; exact load_msg1|]. apply lin. exact msg_ne.
Qed.
Lemma step13 : exec_instr ge fmain (Plbu X14 X15 (Ofsimm p1)) Q13 mD = Next Q14 mD.
Proof.
  cbn [exec_instr]. unfold exec_load. cbn [eval_offset]. change (Q13 X15) with (Q13 (IR X15)). rewrite Q13_X15.
  cbn [Val.offset_ptr Mem.loadv]. rewrite addr13. rewrite load_msg1.
  destruct (zle (1 + size_chunk Mint8unsigned) Ptrofs.modulus) as [_|C]; [|exfalso; rewrite (ptrofs_modulus32 Hp) in C; simpl in C; lia].
  reflexivity.
Qed.

Lemma h14 : ops_ok ge addrf symtab Q14 (Pbeqw (X X14) X0 4%positive).
Proof. cbn [ops_ok]. split; [exists kmsg1; reflexivity | exists Int.zero; reflexivity]. Qed.
Lemma step14 : exec_instr ge fmain (Pbeqw (X X14) X0 4%positive) Q14 mD = Next Q15 mD. Proof. reflexivity. Qed.

Lemma h15 : ops_ok ge addrf symtab Q15 (Paddiw X8 (X X8) (Int.repr 1)).
Proof. cbn [ops_ok]. exists n0. reflexivity. Qed.
Lemma step15 : exec_instr ge fmain (Paddiw X8 (X X8) (Int.repr 1)) Q15 mD = Next Q16 mD. Proof. reflexivity. Qed.

Lemma h16 : ops_ok ge addrf symtab Q16 (Pj_l 2%positive). Proof. cbn [ops_ok]. exact I. Qed.
Lemma step16 : exec_instr ge fmain (Pj_l 2%positive) Q16 mD = Next Q17 mD.
Proof.
  cbn [exec_instr]. unfold goto_label. rewrite PC16.
  assert (E: label_pos 2%positive 0 (fn_code fmain) = Some 20) by (vm_compute; reflexivity).
  rewrite E. reflexivity.
Qed.

Lemma PC17 : Q17 PC = Vptr bmain (Ptrofs.repr 20). Proof. unfold Q17. rewrite Pregmap.gss. reflexivity. Qed.

Lemma h17 : ops_ok ge addrf symtab Q17 (Pjal_s 3%positive signature_main).
Proof.
  cbn [ops_ok]. exists byield, 8336. split; [exact sym_yield|]. split; [reflexivity|].
  split. { rewrite laddr_other by (unfold byield, bmain; discriminate). unfold symaddr, base, byield, bmsg, bsend. simpl. reflexivity. }
  split; [unfold M32; lia | reflexivity].
Qed.
Lemma step17 : exec_instr ge fmain (Pjal_s 3%positive signature_main) Q17 mD = Next Q18 mD. Proof. reflexivity. Qed.

Lemma symaddr_yield : Genv.symbol_address ge 3%positive Ptrofs.zero = Vptr byield Ptrofs.zero.
Proof. unfold Genv.symbol_address. rewrite sym_yield. reflexivity. Qed.
Lemma Q18_PC : Q18 PC = Vptr byield Ptrofs.zero.
Proof. unfold Q18. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gss. exact symaddr_yield. Qed.
Lemma Q18_X1 : Q18 (IR X1) = Vptr bmain (Ptrofs.repr 21).
Proof. unfold Q18. rewrite Pregmap.gss. rewrite PC17. simpl. f_equal. rewrite (padd1 20) by lia. reflexivity. Qed.
Lemma addr_main21 : addrf bmain 21 = 8300.
Proof. unfold laddr. destruct (eq_block bmain bmain) as [_|C]; [|congruence]. vm_compute. reflexivity. Qed.
Lemma args_yield : extcall_arguments Q18 mD (ef_sig ef_yield) [].
Proof.
  unfold extcall_arguments.
  assert (E: loc_arguments (ef_sig ef_yield) = []) by (vm_compute; reflexivity).
  rewrite E. constructor.
Qed.

Theorem producer_runx2 (t1 t2: trace) (w1 w2: W)
  (Hext1 : external_call ef_send ge [Vint n0; Vint kmsg] mD t1 Vundef mD)
  (Hext2 : external_call ef_yield ge [] mD t2 Vundef mD) :
  runx_ok ge fmain bmain 8216 symtab symaddr stubv stubr rs0 m0 20 Qend2 mD.
Proof.
  eapply (producer_runx_k t1 w1 Hext1 8%nat Qend2 mD).
  refine (xos 11 Qend mD (Ploadsymbol X12 1%positive p0) Q12 mD 7%nat Qend2 mD Qend_PC ltac:(lia) eq_refl (or_introl h11) step11 _).
  refine (xos 12 Q12 mD (Paddw X15 (X X12) (X X8)) Q13 mD 6%nat Qend2 mD PC12 ltac:(lia) eq_refl (or_intror h12) step12 _).
  refine (xos 13 Q13 mD (Plbu X14 X15 (Ofsimm p1)) Q14 mD 5%nat Qend2 mD PC13 ltac:(lia) eq_refl (or_intror h13) step13 _).
  refine (xos 14 Q14 mD (Pbeqw (X X14) X0 4%positive) Q15 mD 4%nat Qend2 mD PC14 ltac:(lia) eq_refl (or_introl h14) step14 _).
  refine (xos 15 Q15 mD (Paddiw X8 (X X8) (Int.repr 1)) Q16 mD 3%nat Qend2 mD PC15 ltac:(lia) eq_refl (or_introl h15) step15 _).
  refine (xos 16 Q16 mD (Pj_l 2%positive) Q17 mD 2%nat Qend2 mD PC16 ltac:(lia) eq_refl (or_introl h16) step16 _).
  refine (xos 20 Q17 mD (Pjal_s 3%positive signature_main) Q18 mD 1%nat Qend2 mD PC17 ltac:(lia) eq_refl (or_introl h17) step17 _).
  refine (XOV ge fmain bmain 8216 symtab symaddr stubv stubr Q18 mD ef_yield [] t2 byield (Ptrofs.repr 21) 0 w2 0%nat Qend2 mD
            Q18_PC fun_yield args_yield Hext2 (or_intror (conj eq_refl (conj eq_refl stub_yield_ok))) Q18_X1 _ _ _).
  - rewrite (ptrofs_uns_repr Hp 21) by (unfold M32; lia). change (laddr bmain 8216 (fn_code fmain) symaddr bmain 21) with (addrf bmain 21). rewrite addr_main21. unfold M32. lia.
  - rewrite (ptrofs_uns_repr Hp 21) by (unfold M32; lia). change (laddr bmain 8216 (fn_code fmain) symaddr bmain 21) with (addrf bmain 21). rewrite addr_main21. reflexivity.
  - exact (XO0 ge fmain bmain 8216 symtab symaddr stubv stubr Qend2 mD).
Qed.

Theorem producer_run_sim2 (t1 t2: trace)
  (Hext1 : external_call ef_send ge [Vint n0; Vint kmsg] mD t1 Vundef mD)
  (Hext2 : external_call ef_yield ge [] mD t2 Vundef mD) :
  forall w1 w2 : W, exists Ls : list seg,
    stepsSegs addrf Ls s0 (fun s2 => srel addrf Qend2 s2 /\ mrel addrf mD s2).
Proof.
  intros w1 w2. destruct (Producer_main_link_hyps Hp) as (ls & L & Hlay & Hexp & Ha0 & Hlen & Hrange).
  destruct (sim_runx ge fmain bmain addr_main symtab ls L symaddr Hp big_endian_false Hlay Hexp Ha0 Hrange Hlen stubv stubr 20
              rs0 m0 Qend2 mD (producer_runx2 t1 t2 w1 w2 Hext1 Hext2)) as [Ls HLs].
  exists Ls. exact (HLs s0 srel0 mrel0).
Qed.

(** * Les tours suivants de la boucle : un tour est un invariant ([Inv i]) *)

(** Au point d'étiquette 14 (instruction d'index 6 de [code_main]), le registre [x8] porte l'indice [i] dans [msg]. *)
Definition Inv (i: Z) (rs: regset) : Prop := rs PC = Vptr bmain (Ptrofs.repr 6) /\ rs (IR X8) = Vint (Int.repr i).

Definition kb (i: Z) : int := Int.zero_ext 8 (Int.repr (nth (Z.to_nat i) bytes_msg 0)).

Lemma res_send : loc_external_result (ef_sig ef_send) = One (IR X10). Proof. vm_compute. reflexivity. Qed.
Lemma res_yield : loc_external_result (ef_sig ef_yield) = One (IR X10). Proof. vm_compute. reflexivity. Qed.
Lemma ucs_x8 R : undef_caller_save_regs R (IR X8) = R (IR X8). Proof. reflexivity. Qed.

Lemma load_msgi i : 0 <= i < 21 -> Mem.load Mint8unsigned mD bmsg i = Some (Vint (kb i)).
Proof.
  intros Hi. rewrite load_mD.
  pose proof (Genv.init_mem_characterization prog bmsg var_msg Hm0) as (_ & _ & L & _).
  pose proof (L eq_refl) as L1. change (gvar_init _) with msg_init in L1. unfold msg_init in L1.
  pose proof (lsid_bytes ge m0 bmsg bytes_msg 0 L1 i ltac:(rewrite bytes_msg_len; simpl; lia)) as L2.
  rewrite Z.add_0_l in L2. rewrite L2. reflexivity.
Qed.

Lemma addr_i i : 0 <= i < 256 -> Ptrofs.unsigned (Ptrofs.add p0 (Ptrofs.of_int (Int.repr i))) = i.
Proof.
  intros Hi.
  assert (E1: Ptrofs.unsigned (Ptrofs.of_int (Int.repr i)) = i).
  { unfold Ptrofs.of_int. rewrite Int.unsigned_repr by (unfold Int.max_unsigned; simpl; lia).
    apply ptrofs_uns_repr; [exact Hp | unfold M32; lia]. }
  assert (E0: Ptrofs.unsigned p0 = 0) by reflexivity.
  rewrite pua; [|rewrite E1, E0; unfold M32; lia]. rewrite E1, E0. lia.
Qed.

Lemma addr_i1 i : 0 <= i < 255 -> Ptrofs.unsigned (Ptrofs.add (Ptrofs.add p0 (Ptrofs.of_int (Int.repr i))) p1) = i + 1.
Proof.
  intros Hi. assert (E2: Ptrofs.unsigned p1 = 1) by reflexivity.
  assert (Ei := addr_i i ltac:(lia)).
  rewrite pua; [|rewrite Ei, E2; unfold M32; lia]. rewrite Ei, E2. lia.
Qed.

Lemma addr_i0 i : 0 <= i < 256 -> Ptrofs.unsigned (Ptrofs.add (Ptrofs.add p0 (Ptrofs.of_int (Int.repr i))) p0) = i.
Proof.
  intros Hi. assert (E0: Ptrofs.unsigned p0 = 0) by reflexivity.
  assert (Ei := addr_i i Hi).
  rewrite pua; [|rewrite Ei, E0; unfold M32; lia]. rewrite Ei, E0. lia.
Qed.

Lemma kb_nz i : 0 <= i <= 18 -> Int.eq (kb (i + 1)) Int.zero = false.
Proof.
  intros H.
  assert (Hall: forallb (fun j => negb (Int.eq (kb (j + 1)) Int.zero)) (map Z.of_nat (seq 0 19)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall. specialize (Hall i).
  assert (Hin: In i (map Z.of_nat (seq 0 19))).
  { apply in_map_iff. exists (Z.to_nat i). split; [lia|]. apply in_seq. lia. }
  specialize (Hall Hin). apply Bool.negb_true_iff in Hall. exact Hall.
Qed.
Lemma kb_20 : Int.eq (kb (19 + 1)) Int.zero = true. Proof. vm_compute. reflexivity. Qed.

(** Début d'un tour : de l'étiquette 14 au chargement de [msg[i+1]] (9 pas, dont l'envoi). *)
Definition T1 (S: regset) : regset := nextinstr (S # (IR X10) <- (Val.add (S ## X0) (Vint (Int.repr 0)))).
Definition T2 (S: regset) : regset := nextinstr ((T1 S) # (IR X11) <- (Genv.symbol_address ge 1%positive p0)).
Definition T3 (S: regset) : regset := nextinstr ((T2 S) # (IR X13) <- (Val.add ((T2 S) ## (X X11)) ((T2 S) ## (X X8)))).
Definition T4 (S: regset) (i: Z) : regset := nextinstr ((T3 S) # (IR X11) <- (Vint (kb i))).
Definition T5 (S: regset) (i: Z) : regset :=
  ((T4 S i) # PC <- (Genv.symbol_address ge 2%positive Ptrofs.zero)) # (IR X1) <- (Val.offset_ptr (T4 S i PC) Ptrofs.one).
Definition T6 (S: regset) (i: Z) : regset :=
  (set_pair (loc_external_result (ef_sig ef_send)) Vundef (undef_caller_save_regs (T5 S i))) # PC <- (T5 S i (IR X1)).
Definition T7 (S: regset) (i: Z) : regset := nextinstr ((T6 S i) # (IR X12) <- (Genv.symbol_address ge 1%positive p0)).
Definition T8 (S: regset) (i: Z) : regset := nextinstr ((T7 S i) # (IR X15) <- (Val.add ((T7 S i) ## (X X12)) ((T7 S i) ## (X X8)))).
Definition T9 (S: regset) (i: Z) : regset := nextinstr ((T8 S i) # (IR X14) <- (Vint (kb (i + 1)))).

Section Head.
Variables (S: regset) (i: Z).
Hypothesis HI : Inv i S.
Hypothesis Hi : 0 <= i <= 19.

Lemma TPC1 : T1 S PC = Vptr bmain (Ptrofs.repr 7). Proof. unfold T1. pcstep (proj1 HI). Qed.
Lemma TPC2 : T2 S PC = Vptr bmain (Ptrofs.repr 8). Proof. unfold T2. pcstep TPC1. Qed.
Lemma TPC3 : T3 S PC = Vptr bmain (Ptrofs.repr 9). Proof. unfold T3. pcstep TPC2. Qed.
Lemma TPC4 : T4 S i PC = Vptr bmain (Ptrofs.repr 10). Proof. unfold T4. pcstep TPC3. Qed.
Lemma TX8_1 : T1 S (IR X8) = Vint (Int.repr i). Proof. unfold T1, nextinstr. rewrite !Pregmap.gso by discriminate. exact (proj2 HI). Qed.
Lemma TX8_2 : T2 S (IR X8) = Vint (Int.repr i). Proof. unfold T2, nextinstr. rewrite !Pregmap.gso by discriminate. exact TX8_1. Qed.
Lemma TX11_2 : T2 S (IR X11) = Vptr bmsg p0.
Proof. unfold T2, nextinstr. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gss. exact symaddr_msg. Qed.
Lemma TX13_3 : T3 S (IR X13) = Vptr bmsg (Ptrofs.add p0 (Ptrofs.of_int (Int.repr i))).
Proof.
  unfold T3, nextinstr. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gss.
  change ((T2 S) ## (X X11)) with (T2 S (IR X11)). change ((T2 S) ## (X X8)) with (T2 S (IR X8)).
  rewrite TX11_2, TX8_2. simpl. rewrite Hp. reflexivity.
Qed.
Lemma TX10_4 : T4 S i (IR X10) = Vint n0. Proof. reflexivity. Qed.
Lemma TX11_4 : T4 S i (IR X11) = Vint (kb i). Proof. reflexivity. Qed.
Lemma TX1_5 : T5 S i (IR X1) = Vptr bmain (Ptrofs.repr 11).
Proof. unfold T5. rewrite Pregmap.gss. rewrite TPC4. simpl. f_equal. rewrite (padd1 10) by lia. reflexivity. Qed.
Lemma TPC5 : T5 S i PC = Vptr bsend Ptrofs.zero.
Proof. unfold T5. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gss. exact symaddr_send. Qed.
Lemma TPC6 : T6 S i PC = Vptr bmain (Ptrofs.repr 11). Proof. unfold T6. rewrite Pregmap.gss. exact TX1_5. Qed.
Lemma TX8_6 : T6 S i (IR X8) = Vint (Int.repr i).
Proof.
  unfold T6. rewrite Pregmap.gso by discriminate. rewrite res_send. cbn [set_pair]. rewrite Pregmap.gso by discriminate.
  rewrite ucs_x8. unfold T5. rewrite !Pregmap.gso by discriminate. unfold T4, nextinstr. rewrite !Pregmap.gso by discriminate.
  unfold T3, nextinstr. rewrite !Pregmap.gso by discriminate. exact TX8_2.
Qed.
Lemma TPC7 : T7 S i PC = Vptr bmain (Ptrofs.repr 12). Proof. unfold T7. pcstep TPC6. Qed.
Lemma TPC8 : T8 S i PC = Vptr bmain (Ptrofs.repr 13). Proof. unfold T8. pcstep TPC7. Qed.
Lemma TPC9 : T9 S i PC = Vptr bmain (Ptrofs.repr 14). Proof. unfold T9. pcstep TPC8. Qed.
Lemma TX12_7 : T7 S i (IR X12) = Vptr bmsg p0.
Proof. unfold T7, nextinstr. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gss. exact symaddr_msg. Qed.
Lemma TX8_7 : T7 S i (IR X8) = Vint (Int.repr i). Proof. unfold T7, nextinstr. rewrite !Pregmap.gso by discriminate. exact TX8_6. Qed.
Lemma TX15_8 : T8 S i (IR X15) = Vptr bmsg (Ptrofs.add p0 (Ptrofs.of_int (Int.repr i))).
Proof.
  unfold T8, nextinstr. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gss.
  change ((T7 S i) ## (X X12)) with (T7 S i (IR X12)). change ((T7 S i) ## (X X8)) with (T7 S i (IR X8)).
  rewrite TX12_7, TX8_7. simpl. rewrite Hp. reflexivity.
Qed.
Lemma TX8_9 : T9 S i (IR X8) = Vint (Int.repr i).
Proof. unfold T9, nextinstr. rewrite !Pregmap.gso by discriminate. unfold T8, nextinstr. rewrite !Pregmap.gso by discriminate. exact TX8_7. Qed.
Lemma TX14_9 : T9 S i (IR X14) = Vint (kb (i + 1)). Proof. reflexivity. Qed.

Lemma th6 : ops_ok ge addrf symtab S (Paddiw X10 X0 (Int.repr 0)). Proof. cbn [ops_ok]. exists Int.zero. reflexivity. Qed.
Lemma th7 : ops_ok ge addrf symtab (T1 S) (Ploadsymbol X11 1%positive p0).
Proof.
  cbn [ops_ok]. exists bmsg, 8352. split; [exact sym_msg|]. split; [reflexivity|].
  split. { intros z. rewrite laddr_other by exact msg_ne. unfold symaddr, base, bmsg. simpl. reflexivity. }
  split; [reflexivity|]. change (Ptrofs.unsigned p0) with 0. lia.
Qed.
Lemma th8 : memops_ok addrf mD (T2 S) (Paddw X13 (X X11) (X X8)).
Proof.
  cbn [memops_ok]. exists bmsg, p0, (Int.repr i). split; [exact TX11_2|]. split; [exact TX8_2|]. apply lin. exact msg_ne.
Qed.
Lemma th9 : memops_ok addrf mD (T3 S) (Plbu X11 X13 (Ofsimm p0)).
Proof.
  cbn [memops_ok]. exists bmsg, (Ptrofs.add p0 (Ptrofs.of_int (Int.repr i))), (kb i).
  split; [exact TX13_3|]. split; [rewrite addr_i0 by lia; apply load_msgi; lia|]. apply lin. exact msg_ne.
Qed.
Lemma th10 : ops_ok ge addrf symtab (T4 S i) (Pjal_s 2%positive signature_main).
Proof.
  cbn [ops_ok]. exists bsend, 8304. split; [exact sym_send|]. split; [reflexivity|].
  split. { rewrite laddr_other by (unfold bsend, bmain; discriminate). unfold symaddr, base, bsend, bmsg. simpl. reflexivity. }
  split; [unfold M32; lia | reflexivity].
Qed.
Lemma th11 : ops_ok ge addrf symtab (T6 S i) (Ploadsymbol X12 1%positive p0).
Proof.
  cbn [ops_ok]. exists bmsg, 8352. split; [exact sym_msg|]. split; [reflexivity|].
  split. { intros z. rewrite laddr_other by exact msg_ne. unfold symaddr, base, bmsg. simpl. reflexivity. }
  split; [reflexivity|]. change (Ptrofs.unsigned p0) with 0. lia.
Qed.
Lemma th12 : memops_ok addrf mD (T7 S i) (Paddw X15 (X X12) (X X8)).
Proof.
  cbn [memops_ok]. exists bmsg, p0, (Int.repr i). split; [exact TX12_7|]. split; [exact TX8_7|]. apply lin. exact msg_ne.
Qed.
Lemma th13 : memops_ok addrf mD (T8 S i) (Plbu X14 X15 (Ofsimm p1)).
Proof.
  cbn [memops_ok]. exists bmsg, (Ptrofs.add p0 (Ptrofs.of_int (Int.repr i))), (kb (i + 1)).
  split; [exact TX15_8|]. split; [rewrite addr_i1 by lia; apply load_msgi; lia|]. apply lin. exact msg_ne.
Qed.

Lemma ts6 : exec_instr ge fmain (Paddiw X10 X0 (Int.repr 0)) S mD = Next (T1 S) mD. Proof. reflexivity. Qed.
Lemma ts7 : exec_instr ge fmain (Ploadsymbol X11 1%positive p0) (T1 S) mD = Next (T2 S) mD. Proof. reflexivity. Qed.
Lemma ts8 : exec_instr ge fmain (Paddw X13 (X X11) (X X8)) (T2 S) mD = Next (T3 S) mD. Proof. reflexivity. Qed.
Lemma ts9 : exec_instr ge fmain (Plbu X11 X13 (Ofsimm p0)) (T3 S) mD = Next (T4 S i) mD.
Proof.
  cbn [exec_instr]. unfold exec_load. cbn [eval_offset]. change (T3 S X13) with (T3 S (IR X13)). rewrite TX13_3.
  cbn [Val.offset_ptr Mem.loadv]. rewrite addr_i0 by lia. rewrite load_msgi by lia.
  destruct (zle (i + size_chunk Mint8unsigned) Ptrofs.modulus) as [_|C]; [|exfalso; rewrite (ptrofs_modulus32 Hp) in C; simpl in C; lia].
  reflexivity.
Qed.
Lemma ts10 : exec_instr ge fmain (Pjal_s 2%positive signature_main) (T4 S i) mD = Next (T5 S i) mD. Proof. reflexivity. Qed.
Lemma ts11 : exec_instr ge fmain (Ploadsymbol X12 1%positive p0) (T6 S i) mD = Next (T7 S i) mD. Proof. reflexivity. Qed.
Lemma ts12 : exec_instr ge fmain (Paddw X15 (X X12) (X X8)) (T7 S i) mD = Next (T8 S i) mD. Proof. reflexivity. Qed.
Lemma ts13 : exec_instr ge fmain (Plbu X14 X15 (Ofsimm p1)) (T8 S i) mD = Next (T9 S i) mD.
Proof.
  cbn [exec_instr]. unfold exec_load. cbn [eval_offset]. change (T8 S i X15) with (T8 S i (IR X15)). rewrite TX15_8.
  cbn [Val.offset_ptr Mem.loadv]. rewrite addr_i1 by lia. rewrite load_msgi by lia.
  destruct (zle (i + 1 + size_chunk Mint8unsigned) Ptrofs.modulus) as [_|C]; [|exfalso; rewrite (ptrofs_modulus32 Hp) in C; simpl in C; lia].
  reflexivity.
Qed.

Lemma targs_send : extcall_arguments (T5 S i) mD (ef_sig ef_send) [Vint n0; Vint (kb i)].
Proof.
  unfold extcall_arguments.
  assert (E: loc_arguments (ef_sig ef_send) = [One (R R10); One (R R11)]) by (vm_compute; reflexivity).
  rewrite E.
  constructor; [constructor; exact (extcall_arg_reg (T5 S i) mD R10) |].
  constructor; [constructor; exact (extcall_arg_reg (T5 S i) mD R11) |].
  constructor.
Qed.

(** Le début d'un tour, avec une suite [K] qui part du chargement de [msg[i+1]]. *)
Lemma head (wa: W) t (Hext : external_call ef_send ge [Vint n0; Vint (kb i)] mD t Vundef mD) n rs2 m2
  (K: runx_ok ge fmain bmain 8216 symtab symaddr stubv stubr (T9 S i) mD n rs2 m2) :
  runx_ok ge fmain bmain 8216 symtab symaddr stubv stubr S mD (9 + n)%nat rs2 m2.
Proof.
  refine (xos 6 S mD _ (T1 S) mD (8+n)%nat rs2 m2 (proj1 HI) ltac:(lia) eq_refl (or_introl th6) ts6 _).
  refine (xos 7 (T1 S) mD _ (T2 S) mD (7+n)%nat rs2 m2 TPC1 ltac:(lia) eq_refl (or_introl th7) ts7 _).
  refine (xos 8 (T2 S) mD _ (T3 S) mD (6+n)%nat rs2 m2 TPC2 ltac:(lia) eq_refl (or_intror th8) ts8 _).
  refine (xos 9 (T3 S) mD _ (T4 S i) mD (5+n)%nat rs2 m2 TPC3 ltac:(lia) eq_refl (or_intror th9) ts9 _).
  refine (xos 10 (T4 S i) mD _ (T5 S i) mD (4+n)%nat rs2 m2 TPC4 ltac:(lia) eq_refl (or_introl th10) ts10 _).
  refine (XOV ge fmain bmain 8216 symtab symaddr stubv stubr (T5 S i) mD ef_send [Vint n0; Vint (kb i)] t bsend (Ptrofs.repr 11) 1 wa (3+n)%nat rs2 m2
            TPC5 fun_send targs_send Hext (or_introl (conj eq_refl (conj eq_refl stub_send_ok))) TX1_5 _ _ _).
  - rewrite (ptrofs_uns_repr Hp 11) by (unfold M32; lia). change (laddr bmain 8216 (fn_code fmain) symaddr bmain 11) with (addrf bmain 11). rewrite addr_main11. unfold M32. lia.
  - rewrite (ptrofs_uns_repr Hp 11) by (unfold M32; lia). change (laddr bmain 8216 (fn_code fmain) symaddr bmain 11) with (addrf bmain 11). rewrite addr_main11. reflexivity.
  - refine (xos 11 (T6 S i) mD _ (T7 S i) mD (2+n)%nat rs2 m2 TPC6 ltac:(lia) eq_refl (or_introl th11) ts11 _).
    refine (xos 12 (T7 S i) mD _ (T8 S i) mD (1+n)%nat rs2 m2 TPC7 ltac:(lia) eq_refl (or_intror th12) ts12 _).
    refine (xos 13 (T8 S i) mD _ (T9 S i) mD (0+n)%nat rs2 m2 TPC8 ltac:(lia) eq_refl (or_intror th13) ts13 _).
    exact K.
Qed.

End Head.

(** Fin d'un tour : de l'instruction d'index 14 (test de [msg[i+1]]) au retour de [sys_yield] et au saut vers l'étiquette 14. *)
Definition N10 (R: regset) : regset := nextinstr R.
Definition N11 (R: regset) : regset := nextinstr ((N10 R) # (IR X8) <- (Val.add ((N10 R) ## (X X8)) (Vint (Int.repr 1)))).
Definition N12 (R: regset) : regset := (N11 R) # PC <- (Vptr bmain (Ptrofs.repr 20)).
Definition W10 (R: regset) : regset := R # PC <- (Vptr bmain (Ptrofs.repr 18)).
Definition W11 (R: regset) : regset := nextinstr ((W10 R) # (IR X8) <- (Val.add ((W10 R) ## X0) (Vint (Int.repr 0)))).
Definition W12 (R: regset) : regset := nextinstr (W11 R).
Definition Y1 (R: regset) : regset :=
  (R # PC <- (Genv.symbol_address ge 3%positive Ptrofs.zero)) # (IR X1) <- (Val.offset_ptr (R PC) Ptrofs.one).
Definition Y2 (R: regset) : regset :=
  (set_pair (loc_external_result (ef_sig ef_yield)) Vundef (undef_caller_save_regs (Y1 R))) # PC <- (Y1 R (IR X1)).
Definition Y3 (R: regset) : regset := (Y2 R) # PC <- (Vptr bmain (Ptrofs.repr 6)).

Lemma add_repr a b : Int.add (Int.repr a) (Int.repr b) = Int.repr (a + b).
Proof.
  apply Int.eqm_samerepr. unfold Int.add. apply Int.eqm_add; apply Int.eqm_sym; apply Int.eqm_unsigned_repr.
Qed.

Lemma n0_repr : n0 = Int.repr 0. Proof. unfold n0. rewrite Int.add_zero_l. reflexivity. Qed.

Section Yield.
Variable R : regset.
Hypothesis HR : R PC = Vptr bmain (Ptrofs.repr 20).

Lemma YPC1 : Y1 R PC = Vptr byield Ptrofs.zero.
Proof. unfold Y1. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gss. exact symaddr_yield. Qed.
Lemma YX1 : Y1 R (IR X1) = Vptr bmain (Ptrofs.repr 21).
Proof. unfold Y1. rewrite Pregmap.gss. rewrite HR. simpl. f_equal. rewrite (padd1 20) by lia. reflexivity. Qed.
Lemma YPC2 : Y2 R PC = Vptr bmain (Ptrofs.repr 21). Proof. unfold Y2. rewrite Pregmap.gss. exact YX1. Qed.
Lemma YX8 : Y3 R (IR X8) = R (IR X8).
Proof.
  unfold Y3, Y2. rewrite !Pregmap.gso by discriminate. rewrite res_yield. cbn [set_pair]. rewrite Pregmap.gso by discriminate.
  rewrite ucs_x8. unfold Y1. rewrite !Pregmap.gso by discriminate. reflexivity.
Qed.
Lemma YPC3 : Y3 R PC = Vptr bmain (Ptrofs.repr 6). Proof. unfold Y3. rewrite Pregmap.gss. reflexivity. Qed.

Lemma yh20 : ops_ok ge addrf symtab R (Pjal_s 3%positive signature_main).
Proof.
  cbn [ops_ok]. exists byield, 8336. split; [exact sym_yield|]. split; [reflexivity|].
  split. { rewrite laddr_other by (unfold byield, bmain; discriminate). unfold symaddr, base, byield, bmsg, bsend. simpl. reflexivity. }
  split; [unfold M32; lia | reflexivity].
Qed.
Lemma ys20 : exec_instr ge fmain (Pjal_s 3%positive signature_main) R mD = Next (Y1 R) mD. Proof. reflexivity. Qed.
Lemma yh21 : ops_ok ge addrf symtab (Y2 R) (Pj_l 14%positive). Proof. cbn [ops_ok]. exact I. Qed.
Lemma ys21 : exec_instr ge fmain (Pj_l 14%positive) (Y2 R) mD = Next (Y3 R) mD.
Proof.
  cbn [exec_instr]. unfold goto_label. rewrite YPC2.
  assert (E: label_pos 14%positive 0 (fn_code fmain) = Some 6) by (vm_compute; reflexivity).
  rewrite E. reflexivity.
Qed.
Lemma yargs : extcall_arguments (Y1 R) mD (ef_sig ef_yield) [].
Proof.
  unfold extcall_arguments.
  assert (E: loc_arguments (ef_sig ef_yield) = []) by (vm_compute; reflexivity).
  rewrite E. constructor.
Qed.

Lemma yield_part t2 (wb: W) (Hext2 : external_call ef_yield ge [] mD t2 Vundef mD) n rs2 m2
  (K: runx_ok ge fmain bmain 8216 symtab symaddr stubv stubr (Y3 R) mD n rs2 m2) :
  runx_ok ge fmain bmain 8216 symtab symaddr stubv stubr R mD (3 + n)%nat rs2 m2.
Proof.
  refine (xos 20 R mD _ (Y1 R) mD (2+n)%nat rs2 m2 HR ltac:(lia) eq_refl (or_introl yh20) ys20 _).
  refine (XOV ge fmain bmain 8216 symtab symaddr stubv stubr (Y1 R) mD ef_yield [] t2 byield (Ptrofs.repr 21) 0 wb (1+n)%nat rs2 m2
            YPC1 fun_yield yargs Hext2 (or_intror (conj eq_refl (conj eq_refl stub_yield_ok))) YX1 _ _ _).
  - rewrite (ptrofs_uns_repr Hp 21) by (unfold M32; lia). change (laddr bmain 8216 (fn_code fmain) symaddr bmain 21) with (addrf bmain 21). rewrite addr_main21. unfold M32. lia.
  - rewrite (ptrofs_uns_repr Hp 21) by (unfold M32; lia). change (laddr bmain 8216 (fn_code fmain) symaddr bmain 21) with (addrf bmain 21). rewrite addr_main21. reflexivity.
  - refine (xos 21 (Y2 R) mD _ (Y3 R) mD n rs2 m2 YPC2 ltac:(lia) eq_refl (or_introl yh21) ys21 _).
    exact K.
Qed.
End Yield.

Section Tail.
Variables (R: regset) (i: Z).
Hypotheses (HPC: R PC = Vptr bmain (Ptrofs.repr 14)) (H8: R (IR X8) = Vint (Int.repr i)) (H14: R (IR X14) = Vint (kb (i + 1))).
Hypothesis Hi : 0 <= i <= 19.

Lemma th14 : ops_ok ge addrf symtab R (Pbeqw (X X14) X0 4%positive).
Proof. cbn [ops_ok]. split; [exists (kb (i+1)); exact H14 | exists Int.zero; reflexivity]. Qed.

Lemma NPC10 : N10 R PC = Vptr bmain (Ptrofs.repr 15). Proof. unfold N10. pcstep HPC. Qed.
Lemma NX8_10 : N10 R (IR X8) = Vint (Int.repr i). Proof. unfold N10, nextinstr. rewrite Pregmap.gso by discriminate. exact H8. Qed.
Lemma NPC11 : N11 R PC = Vptr bmain (Ptrofs.repr 16). Proof. unfold N11. pcstep NPC10. Qed.
Lemma NPC12 : N12 R PC = Vptr bmain (Ptrofs.repr 20). Proof. unfold N12. rewrite Pregmap.gss. reflexivity. Qed.
Lemma NX8_12 : N12 R (IR X8) = Vint (Int.repr (i + 1)).
Proof.
  unfold N12. rewrite Pregmap.gso by discriminate. unfold N11, nextinstr. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gss.
  change ((N10 R) ## (X X8)) with (N10 R (IR X8)). rewrite NX8_10. simpl. rewrite add_repr. reflexivity.
Qed.

Lemma th15 : ops_ok ge addrf symtab (N10 R) (Paddiw X8 (X X8) (Int.repr 1)). Proof. cbn [ops_ok]. exists (Int.repr i). exact NX8_10. Qed.
Lemma th16 : ops_ok ge addrf symtab (N11 R) (Pj_l 2%positive). Proof. cbn [ops_ok]. exact I. Qed.
Lemma ts14n : i <= 18 -> exec_instr ge fmain (Pbeqw (X X14) X0 4%positive) R mD = Next (N10 R) mD.
Proof.
  intros H. cbn [exec_instr]. change (R ## (X X14)) with (R (IR X14)). rewrite H14.
  unfold Val.cmpu_bool, Int.cmpu. cbn [get0w]. rewrite (kb_nz i ltac:(lia)). reflexivity.
Qed.
Lemma ts15 : exec_instr ge fmain (Paddiw X8 (X X8) (Int.repr 1)) (N10 R) mD = Next (N11 R) mD. Proof. reflexivity. Qed.
Lemma ts16 : exec_instr ge fmain (Pj_l 2%positive) (N11 R) mD = Next (N12 R) mD.
Proof.
  cbn [exec_instr]. unfold goto_label. rewrite NPC11.
  assert (E: label_pos 2%positive 0 (fn_code fmain) = Some 20) by (vm_compute; reflexivity).
  rewrite E. reflexivity.
Qed.

Lemma tail_n t2 (wb: W) (Hext2 : external_call ef_yield ge [] mD t2 Vundef mD) (Hi18 : i <= 18) n rs2 m2
  (K: runx_ok ge fmain bmain 8216 symtab symaddr stubv stubr (Y3 (N12 R)) mD n rs2 m2) :
  runx_ok ge fmain bmain 8216 symtab symaddr stubv stubr R mD (6 + n)%nat rs2 m2.
Proof.
  refine (xos 14 R mD _ (N10 R) mD (5+n)%nat rs2 m2 HPC ltac:(lia) eq_refl (or_introl th14) (ts14n Hi18) _).
  refine (xos 15 (N10 R) mD _ (N11 R) mD (4+n)%nat rs2 m2 NPC10 ltac:(lia) eq_refl (or_introl th15) ts15 _).
  refine (xos 16 (N11 R) mD _ (N12 R) mD (3+n)%nat rs2 m2 NPC11 ltac:(lia) eq_refl (or_introl th16) ts16 _).
  exact (yield_part (N12 R) NPC12 t2 wb Hext2 n rs2 m2 K).
Qed.

Lemma WPC10 : W10 R PC = Vptr bmain (Ptrofs.repr 18). Proof. unfold W10. rewrite Pregmap.gss. reflexivity. Qed.
Lemma WPC11 : W11 R PC = Vptr bmain (Ptrofs.repr 19). Proof. unfold W11. pcstep WPC10. Qed.
Lemma WPC12 : W12 R PC = Vptr bmain (Ptrofs.repr 20). Proof. unfold W12. pcstep WPC11. Qed.
Lemma WX8_12 : W12 R (IR X8) = Vint (Int.repr 0).
Proof.
  unfold W12, nextinstr. rewrite Pregmap.gso by discriminate. unfold W11, nextinstr. rewrite Pregmap.gso by discriminate.
  rewrite Pregmap.gss. simpl. rewrite Int.add_zero_l. reflexivity.
Qed.
Lemma th18 : ops_ok ge addrf symtab (W10 R) (Paddiw X8 X0 (Int.repr 0)). Proof. cbn [ops_ok]. exists Int.zero. reflexivity. Qed.
Lemma th19 : ops_ok ge addrf symtab (W11 R) (Plabel 2%positive). Proof. cbn [ops_ok]. exact I. Qed.
Lemma ts14w : i = 19 -> exec_instr ge fmain (Pbeqw (X X14) X0 4%positive) R mD = Next (W10 R) mD.
Proof.
  intros H. subst i. cbn [exec_instr]. change (R ## (X X14)) with (R (IR X14)). rewrite H14.
  unfold Val.cmpu_bool, Int.cmpu. cbn [get0w]. rewrite kb_20. unfold eval_branch, goto_label.
  assert (E: label_pos 4%positive 0 (fn_code fmain) = Some 18) by (vm_compute; reflexivity).
  rewrite E. rewrite HPC. reflexivity.
Qed.
Lemma ts18 : exec_instr ge fmain (Paddiw X8 X0 (Int.repr 0)) (W10 R) mD = Next (W11 R) mD. Proof. reflexivity. Qed.
Lemma ts19 : exec_instr ge fmain (Plabel 2%positive) (W11 R) mD = Next (W12 R) mD. Proof. reflexivity. Qed.

Lemma tail_w t2 (wb: W) (Hext2 : external_call ef_yield ge [] mD t2 Vundef mD) (Hi19 : i = 19) n rs2 m2
  (K: runx_ok ge fmain bmain 8216 symtab symaddr stubv stubr (Y3 (W12 R)) mD n rs2 m2) :
  runx_ok ge fmain bmain 8216 symtab symaddr stubv stubr R mD (6 + n)%nat rs2 m2.
Proof.
  refine (xos 14 R mD _ (W10 R) mD (5+n)%nat rs2 m2 HPC ltac:(lia) eq_refl (or_introl th14) (ts14w Hi19) _).
  refine (xos 18 (W10 R) mD _ (W11 R) mD (4+n)%nat rs2 m2 WPC10 ltac:(lia) eq_refl (or_introl th18) ts18 _).
  refine (xos 19 (W11 R) mD _ (W12 R) mD (3+n)%nat rs2 m2 WPC11 ltac:(lia) eq_refl (or_introl th19) ts19 _).
  exact (yield_part (W12 R) WPC12 t2 wb Hext2 n rs2 m2 K).
Qed.
End Tail.


Definition nxt (i: Z) : Z := if Z.eqb i 19 then 0 else i + 1.

(** Un tour entier : de l'étiquette 14 avec [x8 = i] à l'étiquette 14 avec [x8 = nxt i], 15 pas. *)
Lemma tour (S: regset) (i: Z) (HI: Inv i S) (Hi: 0 <= i <= 19) (wa wb: W)
  (Hs : exists t, external_call ef_send ge [Vint n0; Vint (kb i)] mD t Vundef mD)
  (Hy : exists t, external_call ef_yield ge [] mD t Vundef mD) :
  exists S', Inv (nxt i) S' /\ forall n rs2 m2,
    runx_ok ge fmain bmain 8216 symtab symaddr stubv stubr S' mD n rs2 m2 ->
    runx_ok ge fmain bmain 8216 symtab symaddr stubv stubr S mD (15 + n)%nat rs2 m2.
Proof.
  destruct Hs as [ts Hs]. destruct Hy as [ty Hy].
  destruct (Z.eq_dec i 19) as [E|N].
  - subst i. exists (Y3 (W12 (T9 S 19))). split.
    + unfold nxt. simpl. split; [apply YPC3 | rewrite YX8; apply WX8_12].
    + intros n rs2 m2 K.
      refine (head S 19 HI Hi wa ts Hs (6+n)%nat rs2 m2 _).
      exact (tail_w (T9 S 19) 19 (TPC9 S 19 HI) (TX8_9 S 19 HI) (TX14_9 S 19) Hi ty wb Hy eq_refl n rs2 m2 K).
  - assert (Hi18 : i <= 18) by lia.
    exists (Y3 (N12 (T9 S i))). split.
    + unfold nxt. destruct (Z.eqb i 19) eqn:Eb; [apply Z.eqb_eq in Eb; congruence|].
      split; [apply YPC3 | rewrite YX8; exact (NX8_12 (T9 S i) i (TX8_9 S i HI))].
    + intros n rs2 m2 K.
      refine (head S i HI Hi wa ts Hs (6+n)%nat rs2 m2 _).
      exact (tail_n (T9 S i) i (TPC9 S i HI) (TX8_9 S i HI) (TX14_9 S i) Hi ty wb Hy Hi18 n rs2 m2 K).
Qed.

Lemma prelude n rs2 m2 (K: runx_ok ge fmain bmain 8216 symtab symaddr stubv stubr Q6 mD n rs2 m2) :
  runx_ok ge fmain bmain 8216 symtab symaddr stubv stubr rs0 m0 (6 + n)%nat rs2 m2.
Proof.
  refine (xos 0 Q0 m0 (Pallocframe 16 p0) Q1 mB (5+n)%nat rs2 m2 PC0 ltac:(lia) eq_refl (or_intror h0) step0 _).
  refine (xos 1 Q1 mB (Psw X1 X2 (Ofsimm p4)) Q2 mC (4+n)%nat rs2 m2 PC1 ltac:(lia) eq_refl (or_intror h1) step1 _).
  refine (xos 2 Q2 mC (Pcfi_rel_offset (Int.repr 4)) Q3 mC (3+n)%nat rs2 m2 PC2 ltac:(lia) eq_refl (or_introl I) step2 _).
  refine (xos 3 Q3 mC (Psw_a X8 X2 (Ofsimm p8)) Q4 mD (2+n)%nat rs2 m2 PC3 ltac:(lia) eq_refl (or_intror h3) step3 _).
  refine (xos 4 Q4 mD (Paddiw X8 X0 (Int.repr 0)) Q5 mD (1+n)%nat rs2 m2 PC4 ltac:(lia) eq_refl (or_introl h4) step4 _).
  refine (xos 5 Q5 mD (Plabel 14%positive) Q6 mD n rs2 m2 PC5 ltac:(lia) eq_refl (or_introl I) step5 _).
  exact K.
Qed.

Lemma Inv_Q6 : Inv 0 Q6.
Proof. split; [exact PC6 | ]. rewrite <- (n0_repr). reflexivity. Qed.

Lemma tours (wf: nat -> W)
  (Hs : forall i, 0 <= i <= 19 -> exists t, external_call ef_send ge [Vint n0; Vint (kb i)] mD t Vundef mD)
  (Hy : exists t, external_call ef_yield ge [] mD t Vundef mD) :
  forall (k c: nat) (i: Z) (S: regset), 0 <= i <= 19 -> Inv i S ->
   exists S', Inv ((i + Z.of_nat k) mod 20) S' /\ forall n rs2 m2,
     runx_ok ge fmain bmain 8216 symtab symaddr stubv stubr S' mD n rs2 m2 ->
     runx_ok ge fmain bmain 8216 symtab symaddr stubv stubr S mD (k * 15 + n)%nat rs2 m2.
Proof.
  induction k as [|k IH]; intros c i S Hi HI.
  - exists S. split.
    + replace ((i + Z.of_nat 0) mod 20) with i; [exact HI|]. simpl. rewrite Z.add_0_r. symmetry. apply Z.mod_small. lia.
    + intros n rs2 m2 K. exact K.
  - destruct (tour S i HI Hi (wf c) (wf (Datatypes.S c)) (Hs i Hi) Hy) as (S1 & HI1 & K1).
    assert (Hi1 : 0 <= nxt i <= 19).
    { unfold nxt. destruct (Z.eqb i 19) eqn:E; [apply Z.eqb_eq in E | apply Z.eqb_neq in E]; lia. }
    destruct (IH (Datatypes.S (Datatypes.S c)) (nxt i) S1 Hi1 HI1) as (S2 & HI2 & K2).
    exists S2. split.
    + replace ((i + Z.of_nat (Datatypes.S k)) mod 20) with ((nxt i + Z.of_nat k) mod 20); [exact HI2|].
      unfold nxt. rewrite Nat2Z.inj_succ. destruct (Z.eqb i 19) eqn:E; [apply Z.eqb_eq in E | apply Z.eqb_neq in E].
      * subst i. rewrite <- (Z.mod_add (0 + Z.of_nat k) 1 20) by lia. f_equal. lia.
      * f_equal. lia.
    + intros n rs2 m2 K. apply K1. apply K2. exact K.
Qed.

(** Nombre quelconque de tours : après le démarrage (6 pas) et [k] tours de 15 pas, l'état de CompCert est à l'étiquette 14
    avec [x8 = k mod 20], et le calcul de riscv-coq est en relation avec lui.  Chaque appel externe reçoit sa propre valeur
    [wf c] dans [a1] (toute fonction [wf]) ; hypothèses : l'instance de [external_functions_sem] laisse la mémoire inchangée
    et rend [Vundef] à chaque appel, pour chaque octet de [msg] envoyé. *)
Theorem producer_run_loop (wf: nat -> W)
  (Hs : forall i, 0 <= i <= 19 -> exists t, external_call ef_send ge [Vint n0; Vint (kb i)] mD t Vundef mD)
  (Hy : exists t, external_call ef_yield ge [] mD t Vundef mD) (k: nat) :
  exists S' (Ls: list seg), Inv (Z.of_nat k mod 20) S' /\
    runx_ok ge fmain bmain 8216 symtab symaddr stubv stubr rs0 m0 (6 + (k * 15 + 0)) S' mD /\
    stepsSegs addrf Ls s0 (fun s2 => srel addrf S' s2 /\ mrel addrf mD s2).
Proof.
  destruct (tours wf Hs Hy k 0%nat 0 Q6 ltac:(lia) Inv_Q6) as (S' & HI & K).
  assert (R := prelude (k * 15 + 0)%nat S' mD (K 0%nat S' mD (XO0 ge fmain bmain 8216 symtab symaddr stubv stubr S' mD))).
  destruct (Producer_main_link_hyps Hp) as (ls & L & Hlay & Hexp & Ha0 & Hlen & Hrange).
  destruct (sim_runx ge fmain bmain addr_main symtab ls L symaddr Hp big_endian_false Hlay Hexp Ha0 Hrange Hlen stubv stubr
              (6 + (k * 15 + 0)) rs0 m0 S' mD R) as [Ls HLs].
  exists S', Ls. split; [|split].
  - rewrite Z.add_0_l in HI. exact HI.
  - exact R.
  - exact (HLs s0 srel0 mrel0).
Qed.

End Mem0.

Theorem producer_init_mem : exists m0, Genv.init_mem prog = Some m0.
Proof. exact init_mem_ex. Qed.

End Prod.
