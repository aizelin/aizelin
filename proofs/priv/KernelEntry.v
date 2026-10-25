(** * J4.2 : le stub [trap_entry].

    Programme (mode M, à l'adresse [mtvec]) :
    - [csrrw sp, mscratch, sp] : [sp] ← adresse de la zone de contexte, [mscratch] ← [sp] utilisateur ;
    - [sw xr, 4r(sp)] pour r = 1, 3..31 : sauvegarde des registres ;
    - [csrr t0, mscratch ; sw t0, 8(sp)] : sauvegarde du [sp] utilisateur ;
    - [csrr t0, mepc ; sw t0, 128(sp)], [mcause] à 132, [mtval] à 136 ;
    - [csrw mscratch, zero] (mode M : [mscratch] = 0, convention K2) ;
    - [lw sp, 140(sp)] : pile du noyau (rangée par le noyau dans le contexte) ;
    - [jal ra, kernel_trap]. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import coqutil.Map.Properties.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.CSR.
Require Import riscv.Utility.Encode.
Require Import riscv.Platform.Memory.
Require Import riscv.Spec.Primitives.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import processor.PrivPlatform.
Require Import processor.CsrSpec.
Require Import processor.KernelMem.
Require Import processor.KernelTrip.
Require Import processor.KernelSaves.
Import ListNotations.

Local Open Scope Z_scope.

Section KernelEntry.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.

  (** * Registres *)
  Lemma getReg_setReg_same (regs: Registers) r v : 0 < r < 32 -> getReg (setReg r v regs) r = v.
  Proof.
    intros H.
    assert (E1: (0 <? r) = true) by (apply Z.ltb_lt; lia).
    assert (E2: (r <? 32) = true) by (apply Z.ltb_lt; lia).
    cbv [getReg setReg]. rewrite E1, E2. cbn [andb].
    rewrite map.get_put_same. reflexivity.
  Qed.

  Lemma getReg_setReg_diff (regs: Registers) r r' v : r <> r' -> getReg (setReg r v regs) r' = getReg regs r'.
  Proof.
    intros H. cbv [getReg setReg].
    destruct (((0 <? r) && (r <? 32))%bool) eqn:E; [|reflexivity].
    destruct (((0 <? r') && (r' <? 32))%bool) eqn:E'; [|reflexivity].
    rewrite map.get_put_diff by (intros ->; exact (H eq_refl)). reflexivity.
  Qed.

  (** Version « carte » : [map.get] (et non [getReg]), pour l'initialisation des registres. *)
  Lemma mget_setReg_same (regs: Registers) r v : 0 < r < 32 -> map.get (setReg r v regs) r = Some v.
  Proof.
    intros H.
    assert (E1: (0 <? r) = true) by (apply Z.ltb_lt; lia).
    assert (E2: (r <? 32) = true) by (apply Z.ltb_lt; lia).
    cbv [setReg]. rewrite E1, E2. cbn [andb]. apply map.get_put_same.
  Qed.

  Lemma mget_setReg_diff (regs: Registers) r r' v : r <> r' -> map.get (setReg r v regs) r' = map.get regs r'.
  Proof.
    intros H. cbv [setReg].
    destruct (((0 <? r) && (r <? 32))%bool) eqn:E; [|reflexivity].
    apply map.get_put_diff. intros ->. exact (H eq_refl).
  Qed.

  Lemma getReg_0 (regs: Registers) : getReg regs 0 = ZToReg 0.
  Proof. reflexivity. Qed.

  Ltac lia32 := try (change (2 ^ 32) with 4294967296 in *); lia.

  (** * Arithmétique d'adresses *)
  Lemma far_of_Z (a b: word) :
    Zmod.unsigned a mod 4 = 0 -> Zmod.unsigned b mod 4 = 0 -> Zmod.unsigned a <> Zmod.unsigned b -> far a b.
  Proof.
    intros Ha Hb Hne. cbv [far]. rewrite !Zmod.unsigned_sub.
    pose proof (bits.unsigned_range a) as Ra. pose proof (bits.unsigned_range b) as Rb.
    subst width. specialize (Ra ltac:(lia)). specialize (Rb ltac:(lia)).
    change (2 ^ 32) with 4294967296 in *.
    set (x := Zmod.unsigned a) in *. set (y := Zmod.unsigned b) in *.
    assert (Hm: forall u v, 0 <= u < 4294967296 -> 0 <= v < 4294967296 -> u < v ->
              (v - u) mod 4294967296 = v - u /\ (u - v) mod 4294967296 = u - v + 4294967296).
    { intros u v Hu Hv Huv. split.
      - apply Z.mod_small; lia.
      - rewrite <-(Z.mod_add (u - v) 1 4294967296) by lia. apply Z.mod_small; lia. }
    apply Z.mod_divide in Ha; [|lia]. apply Z.mod_divide in Hb; [|lia].
    destruct Ha as [a' Ha]. destruct Hb as [b' Hb].
    destruct (Z.lt_ge_cases x y) as [Hl|Hg].
    - destruct (Hm x y Ra Rb Hl) as [H1 H2]. rewrite H1, H2. split; lia.
    - assert (Hl: y < x) by lia. destruct (Hm y x Rb Ra Hl) as [H1 H2]. rewrite H1, H2. split; lia.
  Qed.

  Lemma unsigned_slot (ctx: word) o :
    0 <= o -> Zmod.unsigned ctx + o < 2 ^ 32 -> Zmod.unsigned (slot ctx o) = Zmod.unsigned ctx + o.
  Proof.
    intros H0 H1. subst width. cbv [slot].
    pose proof (bits.unsigned_range ctx) as R. specialize (R ltac:(lia32)).
    change (Utility.add ctx (ZToReg o)) with (Zmod.add ctx (Zmod.of_Z (2 ^ 32) o)).
    rewrite Zmod.unsigned_add, Zmod.unsigned_of_Z.
    rewrite (Z.mod_small o) by lia32.
    apply Z.mod_small. lia32.
  Qed.

  Lemma unsigned_add4 (pc: word) :
    Zmod.unsigned pc + 4 < 2 ^ 32 -> Zmod.unsigned (Zmod.add pc 4) = Zmod.unsigned pc + 4.
  Proof.
    intros H. subst width. rewrite Zmod.unsigned_add.
    change (Zmod.unsigned (4 : Zmod (2 ^ 32))) with 4.
    apply Z.mod_small. pose proof (bits.unsigned_range pc) as R. specialize (R ltac:(lia32)). lia32.
  Qed.

  (** [n] mots de code à partir de [pc], tous alignés, hors de la fenêtre [a, a+4[. *)
  Lemma FarCode_of_Z (a: word) :
    Zmod.unsigned a mod 4 = 0 ->
    forall n (pc: word), Zmod.unsigned pc mod 4 = 0 -> Zmod.unsigned pc + 4 * Z.of_nat n < 2 ^ 32 ->
    (Zmod.unsigned a + 4 <= Zmod.unsigned pc \/ Zmod.unsigned pc + 4 * Z.of_nat n <= Zmod.unsigned a) ->
    FarCode a pc n.
  Proof.
    intros Ha. induction n as [|n IH]; intros pc Hpc Hlt Hd; [exact I|].
    cbn [FarCode]. split.
    - apply far_of_Z; [exact Ha|exact Hpc|]. lia32.
    - assert (Hu: Zmod.unsigned (Zmod.add pc 4) = Zmod.unsigned pc + 4)
        by (apply unsigned_add4; lia).
      apply IH; rewrite Hu.
      + replace (Zmod.unsigned pc + 4) with (Zmod.unsigned pc + 1 * 4) by lia32.
        rewrite Z.mod_add by lia32. exact Hpc.
      + lia32.
      + lia32.
  Qed.

  Lemma adv_add (pc: word) a b : adv (adv pc a) b = adv pc (a + b).
  Proof. revert pc; induction a as [|a IH]; intros pc; [reflexivity|]. cbn [adv Nat.add]. apply IH. Qed.

  Lemma unsigned_adv n : forall (pc: word),
    Zmod.unsigned pc + 4 * Z.of_nat n < 2 ^ 32 ->
    Zmod.unsigned (adv pc n) = Zmod.unsigned pc + 4 * Z.of_nat n.
  Proof.
    induction n as [|n IH]; intros pc H; cbn [adv]; [lia32|].
    rewrite IH.
    - rewrite unsigned_add4 by lia32. lia32.
    - rewrite unsigned_add4 by lia32. lia32.
  Qed.

  (** Effet d'une phase sur la mémoire et les xaddrs : tout ce qui est loin des mots de contexte [S]
      est inchangé. *)
  Definition Unch (ctx: word) (S: list Z) (mem mem': Mem) (xa xa': XAddrs) : Prop :=
    (forall p, (forall o, In o S -> far (slot ctx o) p) -> Memory.load_Z mem' p 4 = Memory.load_Z mem p 4) /\
    (forall p, (forall o, In o S -> far (slot ctx o) p) -> isXAddr4 p xa -> isXAddr4 p xa').

  Lemma Unch_refl ctx S mem xa : Unch ctx S mem mem xa xa.
  Proof. split; [intros; reflexivity|intros; assumption]. Qed.

  Lemma Unch_trans ctx S1 S2 mem1 mem2 mem3 xa1 xa2 xa3 :
    Unch ctx S1 mem1 mem2 xa1 xa2 -> Unch ctx S2 mem2 mem3 xa2 xa3 ->
    Unch ctx (S1 ++ S2) mem1 mem3 xa1 xa3.
  Proof.
    intros [U1 X1] [U2 X2]. split.
    - intros p Hp. rewrite (U2 p), (U1 p); try reflexivity;
        intros o Ho; apply Hp; apply in_or_app; auto.
    - intros p Hp Hx. apply (X2 p); [intros o Ho; apply Hp; apply in_or_app; auto|].
      apply (X1 p); [intros o Ho; apply Hp; apply in_or_app; auto|exact Hx].
  Qed.

  Lemma Unch_mono ctx S S' mem mem' xa xa' :
    (forall o, In o S -> In o S') -> Unch ctx S mem mem' xa xa' -> Unch ctx S' mem mem' xa xa'.
  Proof.
    intros Hs [U X]. split; [intros p Hp; apply U|intros p Hp; apply X]; intros o Ho; apply Hp; apply Hs; exact Ho.
  Qed.

  Lemma CodeAt_unch ctx S mem mem' xa xa' l :
    Unch ctx S mem mem' xa xa' ->
    forall pc, (forall o, In o S -> FarCode (slot ctx o) pc (length l)) ->
    CodeAt mem pc l -> CodeAt mem' pc l.
  Proof.
    intros [U _]. induction l as [|i l IH]; intros pc Hf Hc; [exact I|].
    cbn [CodeAt length] in *. destruct Hc as (H1 & H2 & H3).
    split; [|split; [exact H2|]].
    - rewrite (U pc); [exact H1|]. intros o Ho. exact (proj1 (Hf o Ho)).
    - apply IH; [|exact H3]. intros o Ho. exact (proj2 (Hf o Ho)).
  Qed.

  Lemma XAt_unch ctx S mem mem' xa xa' :
    Unch ctx S mem mem' xa xa' ->
    forall n pc, (forall o, In o S -> FarCode (slot ctx o) pc n) -> XAt xa pc n -> XAt xa' pc n.
  Proof.
    intros [_ X]. induction n as [|n IH]; intros pc Hf Hx; [exact I|].
    cbn [XAt] in *. destruct Hx as [H1 H2]. split.
    - apply (X pc); [intros o Ho; exact (proj1 (Hf o Ho))|exact H1].
    - apply IH; [|exact H2]. intros o Ho. exact (proj2 (Hf o Ho)).
  Qed.

  Lemma FarCode_add_split (a pc: word) n m : FarCode a pc (n + m) -> FarCode a pc n /\ FarCode a (adv pc n) m.
  Proof. apply FarCode_add. Qed.

  (** Les mots de la zone de contexte : décalages multiples de 4 dans [0, 144[. *)
  Definition zone_p (o: Z) : Prop := 0 <= o < 144 /\ o mod 4 = 0.

  Lemma zone_slot (ctx: word) :
    Zmod.unsigned ctx mod 4 = 0 -> Zmod.unsigned ctx + 144 <= 2 ^ 32 ->
    (forall o, zone_p o -> Zmod.unsigned (slot ctx o) mod 4 = 0) /\
    (forall o o', zone_p o -> zone_p o' -> o <> o' -> far (slot ctx o) (slot ctx o')).
  Proof.
    intros Hc Hb.
    assert (Hu: forall o, zone_p o -> Zmod.unsigned (slot ctx o) = Zmod.unsigned ctx + o).
    { intros o [Ho Hm]. apply unsigned_slot; lia32. }
    assert (Hm4: forall o, zone_p o -> Zmod.unsigned (slot ctx o) mod 4 = 0).
    { intros o Ho. rewrite (Hu o Ho). destruct Ho as [_ Hm].
      rewrite Z.add_mod by lia. rewrite Hc, Hm. reflexivity. }
    split; [exact Hm4|].
    intros o o' Ho Ho' Hne. apply far_of_Z; [apply Hm4; exact Ho|apply Hm4; exact Ho'|].
    rewrite (Hu o Ho), (Hu o' Ho'). lia.
  Qed.

  Lemma Trip_csr_save pc regs mem xa lg h ctx c o :
    perm_trap Machine false c = false -> ccls_of (lookupCSR c) = CFive ->
    getReg regs 2 = ctx -> zone_p o ->
    (forall o, zone_p o -> Zmod.unsigned (slot ctx o) mod 4 = 0) ->
    (forall o o', zone_p o -> zone_p o' -> o <> o' -> far (slot ctx o) (slot ctx o')) ->
    (exists z, Memory.load_Z mem (slot ctx o) 4 = Some z) ->
    CodeAt mem pc [CSRInstruction (Csrrs 5 0 c); IInstruction (Sw 2 5 o)] ->
    XAt xa pc 2 ->
    FarCode (slot ctx o) pc 2 ->
    exists mem' xa',
      Trip 2 (St pc regs mem xa lg h)
           (St (adv pc 2) (setReg 5 (ZToReg (csr_get h (lookupCSR c))) regs) mem' xa' lg h) /\
      Memory.load_Z mem' (slot ctx o) 4 =
        Some (Zmod.unsigned (regToInt32 (ZToReg (csr_get h (lookupCSR c))))) /\
      Unch ctx [o] mem mem' xa xa' /\ mem' = stw ctx o (ZToReg (csr_get h (lookupCSR c))) mem /\ xa' = invalidateWrittenXAddrs 4 (slot ctx o) xa.
  Proof.
    intros Hp Hc Hr2 Ho Hal Hfar Hrd (Hl1 & Hv1 & Hl2 & Hv2 & _) (Hx1 & Hx2 & _) Hfc.
    set (v := ZToReg (csr_get h (lookupCSR c))).
    pose proof (Trip_csrr (Hw := Hw) pc regs mem xa lg h 5 c Hp Hc (conj Hx1 (conj Hl1 Hv1))) as T1.
    assert (Hr2': getReg (setReg 5 v regs) 2 = ctx).
    { rewrite getReg_setReg_diff by lia. exact Hr2. }
    destruct (Trip_saves (Hw := Hw) 2 ctx zone_p [(5, o)] (Zmod.add pc 4) (setReg 5 v regs) mem xa lg h
                Hr2' (NoDup_cons o (fun H : In o (@nil Z) => H) (NoDup_nil _))) as (mem' & xa' & T2 & Hs & Hu & Hxs & Hmm & Hxx).
    - intros p [<-|[]]. exact Ho.
    - exact Hal.
    - exact Hfar.
    - intros o' [<-|[]]. exact Hrd.
    - cbn [map CodeAt fst snd]. split; [exact Hl2|split; [exact Hv2|exact I]].
    - cbn [length XAt]. split; [exact Hx2|exact I].
    - intros o' [<-|[]]. cbn [length]. exact (proj2 Hfc).
    - exists mem', xa'. split; [|split].
      + exact (Trip_seq _ _ _ _ _ T1 T2).
      + pose proof (Hs 5 o (or_introl eq_refl)) as H. rewrite getReg_setReg_same in H by lia. exact H.
      + split; [split; [exact Hu|exact Hxs]|split].
        * rewrite Hmm. cbn [saves_mem]. rewrite getReg_setReg_same by lia. reflexivity.
        * rewrite Hxx. cbn [saves_xa]. reflexivity.
  Qed.

  (** * Le programme *)
  Definition save_regs : list Z :=
    [1; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31].
  Definition save_list : list (Z * Z) := map (fun r => (r, 4 * r)) save_regs.
  Definition save_code : list Instruction := map (fun p => IInstruction (Sw 2 (fst p) (snd p))) save_list.
  Definition entry_c (c o: Z) : list Instruction :=
    [CSRInstruction (Csrrs 5 0 c); IInstruction (Sw 2 5 o)].
  Definition entry_tail (jal_imm: Z) : list Instruction :=
    entry_c 832 8 ++ entry_c 833 128 ++ entry_c 834 132 ++ entry_c 835 136 ++
    [CSRInstruction (Csrrw 0 0 832); IInstruction (Lw 2 2 140); IInstruction (Jal 1 jal_imm)].
  Definition entry_prog (jal_imm: Z) : list Instruction :=
    CSRInstruction (Csrrw 2 2 832) :: save_code ++ entry_tail jal_imm.

  Lemma length_save_code : length save_code = 30%nat. Proof. reflexivity. Qed.
  Lemma length_save_list : length save_list = 30%nat. Proof. reflexivity. Qed.
  Lemma length_entry_tail jal_imm : length (entry_tail jal_imm) = 11%nat. Proof. reflexivity. Qed.

  Lemma nodup_save_list : NoDup (map snd save_list).
  Proof.
    cbv [save_list save_regs]. cbn [map snd].
    repeat (constructor; [cbn [In]; intros H; repeat (destruct H as [H|H]; [lia|]); exact H|]).
    constructor.
  Qed.

  Lemma save_regs_range : forall r, In r save_regs -> 1 <= r <= 31.
  Proof.
    apply (proj1 (Forall_forall (fun r => 1 <= r <= 31) save_regs)).
    cbv [save_regs].
    repeat (apply Forall_cons; [lia|]). apply Forall_nil.
  Qed.

  Lemma zone_save_list : forall p, In p save_list -> zone_p (snd p).
  Proof.
    intros p Hp. cbv [save_list] in Hp. apply in_map_iff in Hp as [r [<- Hr]].
    pose proof (save_regs_range r Hr) as R. cbn [snd]. split; [lia|].
    rewrite Z.mul_comm. apply Z.mod_mul. lia.
  Qed.

  Lemma farcode_ctx (entry ctx: word) :
    Zmod.unsigned entry mod 4 = 0 -> Zmod.unsigned entry + 4 * 42 < 2 ^ 32 ->
    Zmod.unsigned ctx mod 4 = 0 -> Zmod.unsigned ctx + 144 <= 2 ^ 32 ->
    (Zmod.unsigned ctx + 144 <= Zmod.unsigned entry \/ Zmod.unsigned entry + 168 <= Zmod.unsigned ctx) ->
    forall o k n, zone_p o -> (k + n <= 42)%nat -> FarCode (slot ctx o) (adv entry k) n.
  Proof.
    intros He1 He2 Hc1 Hc2 Hd o k n Ho Hkn.
    destruct (zone_slot ctx Hc1 Hc2) as [Hal _].
    assert (Hus: Zmod.unsigned (slot ctx o) = Zmod.unsigned ctx + o)
      by (destruct Ho as [Ho1 Ho2]; apply unsigned_slot; lia32).
    assert (Hua: Zmod.unsigned (adv entry k) = Zmod.unsigned entry + 4 * Z.of_nat k)
      by (apply unsigned_adv; lia32).
    apply FarCode_of_Z.
    - apply Hal. exact Ho.
    - rewrite Hua. replace (Zmod.unsigned entry + 4 * Z.of_nat k)
        with (Zmod.unsigned entry + Z.of_nat k * 4) by lia.
      rewrite Z.add_mod by lia. rewrite Z.mod_mul by lia. rewrite He1. reflexivity.
    - rewrite Hua. lia32.
    - rewrite Hua, Hus. destruct Ho as [Ho1 Ho2]. apply Z.mod_divide in Ho2; [|lia]. destruct Ho2 as [q Hq]. lia32.
  Qed.

  Lemma csr_get_832 h : csr_get h (lookupCSR 832) = h_mscratch h. Proof. reflexivity. Qed.
  Lemma csr_get_833 h : csr_get h (lookupCSR 833) = h_mepc h. Proof. reflexivity. Qed.
  Lemma csr_get_834 h : csr_get h (lookupCSR 834) = h_mcause h. Proof. reflexivity. Qed.
  Lemma csr_get_835 h : csr_get h (lookupCSR 835) = h_mtval h. Proof. reflexivity. Qed.

  Lemma unsigned_ZToReg_0 : Zmod.unsigned (ZToReg 0 : word) = 0.
  Proof. subst width. change (ZToReg 0) with (Zmod.of_Z (2 ^ 32) 0). rewrite Zmod.unsigned_of_Z. reflexivity. Qed.

  (** Une lecture dans la zone de contexte, loin des mots écrits, est inchangée. *)
  Lemma load_after ctx S (mem mem': Mem) xa xa' o :
    (forall o o', zone_p o -> zone_p o' -> o <> o' -> far (slot ctx o) (slot ctx o')) ->
    Unch ctx S mem mem' xa xa' -> zone_p o ->
    (forall o', In o' S -> zone_p o' /\ o' <> o) ->
    Memory.load_Z mem' (slot ctx o) 4 = Memory.load_Z mem (slot ctx o) 4.
  Proof.
    intros Hfar [U _] Ho HS. apply U. intros o' Ho'. destruct (HS o' Ho') as [H1 H2].
    exact (Hfar o' o H1 Ho H2).
  Qed.

  Lemma Forall_zone_ne S o : zone_p o -> Forall (fun o' => zone_p o' /\ o' <> o) S <-> Forall zone_p S /\ ~ In o S.
  Proof.
    intros Ho. induction S as [|a S IH]; cbn [In]; split.
    - intros _. split; [constructor|tauto].
    - intros _. constructor.
    - intros H. inversion H as [|? ? [Ha Hne] Hr]; subst. apply IH in Hr as [H1 H2].
      split; [constructor; assumption|]. intros [E|E]; [exact (Hne E)|exact (H2 E)].
    - intros [H1 H2]. inversion H1 as [|? ? Ha Hr]; subst. constructor.
      + split; [exact Ha|]. intros E. apply H2. left. exact E.
      + apply IH. split; [exact Hr|]. intros E. apply H2. right. exact E.
  Qed.

  Lemma not_in_save_regs_2 : ~ In 2 save_regs.
  Proof. cbv [save_regs]. intros H. repeat (destruct H as [H|H]; [discriminate|]). exact H. Qed.

  Definition Sf : list Z := map snd save_list ++ [8; 128; 132; 136].

  Lemma save_snd_facts : forall o, In o (map snd save_list) ->
    zone_p o /\ o <> 8 /\ o <> 128 /\ o <> 132 /\ o <> 136 /\ o <> 140.
  Proof.
    intros o Ho. apply in_map_iff in Ho as [p [<- Hp]].
    pose proof (zone_save_list p Hp) as Hz. split; [exact Hz|].
    cbv [save_list] in Hp. apply in_map_iff in Hp as [r [<- Hr]]. cbn [snd] in *.
    pose proof (save_regs_range r Hr) as R.
    assert (r <> 2) by (intros ->; exact (not_in_save_regs_2 Hr)).
    repeat split; lia.
  Qed.

  Lemma zone_Sf : forall o, In o Sf -> zone_p o.
  Proof.
    intros o Ho. cbv [Sf] in Ho. apply in_app_iff in Ho as [Ho|Ho].
    - exact (proj1 (save_snd_facts o Ho)).
    - cbn [In] in Ho. cbv [zone_p].
      repeat (destruct Ho as [<-|Ho]; [split; [split; lia|reflexivity]|]). destruct Ho.
  Qed.

  Lemma Sf_ne_140 : forall o, In o Sf -> o <> 140.
  Proof.
    intros o Ho. cbv [Sf] in Ho. apply in_app_iff in Ho as [Ho|Ho].
    - exact (proj2 (proj2 (proj2 (proj2 (proj2 (save_snd_facts o Ho)))))).
    - cbn [In] in Ho. repeat (destruct Ho as [<-|Ho]; [discriminate|]). destruct Ho.
  Qed.

  Lemma Unch_trans_same ctx S mem1 mem2 mem3 xa1 xa2 xa3 :
    Unch ctx S mem1 mem2 xa1 xa2 -> Unch ctx S mem2 mem3 xa2 xa3 -> Unch ctx S mem1 mem3 xa1 xa3.
  Proof.
    intros [U1 X1] [U2 X2]. split.
    - intros p Hp. rewrite (U2 p Hp), (U1 p Hp). reflexivity.
    - intros p Hp Hx. exact (X2 p Hp (X1 p Hp Hx)).
  Qed.

  Lemma length_entry_c c o : length (entry_c c o) = 2%nat. Proof. reflexivity. Qed.

  (** Une étape « lire un CSR dans t0, le ranger dans la zone de contexte », à partir d'un état
      où la mémoire [mem] ne diffère de [mem0] que par les mots de contexte [Sprev]. *)
  Lemma phase_C (entry ctx: word) (k: nat) c o regs (mem0 mem: Mem) (xa0 xa: XAddrs) (lg: list LogItem) h (Sprev: list Z) :
    perm_trap Machine false c = false -> ccls_of (lookupCSR c) = CFive ->
    getReg regs 2 = ctx -> zone_p o ->
    (forall o, zone_p o -> Zmod.unsigned (slot ctx o) mod 4 = 0) ->
    (forall o o', zone_p o -> zone_p o' -> o <> o' -> far (slot ctx o) (slot ctx o')) ->
    (forall o k n, zone_p o -> (k + n <= 42)%nat -> FarCode (slot ctx o) (adv entry k) n) ->
    (k + 2 <= 42)%nat ->
    (exists z, Memory.load_Z mem0 (slot ctx o) 4 = Some z) ->
    (forall o', In o' Sprev -> zone_p o' /\ o' <> o) ->
    Unch ctx Sprev mem0 mem xa0 xa ->
    CodeAt mem0 (adv entry k) (entry_c c o) -> XAt xa0 (adv entry k) 2 ->
    exists mem' xa',
      Trip 2 (St (adv entry k) regs mem xa lg h)
             (St (adv (adv entry k) 2) (setReg 5 (ZToReg (csr_get h (lookupCSR c))) regs) mem' xa' lg h) /\
      Memory.load_Z mem' (slot ctx o) 4 =
        Some (Zmod.unsigned (regToInt32 (ZToReg (csr_get h (lookupCSR c))))) /\
      Unch ctx [o] mem mem' xa xa' /\ mem' = stw ctx o (ZToReg (csr_get h (lookupCSR c))) mem /\ xa' = invalidateWrittenXAddrs 4 (slot ctx o) xa.
  Proof.
    intros Hp Hc Hr2 Ho Hal Hfar Hfc Hk Hrd HS U Hcode Hxa.
    assert (Hrd': exists z, Memory.load_Z mem (slot ctx o) 4 = Some z).
    { rewrite (load_after ctx Sprev mem0 mem xa0 xa o Hfar U Ho HS). exact Hrd. }
    assert (HF: forall o', In o' Sprev -> FarCode (slot ctx o') (adv entry k) 2)
      by (intros o' Ho'; exact (Hfc o' k 2%nat (proj1 (HS o' Ho')) Hk)).
    apply (Trip_csr_save (adv entry k) regs mem xa lg h ctx c o Hp Hc Hr2 Ho Hal Hfar Hrd').
    - exact (CodeAt_unch ctx Sprev mem0 mem xa0 xa (entry_c c o) U (adv entry k) HF Hcode).
    - exact (XAt_unch ctx Sprev mem0 mem xa0 xa U 2%nat (adv entry k) HF Hxa).
    - exact (Hfc o k 2%nat Ho Hk).
  Qed.

  Lemma single_ne a o : zone_p a -> a <> o -> forall o', In o' [a] -> zone_p o' /\ o' <> o.
  Proof. intros Ha Hne o' [<-|[]]. split; assumption. Qed.

  Lemma incl_Sf o : In o ((((map snd save_list ++ [8]) ++ [128]) ++ [132]) ++ [136]) -> In o Sf.
  Proof. cbv [Sf]. repeat rewrite in_app_iff. cbn [In]. tauto. Qed.

  Lemma HS_app S1 S2 t :
    (forall o', In o' S1 -> zone_p o' /\ o' <> t) -> (forall o', In o' S2 -> zone_p o' /\ o' <> t) ->
    forall o', In o' (S1 ++ S2) -> zone_p o' /\ o' <> t.
  Proof. intros H1 H2 o' Ho. apply in_app_iff in Ho as [Ho|Ho]; [apply H1|apply H2]; exact Ho. Qed.

  Lemma HS_save t : (t = 8 \/ t = 128 \/ t = 132 \/ t = 136 \/ t = 140) ->
    forall o', In o' (map snd save_list) -> zone_p o' /\ o' <> t.
  Proof.
    intros Ht o' Ho. destruct (save_snd_facts o' Ho) as (Hz & H8 & H128 & H132 & H136 & H140).
    split; [exact Hz|]. destruct Ht as [E|[E|[E|[E|E]]]]; rewrite E; assumption.
  Qed.

  Theorem trap_entry_correct (entry ctx: word) (jal_imm: Z) (regs0: Registers) (mem0: Mem) (xa0: XAddrs) (lg: list LogItem) (h0: HW) :
    Zmod.unsigned entry mod 4 = 0 -> Zmod.unsigned entry + 4 * 42 < 2 ^ 32 ->
    ZToReg (h_mscratch h0) = ctx ->
    Zmod.unsigned ctx mod 4 = 0 -> Zmod.unsigned ctx + 144 <= 2 ^ 32 ->
    (Zmod.unsigned ctx + 144 <= Zmod.unsigned entry \/ Zmod.unsigned entry + 168 <= Zmod.unsigned ctx) ->
    CodeAt mem0 entry (entry_prog jal_imm) -> XAt xa0 entry 42 ->
    (forall o, zone_p o -> exists z, Memory.load_Z mem0 (slot ctx o) 4 = Some z) ->
    Utility.remu (Utility.add (adv entry 41) (ZToReg jal_imm)) (ZToReg 4) = ZToReg 0 ->
    exists regs' mem' xa' h' ksp,
      Trip 42 (St entry regs0 mem0 xa0 lg h0)
              (St (Utility.add (adv entry 41) (ZToReg jal_imm)) regs' mem' xa' lg h') /\
      h' = hs_mscratch h0 0 /\
      Memory.load_Z mem0 (slot ctx 140) 4 = Some ksp /\
      getReg regs' 1 = Utility.add (adv entry 41) (ZToReg 4) /\
      getReg regs' 2 = int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) ksp) /\
      getReg regs' 5 = ZToReg (h_mtval h0) /\
      (forall r, r <> 1 -> r <> 2 -> r <> 5 -> getReg regs' r = getReg regs0 r) /\
      (forall r, In r save_regs ->
         Memory.load_Z mem' (slot ctx (4 * r)) 4 = Some (Zmod.unsigned (regToInt32 (getReg regs0 r)))) /\
      Memory.load_Z mem' (slot ctx 8) 4 = Some (Zmod.unsigned (regToInt32 (getReg regs0 2))) /\
      Memory.load_Z mem' (slot ctx 128) 4 = Some (Zmod.unsigned (regToInt32 (ZToReg (h_mepc h0)))) /\
      Memory.load_Z mem' (slot ctx 132) 4 = Some (Zmod.unsigned (regToInt32 (ZToReg (h_mcause h0)))) /\
      Memory.load_Z mem' (slot ctx 136) 4 = Some (Zmod.unsigned (regToInt32 (ZToReg (h_mtval h0)))) /\
      Unch ctx Sf mem0 mem' xa0 xa' /\
      mem' = stw ctx 136 (ZToReg (h_mtval h0)) (stw ctx 132 (ZToReg (h_mcause h0))
               (stw ctx 128 (ZToReg (h_mepc h0)) (stw ctx 8 (getReg regs0 2)
                 (saves_mem ctx (setReg 2 ctx regs0) save_list mem0)))) /\
      xa' = invalidateWrittenXAddrs 4 (slot ctx 136) (invalidateWrittenXAddrs 4 (slot ctx 132)
              (invalidateWrittenXAddrs 4 (slot ctx 128) (invalidateWrittenXAddrs 4 (slot ctx 8)
                (saves_xa ctx save_list xa0)))) /\
      (forall r, r <> 1 -> r <> 2 -> r <> 5 -> map.get regs' r = map.get regs0 r) /\
      map.get regs' 1 = Some (Utility.add (adv entry 41) (ZToReg 4)) /\
      map.get regs' 2 = Some (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) ksp)) /\
      (exists v, map.get regs' 5 = Some v).
  Proof.
    intros Hea Her Hctx Hca Hcr Hdisj Hcode Hxa Hrd Hjal.
    destruct (zone_slot ctx Hca Hcr) as [Hal Hfar].
    pose proof (farcode_ctx entry ctx Hea Her Hca Hcr Hdisj) as Hfc.
    cbn [entry_prog CodeAt] in Hcode.
    destruct Hcode as (Hl0 & Hv0 & Hcode).
    apply CodeAt_app in Hcode. destruct Hcode as [Hsc Htl].
    rewrite length_save_code in Htl.
    change (XAt xa0 entry 42) with (XAt xa0 entry (1 + (30 + 11))) in Hxa.
    apply XAt_add in Hxa. destruct Hxa as [Hx0 Hxa].
    apply XAt_add in Hxa. destruct Hxa as [Hxs Hxt].
    destruct Hx0 as [Hx0 _].
    (* A : csrrw sp, mscratch, sp *)
    pose proof (Trip_csrrw_mscratch (Hw := Hw) entry regs0 mem0 xa0 lg h0 2 2 (conj Hx0 (conj Hl0 Hv0))) as TA.
    set (regs1 := setReg 2 ctx regs0).
    set (h1 := hs_mscratch h0 (regToZ_unsigned (getReg regs0 2))).
    assert (TA': Trip 1 (St entry regs0 mem0 xa0 lg h0) (St (Zmod.add entry 4) regs1 mem0 xa0 lg h1)).
    { subst regs1 h1. rewrite <-Hctx. exact TA. }
    clear TA.
    (* B : les sauvegardes *)
    assert (Hr1: getReg regs1 2 = ctx) by (subst regs1; apply getReg_setReg_same; lia).
    assert (Hzs: forall o, In o (map snd save_list) -> zone_p o) by (intros o Ho; exact (proj1 (save_snd_facts o Ho))).
    assert (Hrd_save: forall o, In o (map snd save_list) -> exists z, Memory.load_Z mem0 (slot ctx o) 4 = Some z)
      by (intros o Ho; apply Hrd; apply Hzs; exact Ho).
    assert (Hfc_save: forall o, In o (map snd save_list) -> FarCode (slot ctx o) (Zmod.add entry 4) (length save_list))
      by (intros o Ho; exact (Hfc o 1%nat 30%nat (Hzs o Ho) ltac:(lia))).
    destruct (Trip_saves (Hw := Hw) 2 ctx zone_p save_list (Zmod.add entry 4) regs1 mem0 xa0 lg h1
                Hr1 nodup_save_list zone_save_list Hal Hfar Hrd_save Hsc Hxs Hfc_save)
      as (mem1 & xa1 & TB & SB & UB1 & UB2 & EB & EBx).
    assert (UB: Unch ctx (map snd save_list) mem0 mem1 xa0 xa1) by (split; assumption).
    (* découpage du reste du code *)
    cbv [entry_tail] in Htl.
    change (adv (Zmod.add entry 4) 30) with (adv entry 31) in Htl.
    apply CodeAt_app in Htl as [Hc1 Htl]. rewrite length_entry_c, adv_add in Htl.
    apply CodeAt_app in Htl as [Hc2 Htl]. rewrite length_entry_c, adv_add in Htl.
    apply CodeAt_app in Htl as [Hc3 Htl]. rewrite length_entry_c, adv_add in Htl.
    apply CodeAt_app in Htl as [Hc4 Htl]. rewrite length_entry_c, adv_add in Htl.
    change (adv (adv entry 1) 30) with (adv entry 31) in Hxt.
    change (XAt xa0 (adv entry 31) 11) with (XAt xa0 (adv entry 31) (2 + (2 + (2 + (2 + 3))))) in Hxt.
    apply XAt_add in Hxt as [Hxc1 Hxt]. rewrite adv_add in Hxt.
    apply XAt_add in Hxt as [Hxc2 Hxt]. rewrite adv_add in Hxt.
    apply XAt_add in Hxt as [Hxc3 Hxt]. rewrite adv_add in Hxt.
    apply XAt_add in Hxt as [Hxc4 Hxt]. rewrite adv_add in Hxt.
    assert (Hz8: zone_p 8) by (split; [split; lia|reflexivity]).
    assert (Hz128: zone_p 128) by (split; [split; lia|reflexivity]).
    assert (Hz132: zone_p 132) by (split; [split; lia|reflexivity]).
    assert (Hz136: zone_p 136) by (split; [split; lia|reflexivity]).
    assert (Hz140: zone_p 140) by (split; [split; lia|reflexivity]).
    (* C1 : mscratch -> 8 *)
    destruct (phase_C entry ctx 31%nat 832 8 regs1 mem0 mem1 xa0 xa1 lg h1 (map snd save_list)
                eq_refl eq_refl Hr1 Hz8 Hal Hfar Hfc ltac:(lia) (Hrd 8 Hz8)
                (fun o' Ho' => let f := save_snd_facts o' Ho' in conj (proj1 f) (proj1 (proj2 f)))
                UB Hc1 Hxc1) as (mem2 & xa2 & TC1 & SC1 & UC1 & EC1 & EX1).
    set (regs2 := setReg 5 (ZToReg (csr_get h1 (lookupCSR 832))) regs1) in *.
    assert (Hr2: getReg regs2 2 = ctx) by (subst regs2; rewrite getReg_setReg_diff by lia; exact Hr1).
    assert (U2: Unch ctx (map snd save_list ++ [8]) mem0 mem2 xa0 xa2)
      by exact (Unch_trans ctx _ _ mem0 mem1 mem2 xa0 xa1 xa2 UB UC1).
    (* C2 : mepc -> 128 *)
    destruct (phase_C entry ctx 33%nat 833 128 regs2 mem0 mem2 xa0 xa2 lg h1 (map snd save_list ++ [8])
                eq_refl eq_refl Hr2 Hz128 Hal Hfar Hfc ltac:(lia) (Hrd 128 Hz128)
                (HS_app _ _ _ (HS_save 128 ltac:(tauto)) (single_ne 8 128 Hz8 ltac:(lia)))
                U2 Hc2 Hxc2) as (mem3 & xa3 & TC2 & SC2 & UC2 & EC2 & EX2).
    set (regs3 := setReg 5 (ZToReg (csr_get h1 (lookupCSR 833))) regs2) in *.
    assert (Hr3: getReg regs3 2 = ctx) by (subst regs3; rewrite getReg_setReg_diff by lia; exact Hr2).
    assert (U3: Unch ctx ((map snd save_list ++ [8]) ++ [128]) mem0 mem3 xa0 xa3)
      by exact (Unch_trans ctx _ _ mem0 mem2 mem3 xa0 xa2 xa3 U2 UC2).
    (* C3 : mcause -> 132 *)
    destruct (phase_C entry ctx 35%nat 834 132 regs3 mem0 mem3 xa0 xa3 lg h1 ((map snd save_list ++ [8]) ++ [128])
                eq_refl eq_refl Hr3 Hz132 Hal Hfar Hfc ltac:(lia) (Hrd 132 Hz132)
                (HS_app _ _ _ (HS_app _ _ _ (HS_save 132 ltac:(tauto)) (single_ne 8 132 Hz8 ltac:(lia)))
                        (single_ne 128 132 Hz128 ltac:(lia)))
                U3 Hc3 Hxc3) as (mem4 & xa4 & TC3 & SC3 & UC3 & EC3 & EX3).
    set (regs4 := setReg 5 (ZToReg (csr_get h1 (lookupCSR 834))) regs3) in *.
    assert (Hr4: getReg regs4 2 = ctx) by (subst regs4; rewrite getReg_setReg_diff by lia; exact Hr3).
    assert (U4: Unch ctx (((map snd save_list ++ [8]) ++ [128]) ++ [132]) mem0 mem4 xa0 xa4)
      by exact (Unch_trans ctx _ _ mem0 mem3 mem4 xa0 xa3 xa4 U3 UC3).
    (* C4 : mtval -> 136 *)
    destruct (phase_C entry ctx 37%nat 835 136 regs4 mem0 mem4 xa0 xa4 lg h1 (((map snd save_list ++ [8]) ++ [128]) ++ [132])
                eq_refl eq_refl Hr4 Hz136 Hal Hfar Hfc ltac:(lia) (Hrd 136 Hz136)
                (HS_app _ _ _ (HS_app _ _ _ (HS_app _ _ _ (HS_save 136 ltac:(tauto)) (single_ne 8 136 Hz8 ltac:(lia)))
                        (single_ne 128 136 Hz128 ltac:(lia))) (single_ne 132 136 Hz132 ltac:(lia)))
                U4 Hc4 Hxc4) as (mem5 & xa5 & TC4 & SC4 & UC4 & EC4 & EX4).
    set (regs5 := setReg 5 (ZToReg (csr_get h1 (lookupCSR 835))) regs4) in *.
    assert (Hr5: getReg regs5 2 = ctx) by (subst regs5; rewrite getReg_setReg_diff by lia; exact Hr4).
    assert (U5: Unch ctx ((((map snd save_list ++ [8]) ++ [128]) ++ [132]) ++ [136]) mem0 mem5 xa0 xa5)
      by exact (Unch_trans ctx _ _ mem0 mem4 mem5 xa0 xa4 xa5 U4 UC4).
    assert (U5f: Unch ctx Sf mem0 mem5 xa0 xa5) by exact (Unch_mono ctx _ Sf mem0 mem5 xa0 xa5 incl_Sf U5).
    (* le reste : csrw mscratch, zero ; lw sp, 140(sp) ; jal ra, kernel_trap *)
    assert (Hld_unch: forall k, (k + 1 <= 42)%nat ->
              Memory.load_Z mem5 (adv entry k) 4 = Memory.load_Z mem0 (adv entry k) 4)
      by (intros k Hk; apply (proj1 U5f); intros o Ho; exact (proj1 (Hfc o k 1%nat (zone_Sf o Ho) Hk))).
    assert (Hx_unch: forall k, (k + 1 <= 42)%nat -> isXAddr4 (adv entry k) xa0 -> isXAddr4 (adv entry k) xa5)
      by (intros k Hk; apply (proj2 U5f); intros o Ho; exact (proj1 (Hfc o k 1%nat (zone_Sf o Ho) Hk))).
    cbn [CodeAt] in Htl. cbn [XAt] in Hxt.
    destruct Htl as (Hld & Hvd & Hle & Hve & Hlj & Hvj & _).
    destruct Hxt as (Hxd & Hxe & Hxj & _).
    assert (fetchD: fetchable (adv entry 39) mem5 xa5 (CSRInstruction (Csrrw 0 0 832))).
    { split; [exact (Hx_unch 39%nat ltac:(lia) Hxd)|split; [|exact Hvd]].
      rewrite (Hld_unch 39%nat ltac:(lia)). exact Hld. }
    assert (fetchE: fetchable (adv entry 40) mem5 xa5 (IInstruction (Lw 2 2 140))).
    { split; [exact (Hx_unch 40%nat ltac:(lia) Hxe)|split; [|exact Hve]].
      rewrite (Hld_unch 40%nat ltac:(lia)). exact Hle. }
    assert (fetchF: fetchable (adv entry 41) mem5 xa5 (IInstruction (Jal 1 jal_imm))).
    { split; [exact (Hx_unch 41%nat ltac:(lia) Hxj)|split; [|exact Hvj]].
      rewrite (Hld_unch 41%nat ltac:(lia)). exact Hlj. }
    pose proof (Trip_csrrw_mscratch (Hw := Hw) (adv entry 39) regs5 mem5 xa5 lg h1 0 0 fetchD) as TD.
    set (h2 := hs_mscratch h1 (regToZ_unsigned (getReg regs5 0))) in *.
    destruct (Hrd 140 Hz140) as [ksp Hksp].
    assert (Hksp5: Memory.load_Z mem5 (slot ctx 140) 4 = Some ksp).
    { rewrite (load_after ctx Sf mem0 mem5 xa0 xa5 140 Hfar U5f Hz140
                 (fun o' Ho' => conj (zone_Sf o' Ho') (Sf_ne_140 o' Ho'))).
      exact Hksp. }
    assert (TE: Trip 1 (St (adv entry 40) regs5 mem5 xa5 lg h2)
                  (St (Zmod.add (adv entry 40) 4)
                      (setReg 2 (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) ksp)) regs5) mem5 xa5 lg h2)).
    { apply (Trip_lw (Hw := Hw) (adv entry 40) regs5 mem5 xa5 lg h2 2 2 140 ksp fetchE).
      - rewrite Hr5. exact (Hal 140 Hz140).
      - rewrite Hr5. exact Hksp5. }
    set (regs6 := setReg 2 (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) ksp)) regs5).
    pose proof (Trip_jal (adv entry 41) regs6 mem5 xa5 lg h2 1 jal_imm fetchF Hjal) as TF.
    set (regs7 := setReg 1 (Utility.add (adv entry 41) (ZToReg 4)) regs6).
    exists regs7, mem5, xa5, h2, ksp.
    assert (Hz4: forall r, In r save_regs -> zone_p (4 * r)).
    { intros r Hr. pose proof (save_regs_range r Hr) as R.
      split; [split; lia|rewrite Z.mul_comm; apply Z.mod_mul; lia]. }
    split.
    { refine (Trip_seq _ _ _ _ _ TA' (Trip_seq _ _ _ _ _ TB (Trip_seq _ _ _ _ _ TC1 (Trip_seq _ _ _ _ _ TC2
        (Trip_seq _ _ _ _ _ TC3 (Trip_seq _ _ _ _ _ TC4 (Trip_seq _ _ _ _ _ TD (Trip_seq _ _ _ _ _ TE TF)))))))). }
    split.
    { cbv [h2 h1]. rewrite getReg_0.
      change (regToZ_unsigned (ZToReg 0)) with (Zmod.unsigned (ZToReg 0 : word)).
      rewrite unsigned_ZToReg_0. reflexivity. }
    split; [exact Hksp|].
    split.
    { unfold regs7. apply getReg_setReg_same. lia. }
    split.
    { unfold regs7. rewrite getReg_setReg_diff by lia. unfold regs6. apply getReg_setReg_same. lia. }
    split.
    { unfold regs7. rewrite getReg_setReg_diff by lia. unfold regs6. rewrite getReg_setReg_diff by lia.
      unfold regs5. apply getReg_setReg_same. lia. }
    split.
    { intros r Hn1 Hn2 Hn5. unfold regs7. rewrite getReg_setReg_diff by lia.
      unfold regs6. rewrite getReg_setReg_diff by lia.
      unfold regs5. rewrite getReg_setReg_diff by lia.
      unfold regs4. rewrite getReg_setReg_diff by lia.
      unfold regs3. rewrite getReg_setReg_diff by lia.
      unfold regs2. rewrite getReg_setReg_diff by lia.
      unfold regs1. apply getReg_setReg_diff. lia. }
    split.
    { intros r Hr.
      assert (Hin: In (r, 4 * r) save_list) by (apply in_map_iff; exists r; split; [reflexivity|exact Hr]).
      pose proof (SB r (4 * r) Hin) as H1.
      assert (Hne2: r <> 2) by (intros ->; exact (not_in_save_regs_2 Hr)).
      assert (Hrr: getReg regs1 r = getReg regs0 r) by (unfold regs1; apply getReg_setReg_diff; lia).
      rewrite Hrr in H1.
      pose proof (save_regs_range r Hr) as R. pose proof (Hz4 r Hr) as Hz.
      rewrite (load_after ctx [136] mem4 mem5 xa4 xa5 (4 * r) Hfar UC4 Hz (single_ne 136 (4 * r) Hz136 ltac:(lia))).
      rewrite (load_after ctx [132] mem3 mem4 xa3 xa4 (4 * r) Hfar UC3 Hz (single_ne 132 (4 * r) Hz132 ltac:(lia))).
      rewrite (load_after ctx [128] mem2 mem3 xa2 xa3 (4 * r) Hfar UC2 Hz (single_ne 128 (4 * r) Hz128 ltac:(lia))).
      rewrite (load_after ctx [8] mem1 mem2 xa1 xa2 (4 * r) Hfar UC1 Hz (single_ne 8 (4 * r) Hz8 ltac:(lia))).
      exact H1. }
    split.
    { assert (E8: ZToReg (csr_get h1 (lookupCSR 832)) = getReg regs0 2)
        by (change (ZToReg (Zmod.unsigned (getReg regs0 2)) = getReg regs0 2); apply Zmod.of_Z_unsigned).
      rewrite E8 in SC1.
      rewrite (load_after ctx [136] mem4 mem5 xa4 xa5 8 Hfar UC4 Hz8 (single_ne 136 8 Hz136 ltac:(lia))).
      rewrite (load_after ctx [132] mem3 mem4 xa3 xa4 8 Hfar UC3 Hz8 (single_ne 132 8 Hz132 ltac:(lia))).
      rewrite (load_after ctx [128] mem2 mem3 xa2 xa3 8 Hfar UC2 Hz8 (single_ne 128 8 Hz128 ltac:(lia))).
      exact SC1. }
    split.
    { rewrite (load_after ctx [136] mem4 mem5 xa4 xa5 128 Hfar UC4 Hz128 (single_ne 136 128 Hz136 ltac:(lia))).
      rewrite (load_after ctx [132] mem3 mem4 xa3 xa4 128 Hfar UC3 Hz128 (single_ne 132 128 Hz132 ltac:(lia))).
      exact SC2. }
    split.
    { rewrite (load_after ctx [136] mem4 mem5 xa4 xa5 132 Hfar UC4 Hz132 (single_ne 136 132 Hz136 ltac:(lia))).
      exact SC3. }
    split; [exact SC4|].
    split; [exact U5f|].
    assert (E8': ZToReg (csr_get h1 (lookupCSR 832)) = getReg regs0 2)
      by (change (ZToReg (Zmod.unsigned (getReg regs0 2)) = getReg regs0 2); apply Zmod.of_Z_unsigned).
    split; [rewrite EC4, EC3, EC2, EC1, EB, E8'; reflexivity|].
    split; [rewrite EX4, EX3, EX2, EX1, EBx; reflexivity|].
    split.
    { intros r Hn1 Hn2 Hn5. unfold regs7. rewrite mget_setReg_diff by lia.
      unfold regs6. rewrite mget_setReg_diff by lia.
      unfold regs5. rewrite mget_setReg_diff by lia.
      unfold regs4. rewrite mget_setReg_diff by lia.
      unfold regs3. rewrite mget_setReg_diff by lia.
      unfold regs2. rewrite mget_setReg_diff by lia.
      unfold regs1. apply mget_setReg_diff. lia. }
    split.
    { unfold regs7. apply mget_setReg_same. lia. }
    split.
    { unfold regs7. rewrite mget_setReg_diff by lia. unfold regs6. apply mget_setReg_same. lia. }
    { unfold regs7. rewrite mget_setReg_diff by lia. unfold regs6. rewrite mget_setReg_diff by lia.
      unfold regs5. eexists. apply mget_setReg_same. lia. }
  Qed.
End KernelEntry.
