(** * J7 : phases du producteur (code machine de [KernelProgs.prod_prog]).

    Préliminaires : lecture des instructions dans l'image, la PMP de [boot.s] permet toute lecture et
    écriture dans [0x2000, 0x4000), l'octet de message. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Utility.Encode.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import processor.PmpSpec.
Require Import processor.PrivPlatform.
Require Import processor.CsrSpec.
Require Import processor.KernelTrip.
Require Import processor.KernelMem.
Require Import coqutil.Datatypes.List.
Require Import coqutil.Word.LittleEndianList.
Require Import processor.KernelSaves.
Require Import processor.KernelEntry.
Require Import processor.KernelProgs.
Require Import processor.KernelPmpProc.
Import ListNotations.

Local Open Scope Z_scope.

(** C4c : les registres PMP d'adresse sont ceux du processus dont [pmpcfg0] est la configuration (voir
    [KernelPmpProc]). *)
Definition PmpA (h: HW) : Prop :=
  h_pmpaddr0 h = adr0 (h_pmpcfg0 h) /\ h_pmpaddr1 h = adr1 (h_pmpcfg0 h) /\ h_pmpaddr2 h = adr2 (h_pmpcfg0 h) /\
  h_pmpaddr3 h = adr3 (h_pmpcfg0 h).

Definition PmpC (c: Z) (h: HW) : Prop := h_pmpcfg0 h = c /\ PmpA h.

(** L'une des trois configurations par processus. *)
Definition PmpAny (h: HW) : Prop := PmpC cfgP0 h \/ PmpC cfgP1 h \/ PmpC cfgP2 h.

(** Les mots lus par le fetch : lecture de l'instruction numéro [k] du programme. *)
Section Fetch.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte}.

  Lemma fetchable_nth (mem: Mem) (xa: XAddrs) : forall prog (base: word) k i pc,
    CodeAt mem base prog -> XAt xa base (length prog) -> nth_error prog k = Some i -> pc = adv base k ->
    fetchable pc mem xa i.
  Proof.
    induction prog as [|j prog IH]; intros base k i pc HC HX Hn Hpc; [destruct k; discriminate|].
    cbn [CodeAt] in HC. destruct HC as (Hl & Hv & HC'). cbn [XAt length] in HX. destruct HX as (Hx & HX').
    destruct k as [|k]; cbn in Hn.
    - injection Hn as ->. subst pc. cbn [adv]. exact (conj Hx (conj Hl Hv)).
    - subst pc. cbn [adv]. exact (IH _ k i _ HC' HX' Hn eq_refl).
  Qed.
End Fetch.

Require Import riscv.Platform.MetricLogging.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Utility.runsToNonDet.
Require Import riscv.Spec.Primitives.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import processor.KernelModel.
Require Import processor.KernelConf2.
Require Import processor.KernelPhase.
Require Import processor.KernelUT.

Section Common.
  Context {BW: Bitwidth 32}.
  Local Notation word := (bits 32).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  Definition pcZ (n: Z) : word := ZToReg n.

  (** La RAM utilisateur [0x4000, 0x8000) est entièrement présente dans la mémoire (les piles). *)
  Definition RamMapped (mem: Mem) : Prop :=
    forall x: word, 0x4000 <= Zmod.unsigned x < 0x8000 -> map.get mem x <> None.

  Lemma unsigned_ZToReg32 (v: Z) : 0 <= v < 2 ^ 32 -> Zmod.unsigned (ZToReg v : word) = v.
  Proof. intros H. exact (Zmod.unsigned_of_Z_small v H). Qed.

  Lemma add_ZToReg32 (a b: Z) : Utility.add (ZToReg a : word) (ZToReg b) = ZToReg (a + b).
  Proof. exact (eq_sym (Zmod.of_Z_add a b)). Qed.
  Lemma getReg_x0' (regs: Registers) : getReg regs 0 = ZToReg 0.
  Proof. cbv [getReg]. reflexivity. Qed.
  Lemma setReg_0 (regs: Registers) v : setReg 0 v regs = regs.
  Proof. reflexivity. Qed.
  Lemma regToZ_ZToReg32 v : 0 <= v < 2 ^ 32 -> regToZ_unsigned (ZToReg v : word) = v.
  Proof. intros H. exact (Zmod.unsigned_of_Z_small v H). Qed.

  (** Un rangement de 4 octets à l'adresse [a] n'atteint pas les octets au-dessous de [a]. *)
  Lemma get_store_below (m: Mem) (a b: word) bs :
    length bs = 4%nat -> Zmod.unsigned b < Zmod.unsigned a -> Zmod.unsigned a + 4 <= 4294967296 ->
    map.get (Map.Memory.unchecked_store_bytes m a bs) b = map.get m b.
  Proof.
    intros Hl Hlt Hbig. rewrite (get_unchecked_store).
    destruct (nth_error bs _) as [x|] eqn:E; [exfalso|reflexivity].
    apply nth_error_Some_bound_index in E. rewrite Hl in E.
    rewrite Zmod.unsigned_sub in E.
    pose proof (bits.unsigned_range a ltac:(lia)) as Ra. pose proof (bits.unsigned_range b ltac:(lia)) as Rb.
    change (2 ^ 32) with 4294967296 in *.
    assert (Hm: (Zmod.unsigned b - Zmod.unsigned a) mod 4294967296 = Zmod.unsigned b - Zmod.unsigned a + 4294967296).
    { rewrite <- (Z.mod_add _ 1 4294967296) by lia. apply Z.mod_small. lia. }
    rewrite Hm in E. lia.
  Qed.

  Lemma ram_load4 (mem: Mem) (a: word) :
    RamMapped mem -> 0x4000 <= Zmod.unsigned a -> Zmod.unsigned a + 4 <= 0x8000 ->
    exists z, Memory.load_Z mem a 4 = Some z.
  Proof.
    intros Hr Hlo Hhi. cbv [Map.Memory.load_Z].
    destruct (Map.Memory.load_bytes_all mem a 4) as (bs & E).
    { intros j Hj.
      assert (Hu: Zmod.unsigned (Zmod.add a (bits.of_Z 32 (Z.of_nat j))) = Zmod.unsigned a + Z.of_nat j).
      { rewrite Zmod.unsigned_add, bits.unsigned_of_Z_small by lia.
        apply Z.mod_small. assert (Ra: 0 <= Zmod.unsigned a < 2 ^ 32) by (apply bits.unsigned_range; lia).
        change (2 ^ 32) with 4294967296 in *. lia. }
      destruct (map.get mem (Zmod.add a (bits.of_Z 32 (Z.of_nat j)))) as [b|] eqn:Eg; [exists b; reflexivity|].
      exfalso. refine (Hr _ _ Eg). rewrite Hu. lia. }
    rewrite E. eexists. reflexivity.
  Qed.

  Lemma ram_load4_Z (mem: Mem) (v: Z) :
    RamMapped mem -> 0x4000 <= v -> v + 4 <= 0x8000 -> exists z, Memory.load_Z mem (ZToReg v : word) 4 = Some z.
  Proof.
    intros Hr H1 H2. apply ram_load4; [exact Hr| |]; rewrite unsigned_ZToReg32 by lia; lia.
  Qed.

  Lemma ram_store_mapped (m: Mem) a bs : RamMapped m -> RamMapped (Map.Memory.unchecked_store_bytes m a bs).
  Proof.
    intros H x Hx. rewrite (get_unchecked_store).
    destruct (nth_error bs _); [discriminate|exact (H x Hx)].
  Qed.

  (** C4c : chaque processus lit son code (producteur [0x2000, 0x3000), consommateur [0x3000, 0x4000)). *)
  Lemma gate_code_load c h v sz :
    ((c = cfgP0 /\ 0x2000 <= v /\ v + sz <= 0x3000) \/ (c = cfgP1 /\ 0x3000 <= v /\ v + sz <= 0x4000)) ->
    PmpC c h -> 1 <= sz ->
    pmp_gate Execute (of_hw h) User Load (regToZ_unsigned (ZToReg v : word)) sz = true.
  Proof.
    intros Hr (E0 & E1 & E2 & E3 & E4) Hsz.
    destruct Hr as [(-> & Hlo & Hhi) | (-> & Hlo & Hhi)];
      (rewrite regToZ_ZToReg32 by lia;
       cbv [pmp_gate pmp_okR of_hw]; cbn [r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3];
       rewrite E1, E2, E3, E4, E0).
    - exact (pmp_p0_code v sz Load (or_introl eq_refl) Hlo Hhi Hsz).
    - exact (pmp_p1_code v sz Load (or_introl eq_refl) Hlo Hhi Hsz).
  Qed.

  (** C4b, C4c : le fetch de chaque processus est permis dans son code. *)
  Lemma gate_code_fetch c h v :
    ((c = cfgP0 /\ 0x2000 <= v /\ v + 4 <= 0x3000) \/ (c = cfgP1 /\ 0x3000 <= v /\ v + 4 <= 0x4000)) ->
    PmpC c h ->
    pmp_fetchR (of_hw h) User (regToZ_unsigned (ZToReg v : word)) = true.
  Proof.
    intros Hr (E0 & E1 & E2 & E3 & E4).
    destruct Hr as [(-> & Hlo & Hhi) | (-> & Hlo & Hhi)];
      (rewrite regToZ_ZToReg32 by lia;
       cbv [pmp_fetchR pmp_gate pmp_okR of_hw]; cbn [r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3];
       rewrite E1, E2, E3, E4, E0).
    - exact (pmp_p0_code v 4 Instr (or_intror eq_refl) Hlo Hhi ltac:(lia)).
    - exact (pmp_p1_code v 4 Instr (or_intror eq_refl) Hlo Hhi ltac:(lia)).
  Qed.

  (** N = 3 : le fetch du processus 2 est permis dans son code [0x1C00, 0x1E00). *)
  Lemma gate_code_fetch2 h v :
    0x1C00 <= v -> v + 4 <= 0x1E00 -> PmpC cfgP2 h ->
    pmp_fetchR (of_hw h) User (regToZ_unsigned (ZToReg v : word)) = true.
  Proof.
    intros Hlo Hhi (E0 & E1 & E2 & E3 & E4).
    rewrite regToZ_ZToReg32 by lia.
    cbv [pmp_fetchR pmp_gate pmp_okR of_hw]; cbn [r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3].
    rewrite E1, E2, E3, E4, E0.
    exact (pmp_p2_code v 4 Instr (or_intror eq_refl) Hlo Hhi ltac:(lia)).
  Qed.

  (** Lecture et écriture dans la pile du processus : [0x4000, 0x6000) pour le producteur ([cfgP0]), [0x6000, 0x10013000)
      (pile du consommateur et port de sortie) pour le consommateur ([cfgP1]). *)
  Lemma gate_data c h at_ v sz :
    PmpC c h -> (at_ = Load \/ at_ = Store) ->
    ((c = cfgP0 /\ 0x4000 <= v /\ v + sz <= 0x6000) \/ (c = cfgP1 /\ 0x6000 <= v /\ v + sz <= 0x10013000)) -> 1 <= sz ->
    pmp_gate Execute (of_hw h) User at_ (regToZ_unsigned (ZToReg v : word)) sz = true.
  Proof.
    intros (E0 & E1 & E2 & E3 & E4) Hat Hr Hsz.
    destruct Hr as [(-> & Hlo & Hhi) | (-> & Hlo & Hhi)];
      (rewrite regToZ_ZToReg32 by lia;
       cbv [pmp_gate pmp_okR of_hw]; cbn [r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3];
       rewrite E1, E2, E3, E4, E0).
    - exact (pmp_p0_stack v sz at_ Hat Hlo Hhi Hsz).
    - exact (pmp_p1_data v sz at_ Hat Hlo Hhi Hsz).
  Qed.

  (** Les états d'arrivée d'un trap pris par l'[ecall] à [pcE], avec des registres vérifiant [Rp] et le journal [lg]. *)
  Definition TrapAt (pcE: Z) (Rp: Registers -> Prop) (Env: Mem -> @XAddrs 32 -> Prop) (lg: list LogItem) (h: HW) : MPrivMachine -> Prop :=
    fun t => exists m mc, TrapState h (sP m mc (of_hw h) User) t /\ m.(RiscvMachine.getPc) = pcZ pcE /\
      Rp m.(RiscvMachine.getRegs) /\ Env m.(RiscvMachine.getMem) m.(RiscvMachine.getXAddrs) /\ m.(RiscvMachine.getLog) = lg.

  (** Mémoire et adresses exécutables inchangées. *)
  Definition EqEnv (mem: Mem) (xa: XAddrs) : Mem -> @XAddrs 32 -> Prop := fun m x => m = mem /\ x = xa.

  (** C6 : les valeurs des registres aux points d'arrêt.  [msgw s] : l'octet [s] de [msg] lu par [lbu] ; [nextz s] :
      l'indice suivant du producteur ; à l'[ecall] de [sys_send], a0 = 0 (endpoint) et a1 = le caractère ; à celui de
      [sys_recv], a0 = 0 et a1 = −1 ; à celui de [sys_yield] du producteur, s0 = l'indice suivant. *)
  Definition msgw (s: Z) : word := Utility.uInt8ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 1)) (msgz s)).
  Definition nextz (s: Z) : Z := if Z.eqb s 19 then 0 else s + 1.
  Definition SendV (s: Z) (r: Registers) : Prop := getReg r 8 = ZToReg s /\ getReg r 10 = ZToReg 0 /\ getReg r 11 = msgw s.
  Definition YieldV (s: Z) (a: word) (r: Registers) : Prop := getReg r 8 = ZToReg (nextz s) /\ getReg r 11 = a.
  Definition RecvV (r: Registers) : Prop := getReg r 10 = ZToReg 1 /\ getReg r 11 = ZToReg (-1).

  Lemma msgw_next_zero s : 0 <= s <= 19 -> Utility.reg_eqb (msgw (s + 1)) (ZToReg 0) = Z.eqb s 19.
  Proof.
    intros Hs.
    assert (E: s = 0 \/ s = 1 \/ s = 2 \/ s = 3 \/ s = 4 \/ s = 5 \/ s = 6 \/ s = 7 \/ s = 8 \/ s = 9 \/ s = 10 \/
               s = 11 \/ s = 12 \/ s = 13 \/ s = 14 \/ s = 15 \/ s = 16 \/ s = 17 \/ s = 18 \/ s = 19) by lia.
    repeat (destruct E as [-> | E]; [vm_compute; reflexivity|]). subst s. vm_compute. reflexivity.
  Qed.

  Lemma reg_eqb_refl32 (x: word) : Utility.reg_eqb x x = true.
  Proof. cbv [Utility.reg_eqb MkMachineWidth.MachineWidth_XLEN]. exact (proj2 (Zmod.eqb_eq _ _) eq_refl). Qed.

  Lemma add_of_Z0 (b: word) : Zmod.add b (bits.of_Z 32 0) = b.
  Proof.
    apply Zmod.unsigned_inj. rewrite Zmod.unsigned_add, bits.unsigned_of_Z_small by lia.
    rewrite Z.add_0_r. apply Z.mod_small.
    assert (Rb: 0 <= Zmod.unsigned b < 2 ^ 32) by (apply bits.unsigned_range; lia).
    change (2 ^ 32) with 4294967296 in *. lia.
  Qed.

  Lemma load1_store_below (m: Mem) (a b: word) bs :
    length bs = 4%nat -> Zmod.unsigned b < Zmod.unsigned a -> Zmod.unsigned a + 4 <= 4294967296 ->
    Memory.load_Z (Map.Memory.unchecked_store_bytes m a bs) b 1 = Memory.load_Z m b 1.
  Proof.
    intros Hl Hlt Hbig. cbv [Map.Memory.load_Z Map.Memory.load_bytes Map.Memory.footprint].
    cbn [seq List.map Z.of_nat Pos.of_succ_nat].
    rewrite add_of_Z0.
    rewrite (get_store_below m a b bs Hl Hlt Hbig). reflexivity.
  Qed.

  Lemma get_store_above (m: Mem) (a b: word) bs :
    length bs = 4%nat -> Zmod.unsigned a + 4 <= Zmod.unsigned b ->
    map.get (Map.Memory.unchecked_store_bytes m a bs) b = map.get m b.
  Proof.
    intros Hl Hle. rewrite get_unchecked_store.
    destruct (nth_error bs _) as [x|] eqn:E; [exfalso|reflexivity].
    apply nth_error_Some_bound_index in E. rewrite Hl in E.
    rewrite Zmod.unsigned_sub in E.
    assert (Ra: 0 <= Zmod.unsigned a < 2 ^ 32) by (apply bits.unsigned_range; lia).
    assert (Rb: 0 <= Zmod.unsigned b < 2 ^ 32) by (apply bits.unsigned_range; lia).
    change (2 ^ 32) with 4294967296 in *.
    rewrite Z.mod_small in E by lia. lia.
  Qed.

  (** L'environnement des deux programmes : le code est en mémoire et exécutable, la PMP est celle de [boot.s], les octets
      de [msg] (0x20a0 .. 0x20b4, terminé par 0) sont ceux de [msg_z], la RAM utilisateur est présente, le port de sortie
      n'est pas dans la mémoire. *)
  Definition UEnv (c: Z) (mem: Mem) (xa: XAddrs) (h: HW) : Prop :=
    CodeAt mem (pcZ 0x2000) prod_prog /\ XAt xa (pcZ 0x2000) 39 /\ PmpC c h /\
    (forall k, 0 <= k <= 20 -> Memory.load_Z mem (pcZ (0x20a0 + k)) 1 = Some (msgz k)) /\
    Memory.load_Z mem (pcZ (0x20a0 + 20)) 1 = Some 0 /\ RamMapped mem /\
    CodeAt mem (pcZ 0x3000) cons_prog /\ XAt xa (pcZ 0x3000) 31 /\ map.get mem (pcZ 0x1001200c) = None /\
    CodeAt mem (pcZ 0x1C00) idle_prog /\ XAt xa (pcZ 0x1C00) 10.

  (** Un rangement de 4 octets dans la RAM utilisateur conserve l'environnement. *)
  Lemma UEnv_store c (mem: Mem) (xa: XAddrs) h (a: word) bs :
    UEnv c mem xa h -> length bs = 4%nat -> Zmod.unsigned a mod 4 = 0 ->
    0x4000 <= Zmod.unsigned a -> Zmod.unsigned a + 4 <= 0x8000 ->
    UEnv c (Map.Memory.unchecked_store_bytes mem a bs) (invalidateWrittenXAddrs 4 a xa) h.
  Proof.
    intros (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & HCi & HXi) Hl Ha Hlo Hhi.
    assert (Hf3: FarCode a (pcZ 0x1C00) 10).
    { refine (FarCode_of_Z (Hw := eq_refl) a Ha 10 (pcZ 0x1C00) _ _ _).
      - unfold pcZ. rewrite unsigned_ZToReg32 by lia. reflexivity.
      - unfold pcZ. rewrite unsigned_ZToReg32 by lia. lia.
      - unfold pcZ. rewrite unsigned_ZToReg32 by lia. right. lia. }
    assert (Hf1: FarCode a (pcZ 0x2000) 39).
    { refine (FarCode_of_Z (Hw := eq_refl) a Ha 39 (pcZ 0x2000) _ _ _).
      - unfold pcZ. rewrite unsigned_ZToReg32 by lia. reflexivity.
      - unfold pcZ. rewrite unsigned_ZToReg32 by lia. lia.
      - unfold pcZ. rewrite unsigned_ZToReg32 by lia. right. lia. }
    assert (Hf2: FarCode a (pcZ 0x3000) 31).
    { refine (FarCode_of_Z (Hw := eq_refl) a Ha 31 (pcZ 0x3000) _ _ _).
      - unfold pcZ. rewrite unsigned_ZToReg32 by lia. reflexivity.
      - unfold pcZ. rewrite unsigned_ZToReg32 by lia. lia.
      - unfold pcZ. rewrite unsigned_ZToReg32 by lia. right. lia. }
    assert (Hb: forall k, 0 <= k <= 20 ->
                Memory.load_Z (Map.Memory.unchecked_store_bytes mem a bs) (pcZ (0x20a0 + k)) 1 =
                Memory.load_Z mem (pcZ (0x20a0 + k)) 1).
    { intros k Hk. apply load1_store_below; [exact Hl| |lia].
      unfold pcZ. rewrite unsigned_ZToReg32 by lia. lia. }
    refine (conj _ (conj _ (conj Hpmp (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))).
    - exact (CodeAt_store_far (Hw := eq_refl) mem a bs prod_prog Hl _ Hf1 HC).
    - exact (XAt_invalidate_far (Hw := eq_refl) a xa 39 _ Hf1 HX).
    - intros k Hk. rewrite (Hb k Hk). exact (Hmsg k Hk).
    - rewrite (Hb 20 ltac:(lia)). exact Hz.
    - exact (ram_store_mapped _ _ _ Hram).
    - exact (CodeAt_store_far (Hw := eq_refl) mem a bs cons_prog Hl _ Hf2 HCc).
    - exact (XAt_invalidate_far (Hw := eq_refl) a xa 31 _ Hf2 HXc).
    - rewrite (get_store_above mem a _ bs Hl); [exact Hl0|].
      unfold pcZ. rewrite unsigned_ZToReg32 by lia. lia.
    - exact (CodeAt_store_far (Hw := eq_refl) mem a bs idle_prog Hl _ Hf3 HCi).
    - exact (XAt_invalidate_far (Hw := eq_refl) a xa 10 _ Hf3 HXi).
  Qed.

  (** La PMP de [boot.s] permet d'écrire un mot sur le port de sortie. *)
  Lemma gate_mmio h :
    PmpC cfgP1 h -> pmp_gate Execute (of_hw h) User Store (regToZ_unsigned (ZToReg 0x1001200c : word)) 4 = true.
  Proof.
    intros (E0 & E1 & E2 & E3 & E4).
    cbv [pmp_gate pmp_okR of_hw]. cbn [r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3].
    rewrite E1, E2, E3, E4, E0. vm_compute. reflexivity.
  Qed.

  (** Un mot écrit à une adresse absente de la mémoire : [store_bytes] échoue. *)
  Lemma store_none_led (mem: Mem) v :
    map.get mem (pcZ 0x1001200c) = None -> Memory.store_bytes 4 mem (pcZ 0x1001200c) v = None.
  Proof.
    intros H. cbv [Memory.store_bytes Map.Memory.store_Z Map.Memory.store_bytes].
    rewrite length_le_split.
    cbv [Map.Memory.load_bytes Map.Memory.footprint]. cbn [seq List.map Z.of_nat Pos.of_succ_nat].
    rewrite add_of_Z0, H. reflexivity.
  Qed.

  (** Le rangement sur le port de sortie conserve l'environnement (la mémoire ne change pas ; seuls les [xaddrs] du
      port, absents du code, sont retirés). *)
  Lemma UEnv_mmio c (mem: Mem) (xa: XAddrs) h :
    UEnv c mem xa h -> UEnv c mem (invalidateWrittenXAddrs 4 (pcZ 0x1001200c) xa) h.
  Proof.
    intros (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & HCi & HXi).
    assert (Hf: forall (n: nat) (base: Z), 0 <= base -> base + 4 * Z.of_nat n <= 0x4000 ->
                  base mod 4 = 0 -> FarCode (pcZ 0x1001200c) (pcZ base) n).
    { intros n base H1 H2 H3.
      refine (FarCode_of_Z (Hw := eq_refl) (pcZ 0x1001200c) _ n (pcZ base) _ _ _).
      - unfold pcZ. rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia). reflexivity.
      - unfold pcZ. rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia). exact H3.
      - unfold pcZ. rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia).
        change (2 ^ 32) with 4294967296. lia.
      - unfold pcZ. rewrite !unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia). right. lia. }
    refine (conj HC (conj _ (conj Hpmp (conj Hmsg (conj Hz (conj Hram (conj HCc (conj _ (conj Hl0 (conj HCi _)))))))))).
    - exact (XAt_invalidate_far (Hw := eq_refl) _ xa 39 _ (Hf 39%nat 0x2000 ltac:(lia) ltac:(lia) ltac:(reflexivity)) HX).
    - exact (XAt_invalidate_far (Hw := eq_refl) _ xa 31 _ (Hf 31%nat 0x3000 ltac:(lia) ltac:(lia) ltac:(reflexivity)) HXc).
    - exact (XAt_invalidate_far (Hw := eq_refl) _ xa 10 _ (Hf 10%nat 0x1C00 ltac:(lia) ltac:(lia) ltac:(reflexivity)) HXi).
  Qed.

  Lemma TrapAt_weak pcE Rp (E E': Mem -> @XAddrs 32 -> Prop) lg h t :
    TrapAt pcE Rp E lg h t -> (forall m x, E m x -> E' m x) -> TrapAt pcE Rp E' lg h t.
  Proof. intros (m & mc & H1 & H2 & H3 & H4 & H5) Hw. exists m, mc. refine (conj H1 (conj H2 (conj H3 (conj _ H5)))). apply Hw. exact H4. Qed.

  Lemma EqEnv_UEnv c mem xa h : UEnv c mem xa h -> forall m x, EqEnv mem xa m x -> UEnv c m x h.
  Proof. intros H m x (-> & ->). exact H. Qed.

  (** Un [sw sp, rs2, off] vers la pile : la suite reçoit n'importe quel nouvel état de mémoire qui conserve l'environnement. *)
  Lemma sw_stack_u c regs mem xa lg h pc rs2 off sp0 P :
    UEnv c mem xa h -> ufetchable h pc mem xa (IInstruction (Sw 2 rs2 off)) ->
    getReg regs 2 = ZToReg sp0 ->
    ((c = cfgP0 /\ 0x4000 <= sp0 + off /\ sp0 + off + 4 <= 0x6000) \/ (c = cfgP1 /\ 0x6000 <= sp0 + off /\ sp0 + off + 4 <= 0x8000)) ->
    (sp0 + off) mod 4 = 0 ->
    (forall mem' xa', UEnv c mem' xa' h -> UTs (USt (Zmod.add pc 4) regs mem' xa' lg h) P) ->
    UTs (USt pc regs mem xa lg h) P.
  Proof.
    intros HE Hf Hsp Hrg Ho2 Hk. pose proof HE as (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & _ & _).
    assert (Ho0: 0x4000 <= sp0 + off) by (destruct Hrg as [(_ & A & _) | (_ & A & _)]; lia).
    assert (Ho1: sp0 + off + 4 <= 0x8000) by (destruct Hrg as [(_ & _ & A) | (_ & _ & A)]; lia).
    destruct (ram_load4_Z mem (sp0 + off)) as (z & Hz4); [exact Hram|lia|lia|].
    eapply (UT_sw (width := 32));
      [ exact Hf
      | rewrite Hsp, add_ZToReg32; apply (gate_data c); [exact Hpmp | right; reflexivity | destruct Hrg as [(Hc & A & B) | (Hc & A & B)]; [left | right]; (split; [exact Hc | split; lia]) | lia]
      | rewrite Hsp, add_ZToReg32; exact (store4_ok _ _ _ _ Hz4)
      | ].
    rewrite Hsp, add_ZToReg32. apply Hk.
    assert (Hu: Zmod.unsigned (ZToReg (sp0 + off) : word) = sp0 + off)
      by (apply unsigned_ZToReg32; change (2 ^ 32) with 4294967296; lia).
    apply (UEnv_store c); [exact HE | apply length_le_split | rewrite Hu; (Z.div_mod_to_equations; lia) | rewrite Hu; lia | rewrite Hu; lia].
  Qed.
End Common.

Ltac rsimp :=
  repeat first [ rewrite getReg_setReg_same by lia | rewrite getReg_setReg_diff by lia
               | rewrite getReg_x0' | rewrite setReg_0 ].

Ltac pcn N :=
  lazymatch goal with
  | |- UTs (USt ?p ?r ?m ?x ?lg ?h) ?P =>
      let E := fresh "E" in
      assert (E : p = pcZ N) by (vm_compute; reflexivity);
      rewrite E; clear E
  end.

(** Point d'arrêt : trois obligations, dans l'ordre : le pc, les registres (déjà réécrits par [Hr]), puis l'environnement
    (résolu d'emblée quand c'est [EqEnv], sinon laissé à l'appelant avec [Hm] et [Hx]) ; le journal est celui de l'état
    courant ([Hlg]). *)
Ltac ftrap :=
  intros m mc t Hpc Hnp Hr Hm Hx Hlg Ht; exists m, mc; refine (conj Ht (conj _ (conj _ (conj _ Hlg))));
  [ rewrite Hpc; reflexivity | rewrite Hr | try exact (conj Hm Hx) ].

Section Prod.
  Context {BW: Bitwidth 32}.
  Local Notation word := (bits 32).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  Local Notation UTaddi := (UT_addi (width := 32)).
  Local Notation UTadd := (UT_add (width := 32)).
  Local Notation UTlui := (UT_lui (width := 32)).
  Local Notation UTauipc := (UT_auipc (width := 32)).
  Local Notation UTslli := (UT_slli (width := 32)).
  Local Notation UTjal := (UT_jal (width := 32)).
  Local Notation UTjalr := (UT_jalr (width := 32)).
  Local Notation UTbeqt := (UT_beq_taken (width := 32)).
  Local Notation UTbeqn := (UT_beq_not (width := 32)).
  Local Notation UTlbu := (UT_lbu (width := 32)).
  Local Notation UTsw := (UT_sw (width := 32)).
  Local Notation UTecall := (UT_ecall (Hw := eq_refl)).

  Ltac pfetch HC HX k :=
    split;
    [ eapply (fetchable_nth _ _ prod_prog (pcZ 0x2000) k _ _ HC HX); [reflexivity | vm_compute; reflexivity]
    | match goal with
      | [Hp: PmpC ?c ?h0 |- pmp_fetchR (of_hw ?h0) User (regToZ_unsigned (pcZ ?n)) = true] =>
          apply (gate_code_fetch c h0 n); [first [left; split; [reflexivity | lia] | right; split; [reflexivity | lia]] | exact Hp]
      end ].

  (** Registres au point d'arrêt de l'[ecall] de [sys_yield] : [a7 = 0], [ra] vers la boucle, [s0] dans [0, 19]. *)
  Definition YieldRp (r: Registers) : Prop :=
    getReg r 17 = ZToReg 0 /\ getReg r 1 = pcZ 0x206c /\ exists s', getReg r 8 = ZToReg s' /\ 0 <= s' <= 19.

  (** De [0x2068] (appel de [sys_yield]) jusqu'à l'[ecall] de [0x2094]. *)
  Lemma phase_tail regs mem xa lg h s' a :
    UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg s' -> 0 <= s' <= 19 -> getReg regs 11 = a ->
    UTs (USt (pcZ 0x2068) regs mem xa lg h)
        (TrapAt 0x2094 (fun r => YieldRp r /\ getReg r 8 = ZToReg s' /\ getReg r 11 = a) (EqEnv mem xa) lg h).
  Proof.
    intros (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & _ & _) H8 Hs H11.
    eapply UTjal; [pfetch HC HX 26%nat | vm_compute; reflexivity | ]. pcn 0x2090.
    eapply UTaddi; [pfetch HC HX 36%nat | ]. pcn 0x2094.
    eapply UTecall; [pfetch HC HX 37%nat | ].
    ftrap. unfold YieldRp. rsimp. repeat rewrite add_ZToReg32.
    refine (conj (conj eq_refl (conj eq_refl (ex_intro _ s' (conj _ Hs)))) (conj _ _));
      rsimp; first [exact H8 | exact H11].
  Qed.

  (** Après le [lbu] de [0x2054] : la branche de [0x2058] ; a4 (l'octet suivant de [msg]) est nul exactement pour
      l'indice 19. *)
  Lemma phase_beq regs mem xa lg h s a :
    UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    Utility.reg_eqb (getReg regs 14) (ZToReg 0) = Z.eqb s 19 -> getReg regs 11 = a ->
    UTs (USt (pcZ 0x2058) regs mem xa lg h) (TrapAt 0x2094 (fun r => YieldRp r /\ YieldV s a r) (EqEnv mem xa) lg h).
  Proof.
    intros HE H8 Hs H14 H11. pose proof HE as (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & _ & _).
    destruct (Utility.reg_eqb (getReg regs 14) (getReg regs 0)) eqn:Hb.
    - assert (E19: s = 19).
      { rewrite getReg_x0' in Hb. rewrite Hb in H14. symmetry in H14. apply Z.eqb_eq in H14. exact H14. }
      subst s.
      eapply UTbeqt; [pfetch HC HX 22%nat | exact Hb | vm_compute; reflexivity | ]. pcn 0x2064.
      eapply UTaddi; [pfetch HC HX 25%nat | ]. pcn 0x2068.
      eapply (phase_tail _ _ _ _ _ 0 a); [exact HE | rsimp; repeat rewrite add_ZToReg32; reflexivity | lia | rsimp; exact H11].
    - assert (Hn: s <> 19).
      { intro E. subst s. rewrite getReg_x0' in Hb. rewrite Hb in H14. discriminate H14. }
      eapply UTbeqn; [pfetch HC HX 22%nat | exact Hb | ]. pcn 0x205c.
      eapply UTaddi; [pfetch HC HX 23%nat | ]. pcn 0x2060.
      eapply UTjal; [pfetch HC HX 24%nat | vm_compute; reflexivity | ]. pcn 0x2068.
      assert (En: nextz s = s + 1) by (unfold nextz; rewrite (proj2 (Z.eqb_neq s 19) Hn); reflexivity).
      unfold YieldV. rewrite En.
      eapply (phase_tail _ _ _ _ _ (s + 1) a); [exact HE | | lia | rsimp; exact H11].
      rsimp. rewrite H8. repeat rewrite add_ZToReg32. reflexivity.
  Qed.

  (** Reprise du producteur à [0x2078] (retour de [sys_send]) jusqu'à l'[ecall] de [sys_yield]. *)
  Lemma phase_send_resume regs mem xa lg h s a :
    UEnv cfgP0 mem xa h ->
    getReg regs 1 = pcZ 0x2048 -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 -> getReg regs 11 = a ->
    UTs (USt (pcZ 0x2078) regs mem xa lg h) (TrapAt 0x2094 (fun r => YieldRp r /\ YieldV s a r) (EqEnv mem xa) lg h).
  Proof.
    intros HE Hra Hs0 Hs H11. pose proof HE as (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & _ & _).
    eapply UTjalr; [pfetch HC HX 30%nat | rewrite Hra; vm_compute; reflexivity | ].
    rewrite setReg_0, Hra. pcn 0x2048.
    eapply UTauipc; [pfetch HC HX 18%nat | ]. pcn 0x204c.
    eapply UTaddi; [pfetch HC HX 19%nat | ]. pcn 0x2050.
    eapply UTadd; [pfetch HC HX 20%nat | ]. pcn 0x2054.
    pose proof (Hmsg (s + 1) ltac:(lia)) as Hz1.
    eapply (UTlbu _ _ _ _ _ _ _ _ _ (msgz (s + 1)));
      [ pfetch HC HX 21%nat
      | rsimp; rewrite Hs0; unfold pcZ; rewrite !add_ZToReg32;
        apply (gate_code_load cfgP0); [left; split; [reflexivity | lia] | exact Hpmp | lia]
      | rsimp; rewrite Hs0; unfold pcZ in *; rewrite !add_ZToReg32;
        replace (0 + 8264 + 88 + s + 1) with (0x20a0 + (s + 1)) by lia; exact Hz1
      | ].
    pcn 0x2058.
    eapply (phase_beq _ _ _ _ _ s a); [exact HE | rsimp; rewrite Hs0; reflexivity | exact Hs | | rsimp; exact H11].
    rsimp. exact (msgw_next_zero s Hs).
  Qed.

  (** Registres au point d'arrêt de l'[ecall] de [sys_send] : [a7 = 1], [ra] vers la suite, [s0] dans [0, 19]. *)
  Definition SendRp (r: Registers) : Prop :=
    getReg r 17 = ZToReg 1 /\ getReg r 1 = pcZ 0x2048 /\ exists s', getReg r 8 = ZToReg s' /\ 0 <= s' <= 19.

  (** De [0x2030] (haut de boucle) jusqu'à l'[ecall] de [sys_send] à [0x2074]. *)
  Lemma phase_loop_top regs mem xa lg h s :
    UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    UTs (USt (pcZ 0x2030) regs mem xa lg h) (TrapAt 0x2074 (fun r => SendRp r /\ SendV s r) (EqEnv mem xa) lg h).
  Proof.
    intros HE H8 Hs. pose proof HE as (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & _ & _).
    eapply UTaddi; [pfetch HC HX 12%nat | ]. pcn 0x2034.
    eapply UTauipc; [pfetch HC HX 13%nat | ]. pcn 0x2038.
    eapply UTaddi; [pfetch HC HX 14%nat | ]. pcn 0x203c.
    eapply UTadd; [pfetch HC HX 15%nat | ]. pcn 0x2040.
    pose proof (Hmsg s ltac:(lia)) as Hz0.
    eapply (UTlbu _ _ _ _ _ _ _ _ _ (msgz s));
      [ pfetch HC HX 16%nat
      | rsimp; rewrite H8; unfold pcZ; rewrite !add_ZToReg32;
        apply (gate_code_load cfgP0); [left; split; [reflexivity | lia] | exact Hpmp | lia]
      | rsimp; rewrite H8; unfold pcZ in *; rewrite !add_ZToReg32;
        replace (0 + 8244 + 108 + s + 0) with (0x20a0 + s) by lia; exact Hz0
      | ].
    pcn 0x2044.
    eapply UTjal; [pfetch HC HX 17%nat | vm_compute; reflexivity | ]. pcn 0x2070.
    eapply UTaddi; [pfetch HC HX 28%nat | ]. pcn 0x2074.
    eapply UTecall; [pfetch HC HX 29%nat | ].
    ftrap. unfold SendRp, SendV. rsimp. repeat rewrite add_ZToReg32.
    refine (conj (conj eq_refl (conj eq_refl (ex_intro _ s (conj _ Hs)))) (conj _ (conj _ _)));
      rsimp; repeat rewrite add_ZToReg32; first [exact H8 | reflexivity].
  Qed.

  (** Reprise du producteur à [0x2098] (retour de [sys_yield]) jusqu'à l'[ecall] de [sys_send]. *)
  Lemma phase_yield_resume regs mem xa lg h s :
    UEnv cfgP0 mem xa h -> getReg regs 1 = pcZ 0x206c -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    UTs (USt (pcZ 0x2098) regs mem xa lg h) (TrapAt 0x2074 (fun r => SendRp r /\ SendV s r) (EqEnv mem xa) lg h).
  Proof.
    intros HE Hra H8 Hs. pose proof HE as (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & _ & _).
    eapply UTjalr; [pfetch HC HX 38%nat | rewrite Hra; vm_compute; reflexivity | ].
    rewrite setReg_0, Hra. pcn 0x206c.
    eapply UTjal; [pfetch HC HX 27%nat | vm_compute; reflexivity | ]. pcn 0x2030.
    eapply (phase_loop_top _ _ _ _ _ s); [exact HE | rsimp; exact H8 | exact Hs].
  Qed.

  (** Départ du producteur à [0x2000] : prologue (sp = 0x5ff0, trois rangements), puis la boucle jusqu'au premier
      [ecall] ([sys_send]). *)
  Lemma phase_start regs mem xa lg h :
    UEnv cfgP0 mem xa h ->
    UTs (USt (pcZ 0x2000) regs mem xa lg h) (TrapAt 0x2074 (fun r => SendRp r /\ SendV 0 r) (fun m x => UEnv cfgP0 m x h) lg h).
  Proof.
    intros HE. pose proof HE as (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & _ & _).
    eapply UTauipc; [pfetch HC HX 0%nat | ]. pcn 0x2004.
    eapply UTaddi; [pfetch HC HX 1%nat | ]. pcn 0x2008.
    eapply UTjal; [pfetch HC HX 2%nat | vm_compute; reflexivity | ]. pcn 0x2018.
    eapply UTaddi; [pfetch HC HX 6%nat | ]. pcn 0x201c.
    eapply UTaddi; [pfetch HC HX 7%nat | ]. pcn 0x2020.
    lazymatch goal with |- UTs (USt ?p ?r ?m ?x ?lg ?hh) ?P =>
      assert (Hsp: getReg r 2 = ZToReg 24560) by (rsimp; repeat rewrite add_ZToReg32; reflexivity);
      revert Hsp; generalize r; intros R Hsp end.
    eapply (sw_stack_u cfgP0 _ _ _ _ _ _ 30 0 24560); [exact HE | pfetch HC HX 8%nat | exact Hsp | (left; split; [reflexivity | split; lia]) | reflexivity | ].
    intros mem1 xa1 HE1. pcn 0x2024. pose proof HE1 as (HC1 & HX1 & _).
    eapply (sw_stack_u cfgP0 _ _ _ _ _ _ 1 4 24560); [exact HE1 | pfetch HC1 HX1 9%nat | exact Hsp | (left; split; [reflexivity | split; lia]) | reflexivity | ].
    intros mem2 xa2 HE2. pcn 0x2028. pose proof HE2 as (HC2 & HX2 & _).
    eapply (sw_stack_u cfgP0 _ _ _ _ _ _ 8 8 24560); [exact HE2 | pfetch HC2 HX2 10%nat | exact Hsp | (left; split; [reflexivity | split; lia]) | reflexivity | ].
    intros mem3 xa3 HE3. pcn 0x202c.
    pose proof HE3 as (HC3 & HX3 & _).
    eapply UTaddi; [pfetch HC3 HX3 11%nat | ]. pcn 0x2030.
    refine (UTs_weak _ _ _ (phase_loop_top _ _ _ _ _ 0 HE3 _ _) _).
    - rsimp. repeat rewrite add_ZToReg32. reflexivity.
    - lia.
    - intros t (m & mc & Ht & Hpc & Hr & (Em & Ex) & Hl). exists m, mc.
      refine (conj Ht (conj Hpc (conj Hr (conj _ Hl)))). rewrite Em, Ex. exact HE3.
  Qed.
End Prod.
