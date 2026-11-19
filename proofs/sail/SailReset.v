(** * Non-vacuité : l'état de reset du modèle Sail satisfait les hypothèses d'état

    La sortie Rocq du modèle perd les initialiseurs de registres du source Sail ([sail_reset_registers] est vide,
    [init_regstate] met [misa] à 0, [pma_regions] à la liste vide).  Ce fichier rétablit ceux dont les théorèmes
    dépendent, depuis le source :
    - [misa] : [MXL = RV32], soit 0x40000000 (model/core/sys_regs.sail, [register misa]) ;
    - [mstatus], [mepc], [mcause], [pmpcfg_n], [pmpaddr_n] : zéros ([init_regstate], vérifié ci-dessous).
    Puis il exécute la fonction de reset du modèle ([reset_misa]) et montre que [misa] vaut [misa_coeur], la constante
    dont [dec_*] et [full_*] font l'hypothèse ; [st_reset] en tire un état concret qui satisfait ensemble les hypothèses
    d'état de ces théorèmes, de [equiv_WFI], de [equiv_MRET] et de [csr_rel csr_tblA].

    Non couvert (listé dans tcb.md) : [pma_regions] (initialiseur [config memory.regions], absent de la sortie Rocq),
    le reste de [reset_sys]. *)

Set Default Timeout 300.
From Stdlib Require Import ZArith Lia List Bool.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import processor.PrivPlatform.
Require processor.PmpSpec.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailBytes Aizelin.Sail.SailDecode
  Aizelin.Sail.SailMret Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailMretBits Aizelin.Sail.SailMretEq Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailCsrInst
  Aizelin.Sail.SailPmpRel2.
Import Defs.
Local Open Scope Z_scope.

(** Valeur initiale de [misa] dans le source Sail : [MXL = RV32] (champ de deux bits de poids fort, valeur 1). *)
Definition misa_init : mword 32 := mword_of_int 1073741824.

Definition st0 : sstate := fun r => register_lookup r init_regstate.

Lemma hs_A : hartSupports Ext_A = returnM false. Proof. reflexivity. Qed.
Lemma hs_C : hartSupports Ext_C = returnM false. Proof. reflexivity. Qed.
Lemma hs_B : hartSupports Ext_B = returnM false. Proof. reflexivity. Qed.
Lemma hs_H : hartSupports Ext_H = returnM false. Proof. reflexivity. Qed.
Lemma hs_M : hartSupports Ext_M = returnM true. Proof. reflexivity. Qed.
Lemma hs_U : hartSupports Ext_U = returnM true. Proof. reflexivity. Qed.
Lemma hs_S : hartSupports Ext_S = returnM false. Proof. reflexivity. Qed.
Lemma hs_V : hartSupports Ext_V = returnM false. Proof. reflexivity. Qed.
Lemma hs_F : hartSupports Ext_F = returnM false. Proof. reflexivity. Qed.
Lemma hs_Zfinx : hartSupports Ext_Zfinx = returnM false. Proof. reflexivity. Qed.

Lemma run_rd_misa (st: sstate) : run (read_reg misa : monad exception (mword 32)) st = Some (st misa, st).
Proof. reflexivity. Qed.

Lemma and_ff : and_boolM (returnM false) (returnM false) = (returnM false : M bool). Proof. reflexivity. Qed.
Lemma run_cb_misa v st : run (csr_name_write_callback "misa" v) st = Some (tt, st). Proof. reflexivity. Qed.
Lemma beb : bool_to_bit base_E_enabled = (('b"0") : mword 1). Proof. reflexivity. Qed.

(** [reset_misa] fait de [misa] la constante du cœur, et ne touche rien d'autre. *)
Lemma reset_misa_run (st: sstate) : st misa = misa_init ->
  exists st', run (reset_misa tt) st = Some (tt, st') /\ st' misa = misa_coeur
    /\ forall r : register, r <> misa -> st' r = st r.
Proof.
  intros H. eexists. split.
  - unfold reset_misa.
    repeat (first [ rewrite run_bind | rewrite run_bind0 | rewrite run_rd_misa | rewrite run_wr | rewrite run_ret
                  | rewrite hs_A | rewrite hs_C | rewrite hs_B | rewrite hs_H | rewrite hs_M | rewrite hs_U | rewrite hs_S
                  | rewrite hs_V | rewrite hs_F | rewrite hs_Zfinx | rewrite and_ff | rewrite run_cb_misa | rewrite beb ];
            cbv beta iota; supsimp).
    reflexivity.
  - split.
    + supsimp. rewrite H. vm_compute. reflexivity.
    + intros r Hr. repeat (rewrite supd_other by (apply not_eq_sym; exact Hr)). reflexivity.
Qed.

(** L'état de reset : [init_regstate] avec [misa] = [misa_init], puis [reset_misa] ; [reset_misa_run] dit qu'il ne
    diffère de [init_regstate] que par [misa] = [misa_coeur].  [cur_privilege] et [mstatus] sont à leur valeur de reset
    (Machine, zéros : [reset_sys] écrit [MIE] et [MPRV] à 0 ; [init_regstate] met le privilège à Machine). *)
Definition st_reset : sstate := supd (supd st0 misa misa_coeur) cur_privilege Machine.

Lemma st_reset_misa_est_celui_du_reset : exists st', run (reset_misa tt) (supd st0 misa misa_init) = Some (tt, st')
  /\ st' misa = st_reset misa /\ forall r : register, r <> misa -> r <> cur_privilege -> st' r = st_reset r.
Proof.
  destruct (reset_misa_run (supd st0 misa misa_init) ltac:(apply supd_same)) as (st' & R & M & O).
  exists st'. split; [exact R|]. split.
  - rewrite M. unfold st_reset. rewrite supd_other by discriminate. rewrite supd_same. reflexivity.
  - intros r Hr Hp. rewrite (O r Hr). unfold st_reset.
    rewrite (supd_other (supd st0 misa misa_coeur) cur_privilege Machine r (not_eq_sym Hp)).
    rewrite (supd_other st0 misa misa_coeur r (not_eq_sym Hr)). rewrite (supd_other st0 misa misa_init r (not_eq_sym Hr)). reflexivity.
Qed.

(** Les champs de la spécification, tous à 0 : l'état de reset des CSR. *)
Definition cs_reset : PrivRegs := mkPrivRegs 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0.

Lemma st_reset_other (r: register) : r <> misa -> r <> cur_privilege -> st_reset r = st0 r.
Proof.
  intros H1 H2. unfold st_reset.
  rewrite (supd_other (supd st0 misa misa_coeur) cur_privilege Machine r (not_eq_sym H2)).
  apply (supd_other st0 misa misa_coeur r (not_eq_sym H1)).
Qed.

Ltac to_st0 := repeat (rewrite st_reset_other by discriminate).

Lemma st_reset_hyps :
  st_reset misa = misa_coeur /\ st_reset cur_privilege = Machine /\ st_reset htif_tohost_base = None
  /\ csr_rel csr_tblA st_reset cs_reset /\ mst_rel st_reset cs_reset
  /\ (r_mpp cs_reset = 0 \/ r_mpp cs_reset = 3) /\ tb (st_reset mstatus) 39 = false
  /\ eq_vec (_get_Mstatus_MPRV (st_reset mstatus)) (('b"1") : mword 1) = false
  /\ pmp_csr_rel st_reset (r_pmpcfg0 cs_reset) (r_pmpaddr0 cs_reset) (r_pmpaddr1 cs_reset) (r_pmpaddr2 cs_reset) (r_pmpaddr3 cs_reset).
Proof.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
  - unfold st_reset. rewrite supd_other by discriminate. apply supd_same.
  - unfold st_reset. apply supd_same.
  - to_st0. vm_compute. reflexivity.
  - intros e He. cbn [csr_tblA In] in He.
    repeat (destruct He as [<-|He]); try contradiction; cbn -[apc]; to_st0; vm_compute; reflexivity.
  - unfold mst_rel. to_st0. vm_compute. repeat split; reflexivity.
  - left. reflexivity.
  - unfold tb. to_st0. vm_compute. reflexivity.
  - to_st0. vm_compute. reflexivity.
  - intros n Hn. cbn -[PmpSpec.pmp_cfg PmpSpec.pmp_addr]. to_st0. repeat split; destruct n as [|[|[|[|n]]]]; try lia; vm_compute; reflexivity.
Qed.
