(** * Traduction d'adresse sans MMU pour un privilège quelconque (non virtuel)

    Le modèle compilé ne gère pas l'extension S : [hartSupports Ext_S] vaut [false] ([currentlyEnabled Ext_S] aussi,
    quel que soit l'état), donc [satp_mode p] rend [Bare] pour tout privilège [p].  Pour un privilège [p] qui n'est ni
    VirtualSupervisor ni VirtualUser (donc Machine, Supervisor, User) :
    [is_vmem_active p] est faux, [translateAddr gva (Load Data / Store Data) p] rend l'adresse virtuelle étendue à 34 bits
    avec l'attribut [PBMT_PMA], et [transform_effective_address] est l'identité (pmlen 0), sans modifier l'état.
    Ces lemmes généralisent ceux de [SailMemTrans], [SailMemTransS] et [SailMemAccess] (privilège Machine).

    Axiomes : les énoncés citant [translateAddr] mentionnent [rv32d.plat_term_write] (liste [axiomes-modele.txt]) sans que
    la preuve s'en serve ; les autres lemmes sont clos. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailJump Aizelin.Sail.SailMemPmp Aizelin.Sail.SailRegTac
  Aizelin.Sail.SailMemTrans Aizelin.Sail.SailMemTransS.
Import Defs.
Local Open Scope Z_scope.

Lemma run_hartSupports_S (st: sstate) : run (hartSupports Ext_S) st = Some (false, st).
Proof.
  assert (E: hartSupports Ext_S = returnM false) by (vm_compute; reflexivity). rewrite E. reflexivity.
Qed.

Lemma run_ce_S (st: sstate) : run (currentlyEnabled Ext_S) st = Some (false, st).
Proof.
  assert (E: currentlyEnabled Ext_S = and_boolM (hartSupports Ext_S)
     (and_boolM ((read_reg misa : M (mword 32)) >>= fun w => returnM (eq_vec (_get_Misa_S w) (('b"1") : mword 1)))
        (currentlyEnabled Ext_Zicsr))) by reflexivity.
  rewrite E. unfold and_boolM. rewrite run_bind, run_hartSupports_S. cbv beta iota. apply run_ret.
Qed.

Lemma run_satp_mode_any (p: Privilege) (st: sstate) : run (satp_mode p) st = Some (Bare, st).
Proof.
  unfold satp_mode, or_boolM. rsteps.
  destruct (generic_eq p Machine); cbv iota.
  - reflexivity.
  - rewrite run_bind, run_ce_S. cbv beta iota. reflexivity.
Qed.
