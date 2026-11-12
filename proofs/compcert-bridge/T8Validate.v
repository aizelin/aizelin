(** * T8 : validation de traduction entre l'assembleur émis par CompCert et le binaire lu par riscv-coq.

    CompCert prouve que son code assembleur ([Asm.instruction], après [Asmexpand]) préserve la sémantique du C.  Le théorème du
    dépôt (KHw.hw_system) parle des OCTETS du binaire, décodés par riscv-coq ([decode RV32IM]).  Entre les deux : l'impression de
    l'assembleur (TargetPrinter.ml), GNU [as] (pseudo-instructions) et GNU [ld] (relogement).  Ce fichier ne prouve rien sur ces
    outils : il contrôle, sur les deux programmes réels, que les octets du binaire sont EXACTEMENT ce que le modèle [expand]
    ci-dessous fait de l'assembleur de CompCert.

    CE QUE C'EST : [validated] affirme, pour une fonction, que les mots du binaire à son adresse, décodés par [decode RV32IM],
    sont (instruction pour instruction, immédiats compris) l'expansion de la liste d'[Asm.instruction] que CompCert a émise
    (étiquettes et symboles résolus par la table des symboles de l'ELF).  [expand] est la SPÉCIFICATION de ce que font
    l'assembleur et l'éditeur de liens ; elle est écrite ici à la main, une fois par forme d'instruction, et n'est pas un
    théorème sur [as]/[ld].
    CE QUE CE N'EST PAS : un lien entre la sémantique de [Asm.exec_instr] et celle de riscv-coq (T8 reste ouvert : mémoire à blocs
    contre octets plats, événements, appels externes) ; ni la preuve que le texte [.s] relu par [scripts/t8-asm-to-coq.py] est
    l'[Asm.program] interne de CompCert (le texte est ce que TargetPrinter.ml en imprime ; T7) ; ni une propriété d'un autre
    programme que les deux contrôlés.

    Dépendance : [Archi.ptr64] est un [Parameter] de CompCert ; les décalages [Ptrofs.int] des instructions sont construits avec
    l'hypothèse [Archi.ptr64 = false] (cible rv32), comme dans AbiCompCert.v. *)

From Coq Require Import ZArith List Bool Lia.
Require Import riscv.Spec.Decode.
Require Import compcert.lib.Coqlib compcert.lib.Integers compcert.common.AST compcert.riscV.Asm.
Import ListNotations.

Local Open Scope Z_scope.

(** * Registres *)

Definition rnum (r: ireg) : Z :=
  match r with
  | X1 => 1 | X2 => 2 | X3 => 3 | X4 => 4 | X5 => 5 | X6 => 6 | X7 => 7 | X8 => 8 | X9 => 9 | X10 => 10
  | X11 => 11 | X12 => 12 | X13 => 13 | X14 => 14 | X15 => 15 | X16 => 16 | X17 => 17 | X18 => 18 | X19 => 19
  | X20 => 20 | X21 => 21 | X22 => 22 | X23 => 23 | X24 => 24 | X25 => 25 | X26 => 26 | X27 => 27 | X28 => 28
  | X29 => 29 | X30 => 30 | X31 => 31
  end.

Definition r0num (r: ireg0) : Z := match r with X0 => 0 | X r => rnum r end.

(** * Entiers machine *)

(** Un [Ptrofs.int] de valeur [n] sans réduction modulo (qui, elle, ne calcule pas : [Archi.ptr64] est un [Parameter]) ;
    la preuve d'intervalle utilise [Archi.ptr64 = false]. *)
Lemma ptrofs_modulus32 (Hp: Archi.ptr64 = false) : Ptrofs.modulus = 4294967296.
Proof. unfold Ptrofs.modulus, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize. rewrite Hp. reflexivity. Qed.

Definition in32 (n: Z) : bool := (0 <=? n) && (n <? 4294967296).

Lemma pofs_range (Hp: Archi.ptr64 = false) (n: Z) (H: in32 n = true) : -1 < n < Ptrofs.modulus.
Proof.
  rewrite ptrofs_modulus32 by exact Hp. unfold in32 in H. apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.

Definition pofs (Hp: Archi.ptr64 = false) (n: Z) (H: in32 n = true) : Ptrofs.int := Ptrofs.mkint n (pofs_range Hp n H).

(** Lecture signée sur 32 bits. *)
Definition s32 (n: Z) : Z := let y := n mod 4294967296 in if y >=? 2147483648 then y - 4294967296 else y.

Definition ofs_val (o: offset) : option Z :=
  match o with Ofsimm p => Some (s32 (Ptrofs.intval p)) | Ofslow _ _ => None end.

(** * Modèle de l'assembleur : [expand] *)

(** [syms] : adresse des symboles (table de l'ELF) ; [labs] : adresse des étiquettes locales de la fonction. *)
Record env := mkenv { syms : positive -> option Z; labs : positive -> option Z }.

Definition bind {A B} (o: option A) (f: A -> option B) : option B := match o with Some a => f a | None => None end.

(** Décalage d'un accès mémoire.  [Ofslow id p] est le [%pcrel_lo] de l'[auipc] qui précède immédiatement l'instruction
    ([Ploadsymbol_high], à [pc - 4]) : [lo = d - hi] avec [d = adresse(id) + p - (pc - 4)] et [hi] l'arrondi à 4096. *)
Definition ofs_val_e (e: env) (pc: Z) (o: offset) : option Z :=
  match o with
  | Ofsimm p => Some (s32 (Ptrofs.intval p))
  | Ofslow id p => bind (syms e id) (fun a =>
      let d := a + s32 (Ptrofs.intval p) - (pc - 4) in
      let hi := ((d + 2048) / 4096) * 4096 in
      Some (d - hi))
  end.

(** Ce que GNU [as] et [ld] font de chaque instruction de CompCert.  [mv] = [addi rd, rs, 0] ; [j l] = [jal x0, l] ;
    [call f@plt] relâché par l'éditeur de liens en [jal ra, f] ; [lla rd, s] = [auipc rd, hi ; addi rd, rd, lo] avec
    [hi + lo = s - pc] et [lo] sur 12 bits signés.  Les directives sans code ([Plabel], [Pcfi_*]) donnent la liste vide.
    Toute autre instruction : [None] (le contrôle échoue). *)
Definition expand (e: env) (pc: Z) (i: instruction) : option (list Instruction) :=
  match i with
  | Pmv rd rs => Some [IInstruction (Addi (rnum rd) (rnum rs) 0)]
  | Paddiw rd rs imm => Some [IInstruction (Addi (rnum rd) (r0num rs) (Int.signed imm))]
  | Pslliw rd rs imm => Some [IInstruction (Slli (rnum rd) (r0num rs) (Int.unsigned imm))]
  | Pluiw rd imm => Some [IInstruction (Lui (rnum rd) (s32 (Int.unsigned imm * 4096)))]
  | Paddw rd rs1 rs2 => Some [IInstruction (Decode.Add (rnum rd) (r0num rs1) (r0num rs2))]
  | Plbu rd ra o => bind (ofs_val_e e pc o) (fun v => Some [IInstruction (Lbu (rnum rd) (rnum ra) v)])
  | Psw rs ra o => bind (ofs_val_e e pc o) (fun v => Some [IInstruction (Sw (rnum ra) (rnum rs) v)])
  | Psw_a rs ra o => bind (ofs_val_e e pc o) (fun v => Some [IInstruction (Sw (rnum ra) (rnum rs) v)])
  | Psubw rd rs1 rs2 => Some [IInstruction (Sub (rnum rd) (r0num rs1) (r0num rs2))]
  | Pmulw rd rs1 rs2 => Some [MInstruction (Mul (rnum rd) (r0num rs1) (r0num rs2))]
  | Pmulhw rd rs1 rs2 => Some [MInstruction (Mulh (rnum rd) (r0num rs1) (r0num rs2))]
  | Pmulhuw rd rs1 rs2 => Some [MInstruction (Mulhu (rnum rd) (r0num rs1) (r0num rs2))]
  | Pdivw rd rs1 rs2 => Some [MInstruction (Div (rnum rd) (r0num rs1) (r0num rs2))]
  | Pdivuw rd rs1 rs2 => Some [MInstruction (Divu (rnum rd) (r0num rs1) (r0num rs2))]
  | Premw rd rs1 rs2 => Some [MInstruction (Rem (rnum rd) (r0num rs1) (r0num rs2))]
  | Premuw rd rs1 rs2 => Some [MInstruction (Remu (rnum rd) (r0num rs1) (r0num rs2))]
  | Psltw rd rs1 rs2 => Some [IInstruction (Slt (rnum rd) (r0num rs1) (r0num rs2))]
  | Psltuw rd rs1 rs2 => Some [IInstruction (Sltu (rnum rd) (r0num rs1) (r0num rs2))]
  | Pandw rd rs1 rs2 => Some [IInstruction (And (rnum rd) (r0num rs1) (r0num rs2))]
  | Porw rd rs1 rs2 => Some [IInstruction (Or (rnum rd) (r0num rs1) (r0num rs2))]
  | Pxorw rd rs1 rs2 => Some [IInstruction (Xor (rnum rd) (r0num rs1) (r0num rs2))]
  | Psllw rd rs1 rs2 => Some [IInstruction (Sll (rnum rd) (r0num rs1) (r0num rs2))]
  | Psrlw rd rs1 rs2 => Some [IInstruction (Srl (rnum rd) (r0num rs1) (r0num rs2))]
  | Psraw rd rs1 rs2 => Some [IInstruction (Sra (rnum rd) (r0num rs1) (r0num rs2))]
  | Psltiw rd rs imm => Some [IInstruction (Slti (rnum rd) (r0num rs) (Int.signed imm))]
  | Psltiuw rd rs imm => Some [IInstruction (Sltiu (rnum rd) (r0num rs) (Int.signed imm))]
  | Pandiw rd rs imm => Some [IInstruction (Andi (rnum rd) (r0num rs) (Int.signed imm))]
  | Poriw rd rs imm => Some [IInstruction (Ori (rnum rd) (r0num rs) (Int.signed imm))]
  | Pxoriw rd rs imm => Some [IInstruction (Xori (rnum rd) (r0num rs) (Int.signed imm))]
  | Psrliw rd rs imm => Some [IInstruction (Srli (rnum rd) (r0num rs) (Int.unsigned imm))]
  | Psraiw rd rs imm => Some [IInstruction (Srai (rnum rd) (r0num rs) (Int.unsigned imm))]
  | Pbnew a b l => bind (labs e l) (fun t => Some [IInstruction (Bne (r0num a) (r0num b) (t - pc))])
  | Pbltw a b l => bind (labs e l) (fun t => Some [IInstruction (Blt (r0num a) (r0num b) (t - pc))])
  | Pbltuw a b l => bind (labs e l) (fun t => Some [IInstruction (Bltu (r0num a) (r0num b) (t - pc))])
  | Pbgew a b l => bind (labs e l) (fun t => Some [IInstruction (Bge (r0num a) (r0num b) (t - pc))])
  | Pbgeuw a b l => bind (labs e l) (fun t => Some [IInstruction (Bgeu (r0num a) (r0num b) (t - pc))])
  | Plb rd ra o => bind (ofs_val_e e pc o) (fun v => Some [IInstruction (Lb (rnum rd) (rnum ra) v)])
  | Plh rd ra o => bind (ofs_val_e e pc o) (fun v => Some [IInstruction (Lh (rnum rd) (rnum ra) v)])
  | Plhu rd ra o => bind (ofs_val_e e pc o) (fun v => Some [IInstruction (Lhu (rnum rd) (rnum ra) v)])
  | Plw rd ra o => bind (ofs_val_e e pc o) (fun v => Some [IInstruction (Lw (rnum rd) (rnum ra) v)])
  | Plw_a rd ra o => bind (ofs_val_e e pc o) (fun v => Some [IInstruction (Lw (rnum rd) (rnum ra) v)])
  | Psb rs ra o => bind (ofs_val_e e pc o) (fun v => Some [IInstruction (Sb (rnum ra) (rnum rs) v)])
  | Psh rs ra o => bind (ofs_val_e e pc o) (fun v => Some [IInstruction (Sh (rnum ra) (rnum rs) v)])
  | Pj_r r _ => Some [IInstruction (Jalr 0 (rnum r) 0)]
  | Pjal_r r _ => Some [IInstruction (Jalr 1 (rnum r) 0)]
  | Pj_s s _ => bind (syms e s) (fun t => Some [IInstruction (Jal 0 (t - pc))])
  | Pfence => Some [IInstruction (Fence 15 15)]
  | Pnop => Some [IInstruction (Addi 0 0 0)]
  | Ploadsymbol_high rd s o =>
      bind (syms e s) (fun a =>
        let d := a + s32 (Ptrofs.intval o) - pc in
        Some [IInstruction (Auipc (rnum rd) (((d + 2048) / 4096) * 4096))])
  | Pbeqw a b l => bind (labs e l) (fun t => Some [IInstruction (Beq (r0num a) (r0num b) (t - pc))])
  | Pj_l l => bind (labs e l) (fun t => Some [IInstruction (Jal 0 (t - pc))])
  | Pjal_s s _ => bind (syms e s) (fun t => Some [IInstruction (Jal 1 (t - pc))])
  | Ploadsymbol rd s o =>
      bind (syms e s) (fun a =>
        let d := a + s32 (Ptrofs.intval o) - pc in
        let hi := ((d + 2048) / 4096) * 4096 in
        Some [IInstruction (Auipc (rnum rd) hi); IInstruction (Addi (rnum rd) (rnum rd) (d - hi))])
  | Pallocframe sz pos =>
      Some [IInstruction (Addi 30 2 0); IInstruction (Addi 2 2 (- sz)); IInstruction (Sw 2 30 (s32 (Ptrofs.intval pos)))]
  | Plabel _ | Pcfi_adjust _ | Pcfi_rel_offset _ => Some []
  | _ => None
  end.

(** Nombre d'instructions réelles de l'expansion (ne dépend ni des symboles ni des étiquettes). *)
Definition isize (i: instruction) : option nat :=
  match i with
  | Pmv _ _ | Paddiw _ _ _ | Pslliw _ _ _ | Pluiw _ _ | Paddw _ _ _ | Plbu _ _ _ | Psw _ _ _ | Psw_a _ _ _
  | Pbeqw _ _ _ | Pj_l _ | Pjal_s _ _
  | Psubw _ _ _
  | Pmulw _ _ _
  | Pmulhw _ _ _
  | Pmulhuw _ _ _
  | Pdivw _ _ _
  | Pdivuw _ _ _
  | Premw _ _ _
  | Premuw _ _ _
  | Psltw _ _ _
  | Psltuw _ _ _
  | Pandw _ _ _
  | Porw _ _ _
  | Pxorw _ _ _
  | Psllw _ _ _
  | Psrlw _ _ _
  | Psraw _ _ _
  | Psltiw _ _ _
  | Psltiuw _ _ _
  | Pandiw _ _ _
  | Poriw _ _ _
  | Pxoriw _ _ _
  | Psrliw _ _ _
  | Psraiw _ _ _
  | Pbnew _ _ _
  | Pbltw _ _ _
  | Pbltuw _ _ _
  | Pbgew _ _ _
  | Pbgeuw _ _ _
  | Plb _ _ _
  | Plh _ _ _
  | Plhu _ _ _
  | Plw _ _ _
  | Plw_a _ _ _
  | Psb _ _ _
  | Psh _ _ _
  | Pj_r _ _
  | Pjal_r _ _
  | Pj_s _ _
  | Pfence
  | Pnop
  | Ploadsymbol_high _ _ _ => Some 1%nat
  | Ploadsymbol _ _ _ => Some 2%nat
  | Pallocframe _ _ => Some 3%nat
  | Plabel _ | Pcfi_adjust _ | Pcfi_rel_offset _ => Some 0%nat
  | _ => None
  end.

(** Adresses des étiquettes d'une fonction commençant à l'adresse [pc]. *)
Fixpoint layout (pc: Z) (code: list instruction) : option (list (positive * Z)) :=
  match code with
  | [] => Some []
  | i :: r =>
      bind (isize i) (fun n =>
        bind (layout (pc + 4 * Z.of_nat n) r) (fun l =>
          Some (match i with Plabel x => (x, pc) :: l | _ => l end)))
  end.

Fixpoint assoc (l: list (positive * Z)) (x: positive) : option Z :=
  match l with [] => None | (y, v) :: r => if Pos.eqb x y then Some v else assoc r x end.

Fixpoint expand_code (e: env) (pc: Z) (code: list instruction) : option (list Instruction) :=
  match code with
  | [] => Some []
  | i :: r =>
      bind (expand e pc i) (fun l =>
        bind (expand_code e (pc + 4 * Z.of_nat (length l)) r) (fun l' => Some (l ++ l')))
  end.

(** * Le binaire : octets, mots *)

Definition byte_at (img: list Z) (k: Z) : Z := nth (Z.to_nat k) img 0.

(** Mot petit-boutiste à l'octet [k]. *)
Definition word_at (img: list Z) (k: Z) : Z :=
  byte_at img k + 256 * byte_at img (k + 1) + 65536 * byte_at img (k + 2) + 16777216 * byte_at img (k + 3).

Fixpoint words_from (img: list Z) (k: Z) (n: nat) : list Z :=
  match n with O => [] | S m => word_at img k :: words_from img (k + 4) m end.

(** * La validation *)

Scheme Equality for Instruction.

(** Version qui calcule ; [validated_sound] la relie à l'égalité structurelle (immédiats compris) entre les instructions
    décodées du binaire et l'expansion de l'assembleur de CompCert. *)
Definition validated_b (img: list Z) (base: Z) (symtab: list (positive * Z)) (addr: Z) (code: list instruction) : bool :=
  match layout addr code with
  | None => false
  | Some ls =>
      match expand_code (mkenv (assoc symtab) (assoc ls)) addr code with
      | None => false
      | Some exp =>
          if list_eq_dec Instruction_eq_dec (map (decode RV32IM) (words_from img (addr - base) (length exp))) exp
          then true else false
      end
  end.

Definition validated (img: list Z) (base: Z) (symtab: list (positive * Z)) (addr: Z) (code: list instruction) : Prop :=
  exists ls exp, layout addr code = Some ls /\
    expand_code (mkenv (assoc symtab) (assoc ls)) addr code = Some exp /\
    map (decode RV32IM) (words_from img (addr - base) (length exp)) = exp.

Lemma validated_sound img base symtab addr code :
  validated_b img base symtab addr code = true -> validated img base symtab addr code.
Proof.
  unfold validated_b, validated.
  destruct (layout addr code) as [ls|] eqn:L; [|discriminate].
  destruct (expand_code _ addr code) as [exp|] eqn:X; [|discriminate].
  destruct (list_eq_dec Instruction_eq_dec _ exp) as [E|]; [|discriminate].
  intros _. exists ls, exp. auto.
Qed.

(** Octets de données ([.byte] de l'assembleur) à l'adresse [addr] du binaire. *)
Definition data_validated (img: list Z) (base addr: Z) (bytes: list Z) : Prop :=
  map (fun j => byte_at img (addr - base + Z.of_nat j)) (seq 0 (length bytes)) = bytes.

Definition data_b (img: list Z) (base addr: Z) (bytes: list Z) : bool :=
  if list_eq_dec Z.eq_dec (map (fun j => byte_at img (addr - base + Z.of_nat j)) (seq 0 (length bytes))) bytes
  then true else false.

Lemma data_sound img base addr bytes : data_b img base addr bytes = true -> data_validated img base addr bytes.
Proof. unfold data_b, data_validated. destruct (list_eq_dec _ _ _); [auto | discriminate]. Qed.

(** Contre-épreuve : le binaire dont l'octet [k] a le bit [bit] retourné. *)
Definition flip (img: list Z) (k bit: Z) : list Z :=
  firstn (Z.to_nat k) img ++ [Z.lxor (byte_at img k) (Z.shiftl 1 bit)] ++ skipn (Z.to_nat k + 1) img.

(** Tous les retournements d'un bit des [n] octets à partir de l'octet [k0]. *)
Definition all_flips (k0: Z) (n: nat) : list (Z * Z) :=
  flat_map (fun j => map (fun b => (k0 + Z.of_nat j, Z.of_nat b)) (seq 0 8)) (seq 0 n).

(** Le contrôle refuse chacun de ces binaires altérés. *)
Definition all_flips_rejected (img: list Z) (base: Z) (symtab: list (positive * Z)) (addr: Z) (code: list instruction)
  (k0: Z) (n: nat) : bool :=
  forallb (fun kb => negb (validated_b (flip img (fst kb) (snd kb)) base symtab addr code)) (all_flips k0 n).

Lemma validated_complete img base symtab addr code :
  validated img base symtab addr code -> validated_b img base symtab addr code = true.
Proof.
  unfold validated_b, validated. intros (ls & exp & L & X & E). rewrite L, X, E.
  destruct (list_eq_dec Instruction_eq_dec exp exp) as [|N]; [reflexivity | exfalso; apply N; reflexivity].
Qed.

Lemma flips_rejected_sound img base symtab addr code k0 n :
  all_flips_rejected img base symtab addr code k0 n = true ->
  forall kb, In kb (all_flips k0 n) -> ~ validated (flip img (fst kb) (snd kb)) base symtab addr code.
Proof.
  unfold all_flips_rejected. rewrite forallb_forall. intros H kb Hin V.
  specialize (H kb Hin). apply negb_true_iff in H. apply validated_complete in V. congruence.
Qed.
