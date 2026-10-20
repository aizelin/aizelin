(** * J6 : validateur de traduction pour les programmes utilisateur.

    Entrées (données pures, produites mécaniquement par [scripts/mk-validate-data.py], sans
    interprétation) :
    - [items] : le flot de lignes du fichier assembleur ([.s] de CompCert ou écrit à la main), étiquettes
      et instructions, opérandes en chaînes brutes ;
    - [words] : l'image binaire finale (octets de [objcopy -O binary] regroupés en mots de 32 bits) ;
    - [syms] : la table des symboles de l'exécutable ([nm]).
    Le validateur lit l'assembleur avec un mini-assembleur écrit ici (seul ce qui est émis par CompCert
    pour du code entier, plus quelques pseudo-instructions), calcule la disposition réelle en lisant
    l'image (les [call] peuvent être relaxés en un seul [jal]), puis vérifie **pour chaque instruction
    attendue que le mot de l'image se décode, avec le décodeur de riscv-coq, en exactement cette
    instruction**.  Tout ce qui n'est pas reconnu fait échouer le contrôle. *)

From Stdlib Require Import ZArith List String Ascii Lia.
Import ListNotations.
Require Import riscv.Spec.Decode.
Open Scope string_scope. Open Scope bool_scope. Open Scope Z_scope.

Inductive item := Lbl (s : string) | Ins (m : string) (ops : list string).

Lemma Instruction_eq_dec : forall a b : Instruction, {a = b} + {a <> b}.
Proof. repeat (decide equality; try apply Z.eq_dec). Defined.

(** ** Analyse des opérandes *)

Definition digit (a : ascii) : option Z :=
  let n := Z.of_nat (nat_of_ascii a) in if (48 <=? n) && (n <=? 57) then Some (n - 48) else None.

Fixpoint parse_digits (l : list ascii) (acc : Z) : option Z :=
  match l with
  | [] => Some acc
  | a :: r => match digit a with Some d => parse_digits r (acc * 10 + d) | None => None end
  end.

Definition hexdigit (a : ascii) : option Z :=
  let n := Z.of_nat (nat_of_ascii a) in
  if (48 <=? n) && (n <=? 57) then Some (n - 48)
  else if (97 <=? n) && (n <=? 102) then Some (n - 87)
  else if (65 <=? n) && (n <=? 70) then Some (n - 55) else None.

Fixpoint parse_hex (l : list ascii) (acc : Z) : option Z :=
  match l with
  | [] => Some acc
  | a :: r => match hexdigit a with Some d => parse_hex r (acc * 16 + d) | None => None end
  end.

Definition parse_nat (l : list ascii) : option Z :=
  match l with
  | [] => None
  | "0"%char :: "x"%char :: ((_ :: _) as r) => parse_hex r 0
  | _ => parse_digits l 0
  end.

Definition parse_int (s : string) : option Z :=
  match list_ascii_of_string s with
  | "-"%char :: r => option_map Z.opp (parse_nat r)
  | l => parse_nat l
  end.

Definition abi_regs : list (string * Z) :=
  [("zero",0);("ra",1);("sp",2);("gp",3);("tp",4);("t0",5);("t1",6);("t2",7);("s0",8);("fp",8);("s1",9);
   ("a0",10);("a1",11);("a2",12);("a3",13);("a4",14);("a5",15);("a6",16);("a7",17);("s2",18);("s3",19);
   ("s4",20);("s5",21);("s6",22);("s7",23);("s8",24);("s9",25);("s10",26);("s11",27);("t3",28);
   ("t4",29);("t5",30);("t6",31)].

Fixpoint assoc {A} (k : string) (l : list (string * A)) : option A :=
  match l with [] => None | (k', v) :: r => if String.eqb k k' then Some v else assoc k r end.

Definition parse_reg (s : string) : option Z :=
  match list_ascii_of_string s with
  | "x"%char :: ((_ :: _) as r) =>
      match parse_digits r 0 with
      | Some n => if (0 <=? n) && (n <=? 31) then Some n else None
      | None => None
      end
  | _ => assoc s abi_regs
  end.

(** [imm(reg)] *)
Fixpoint split_paren (l acc : list ascii) : option (list ascii * list ascii) :=
  match l with
  | "("%char :: r => Some (List.rev acc, r)
  | a :: r => split_paren r (a :: acc)
  | [] => None
  end.

Definition parse_mem (s : string) : option (Z * Z) :=
  match split_paren (list_ascii_of_string s) [] with
  | Some (pre, post) =>
      match List.rev post with
      | ")"%char :: rr =>
          match (match pre with [] => Some 0 | _ => parse_int (string_of_list_ascii pre) end),
                parse_reg (string_of_list_ascii (List.rev rr)) with
          | Some i, Some r => Some (i, r)
          | _, _ => None
          end
      | _ => None
      end
  | None => None
  end.

Definition strip_plt (s : string) : string :=
  let l := list_ascii_of_string s in
  match List.rev l with
  | "t"%char :: "l"%char :: "p"%char :: "@"%char :: r => string_of_list_ascii (List.rev r)
  | _ => s
  end.

(** ** Mini-assembleur *)

Definition sx32 (z : Z) : Z := let m := z mod 4294967296 in if m >=? 2147483648 then m - 4294967296 else m.

Definition rtype : list (string * (Z -> Z -> Z -> Instruction)) :=
  [("add", fun d a b => IInstruction (Decode.Add d a b)); ("sub", fun d a b => IInstruction (Sub d a b));
   ("sll", fun d a b => IInstruction (Sll d a b)); ("slt", fun d a b => IInstruction (Slt d a b));
   ("sltu", fun d a b => IInstruction (Sltu d a b)); ("xor", fun d a b => IInstruction (Xor d a b));
   ("srl", fun d a b => IInstruction (Srl d a b)); ("sra", fun d a b => IInstruction (Sra d a b));
   ("or", fun d a b => IInstruction (Or d a b)); ("and", fun d a b => IInstruction (And d a b));
   ("mul", fun d a b => MInstruction (Mul d a b)); ("mulh", fun d a b => MInstruction (Mulh d a b));
   ("mulhsu", fun d a b => MInstruction (Mulhsu d a b)); ("mulhu", fun d a b => MInstruction (Mulhu d a b));
   ("div", fun d a b => MInstruction (Div d a b)); ("divu", fun d a b => MInstruction (Divu d a b));
   ("rem", fun d a b => MInstruction (Rem d a b)); ("remu", fun d a b => MInstruction (Remu d a b))].

Definition itype : list (string * (Z -> Z -> Z -> Instruction)) :=
  [("addi", fun d a i => IInstruction (Addi d a i)); ("slti", fun d a i => IInstruction (Slti d a i));
   ("sltiu", fun d a i => IInstruction (Sltiu d a i)); ("xori", fun d a i => IInstruction (Xori d a i));
   ("ori", fun d a i => IInstruction (Ori d a i)); ("andi", fun d a i => IInstruction (Andi d a i));
   ("slli", fun d a i => IInstruction (Slli d a i)); ("srli", fun d a i => IInstruction (Srli d a i));
   ("srai", fun d a i => IInstruction (Srai d a i))].

Definition loads : list (string * (Z -> Z -> Z -> Instruction)) :=
  [("lb", fun d a i => IInstruction (Lb d a i)); ("lh", fun d a i => IInstruction (Lh d a i));
   ("lw", fun d a i => IInstruction (Lw d a i)); ("lbu", fun d a i => IInstruction (Lbu d a i));
   ("lhu", fun d a i => IInstruction (Lhu d a i))].

(** [sb rs2, imm(rs1)] : le constructeur prend (rs1, rs2, imm). *)
Definition stores : list (string * (Z -> Z -> Z -> Instruction)) :=
  [("sb", fun a b i => IInstruction (Sb a b i)); ("sh", fun a b i => IInstruction (Sh a b i));
   ("sw", fun a b i => IInstruction (Sw a b i))].

Definition branches : list (string * (Z -> Z -> Z -> Instruction)) :=
  [("beq", fun a b o => IInstruction (Beq a b o)); ("bne", fun a b o => IInstruction (Bne a b o));
   ("blt", fun a b o => IInstruction (Blt a b o)); ("bge", fun a b o => IInstruction (Bge a b o));
   ("bltu", fun a b o => IInstruction (Bltu a b o)); ("bgeu", fun a b o => IInstruction (Bgeu a b o))].

Definition hi_of (off : Z) : Z := (off + 2048) / 4096.
Definition lo_of (off : Z) : Z := off - 4096 * hi_of off.

Definition li_expand (rd z : Z) : list Instruction :=
  if (-2048 <=? z) && (z <=? 2047) then [IInstruction (Addi rd 0 z)]
  else let hi := hi_of z in let lo := lo_of z in
       if lo =? 0 then [IInstruction (Lui rd (sx32 (hi * 4096)))]
       else [IInstruction (Lui rd (sx32 (hi * 4096))); IInstruction (Addi rd rd lo)].

Section Validate.
  Variable fetch : Z -> option Z.            (* mot de 32 bits de l'image à une adresse *)

  Definition is_jal_rd (a rd : Z) : bool :=
    match fetch a with
    | Some w => match decode RV32IM w with IInstruction (Jal r _) => Z.eqb r rd | _ => false end
    | None => false
    end.

  Definition item_size (pc : Z) (m : string) (ops : list string) : Z :=
    if String.eqb m "call" then (if is_jal_rd pc 1 then 4 else 8)
    else if String.eqb m "tail" then (if is_jal_rd pc 0 then 4 else 8)
    else if String.eqb m "lla" || String.eqb m "la" then 8
    else if String.eqb m "li" then
      (match ops with
       | [_; i] => match parse_int i with Some z => 4 * Z.of_nat (List.length (li_expand 0 z)) | None => 4 end
       | _ => 4
       end)
    else 4.

  Fixpoint layout (l : list item) (pc : Z) : list (string * Z) :=
    match l with
    | [] => []
    | Lbl s :: r => (s, pc) :: layout r pc
    | Ins m ops :: r => layout r (pc + item_size pc m ops)
    end.

  Variable env : list (string * Z).          (* étiquettes locales, puis symboles *)

  Definition target (s : string) : option Z := assoc (strip_plt s) env.

  Definition r2 (ops : list string) (f : Z -> Z -> Instruction) : option (list Instruction) :=
    match ops with
    | [d; s] => match parse_reg d, parse_reg s with Some d, Some s => Some [f d s] | _, _ => None end
    | _ => None
    end.

  Definition rimm (ops : list string) (f : Z -> Z -> Instruction) : option (list Instruction) :=
    match ops with
    | [d; i] => match parse_reg d, parse_int i with Some d, Some z => Some [f d z] | _, _ => None end
    | _ => None
    end.

  Definition expand_misc (pc : Z) (m : string) (ops : list string) : option (list Instruction) :=
    if String.eqb m "beqz" then
      (match ops with [a; l] => match parse_reg a, target l with
         | Some a, Some t => Some [IInstruction (Beq a 0 (t - pc))] | _, _ => None end | _ => None end)
    else if String.eqb m "bnez" then
      (match ops with [a; l] => match parse_reg a, target l with
         | Some a, Some t => Some [IInstruction (Bne a 0 (t - pc))] | _, _ => None end | _ => None end)
    else if String.eqb m "mv" then r2 ops (fun d s => IInstruction (Addi d s 0))
    else if String.eqb m "not" then r2 ops (fun d s => IInstruction (Xori d s (-1)))
    else if String.eqb m "neg" then r2 ops (fun d s => IInstruction (Sub d 0 s))
    else if String.eqb m "seqz" then r2 ops (fun d s => IInstruction (Sltiu d s 1))
    else if String.eqb m "snez" then r2 ops (fun d s => IInstruction (Sltu d 0 s))
    else if String.eqb m "li" then
      (match ops with [d; i] => match parse_reg d, parse_int i with
         | Some d, Some z => Some (li_expand d z) | _, _ => None end | _ => None end)
    else if String.eqb m "lui" then rimm ops (fun d z => IInstruction (Lui d (sx32 (z * 4096))))
    else if String.eqb m "auipc" then rimm ops (fun d z => IInstruction (Auipc d (sx32 (z * 4096))))
    else if String.eqb m "nop" then Some [IInstruction (Addi 0 0 0)]
    else if String.eqb m "ret" then Some [IInstruction (Jalr 0 1 0)]
    else if String.eqb m "ecall" then Some [CSRInstruction Ecall]
    else if String.eqb m "jr" then
      (match ops with [s] => match parse_reg s with Some s => Some [IInstruction (Jalr 0 s 0)] | None => None end | _ => None end)
    else if String.eqb m "j" then
      (match ops with [l] => match target l with Some t => Some [IInstruction (Jal 0 (t - pc))] | None => None end | _ => None end)
    else if String.eqb m "jal" then
      (match ops with
       | [l] => match target l with Some t => Some [IInstruction (Jal 1 (t - pc))] | None => None end
       | [d; l] => match parse_reg d, target l with Some d, Some t => Some [IInstruction (Jal d (t - pc))] | _, _ => None end
       | _ => None end)
    else if String.eqb m "jalr" then
      (match ops with
       | [d; mm] => match parse_reg d, parse_mem mm with Some d, Some (i, a) => Some [IInstruction (Jalr d a i)] | _, _ => None end
       | _ => None end)
    else if String.eqb m "call" then
      (match ops with
       | [l] => match target l with
                | Some t => if is_jal_rd pc 1 then Some [IInstruction (Jal 1 (t - pc))]
                            else Some [IInstruction (Auipc 1 (sx32 (hi_of (t - pc) * 4096)));
                                       IInstruction (Jalr 1 1 (lo_of (t - pc)))]
                | None => None end
       | _ => None end)
    else if String.eqb m "tail" then
      (match ops with
       | [l] => match target l with
                | Some t => if is_jal_rd pc 0 then Some [IInstruction (Jal 0 (t - pc))]
                            else Some [IInstruction (Auipc 6 (sx32 (hi_of (t - pc) * 4096)));
                                       IInstruction (Jalr 0 6 (lo_of (t - pc)))]
                | None => None end
       | _ => None end)
    else if String.eqb m "lla" || String.eqb m "la" then
      (match ops with
       | [d; l] => match parse_reg d, target l with
                   | Some d, Some t => Some [IInstruction (Auipc d (sx32 (hi_of (t - pc) * 4096)));
                                             IInstruction (Addi d d (lo_of (t - pc)))]
                   | _, _ => None end
       | _ => None end)
    else None.

  Definition expand (pc : Z) (m : string) (ops : list string) : option (list Instruction) :=
    match assoc m rtype with
    | Some f => match ops with
                | [d; a; b] => match parse_reg d, parse_reg a, parse_reg b with
                               | Some d, Some a, Some b => Some [f d a b] | _, _, _ => None end
                | _ => None end
    | None =>
    match assoc m itype with
    | Some f => match ops with
                | [d; a; i] => match parse_reg d, parse_reg a, parse_int i with
                               | Some d, Some a, Some i => Some [f d a i] | _, _, _ => None end
                | _ => None end
    | None =>
    match assoc m loads with
    | Some f => match ops with
                | [d; mm] => match parse_reg d, parse_mem mm with
                             | Some d, Some (i, a) => Some [f d a i] | _, _ => None end
                | _ => None end
    | None =>
    match assoc m stores with
    | Some f => match ops with
                | [s; mm] => match parse_reg s, parse_mem mm with
                             | Some s, Some (i, a) => Some [f a s i] | _, _ => None end
                | _ => None end
    | None =>
    match assoc m branches with
    | Some f => match ops with
                | [a; b; l] => match parse_reg a, parse_reg b, target l with
                               | Some a, Some b, Some t => Some [f a b (t - pc)] | _, _, _ => None end
                | _ => None end
    | None => expand_misc pc m ops
    end end end end end.

  Fixpoint match_words (a : Z) (l : list Instruction) : bool :=
    match l with
    | [] => true
    | i :: r => match fetch a with
                | Some w => (if Instruction_eq_dec (decode RV32IM w) i then true else false) && match_words (a + 4) r
                | None => false
                end
    end.

  Fixpoint check (l : list item) (pc : Z) : bool :=
    match l with
    | [] => true
    | Lbl _ :: r => check r pc
    | Ins m ops :: r =>
        match expand pc m ops with
        | Some is => match_words pc is && check r (pc + 4 * Z.of_nat (List.length is))
        | None => false
        end
    end.
End Validate.

Definition mk_fetch (base : Z) (words : list Z) : Z -> option Z :=
  fun a => if (base <=? a) && (Z.modulo (a - base) 4 =? 0) then nth_error words (Z.to_nat ((a - base) / 4)) else None.

(** [validate fetch syms items start] : l'objet commence à l'adresse du symbole [start]. *)
Definition validate (fetch : Z -> option Z) (syms : list (string * Z)) (items : list item) (start : string) : bool :=
  match assoc start syms with
  | None => false
  | Some pc0 => check fetch (layout fetch items pc0 ++ syms) items pc0
  end.

(** Diagnostic : adresse et mnémonique de la première instruction non validée. *)
Fixpoint diag (fetch : Z -> option Z) (env : list (string * Z)) (l : list item) (pc : Z) : option (Z * string) :=
  match l with
  | [] => None
  | Lbl _ :: r => diag fetch env r pc
  | Ins m ops :: r =>
      match expand fetch env pc m ops with
      | Some is => if match_words fetch pc is then diag fetch env r (pc + 4 * Z.of_nat (List.length is)) else Some (pc, m)
      | None => Some (pc, m ++ "?")
      end
  end.
Definition validate_diag (fetch : Z -> option Z) (syms : list (string * Z)) (items : list item) (start : string) :=
  match assoc start syms with
  | None => Some (-1, "start")
  | Some pc0 => diag fetch (layout fetch items pc0 ++ syms) items pc0
  end.
