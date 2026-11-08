(** T3, palier 19 : extraction de la spécification SystemVerilog (proofs/fid/FidSVText.v) pour la recouper sur Yosys
    ([scripts/fid-svsem-yosys.sh]).  [run txt ins] relit le module [txt] par [read_mod] et l'évalue par [mod_eval], les
    entrées étant données en hexadécimal ; les sorties sont rendues en hexadécimal.  Les entiers [Z] gardent leur
    extraction par défaut (précision arbitraire). *)

From Coq Require Import String Ascii List ZArith.
Require Import fid.FidSVText.
From Coq Require Import ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlString.
Import ListNotations.
Local Open Scope string_scope.

Definition hexd (d: Z) : ascii :=
  Ascii.ascii_of_nat (if Z.ltb d 10 then 48 + Z.to_nat d else 87 + Z.to_nat d).

Fixpoint zhex (fuel: nat) (z: Z) (acc: string) : string :=
  match fuel with
  | O => acc
  | S f => if Z.eqb z 0 then (match acc with EmptyString => "0" | _ => acc end)
           else zhex f (Z.div z 16) (String (hexd (Z.modulo z 16)) acc)
  end.

(** 65 536 chiffres, soit 262 144 bits : au-delà de la plus large sortie des références (32 768 bits). *)
Definition to_hex (z: Z) : string := zhex 65536 z "".
Definition of_hex (s: string) : Z := match digits_val 16 s with Some v => v | None => 0 end.

Definition mod_ports (txt: string) : list (bool * nat * string) :=
  match read_mod txt with Some m => m_ports m | None => nil end.

Definition run (txt: string) (ins: list (string * string)) : option (list (string * string)) :=
  match read_mod txt with
  | Some m =>
    let iota := fun nm => match find (fun p => String.eqb (fst p) nm) ins with Some (_, h) => of_hex h | None => 0%Z end in
    match mod_eval m iota with
    | Some d => Some (map (fun p => (fst p, to_hex (snd p))) d)
    | None => None
    end
  | None => None
  end.

Extraction "svsem.ml" mod_ports run.
