(* Aizelin : exécute une image depuis le reset avec la spécification extraite de Coq (verif/spec/SpecExtract.v) et
   imprime la signature d'un test d'architecture (riscv-arch-test, scripts/arch-test.sh).

   Usage : spec_run IMAGE.bin DEBUT FIN [PAS_MAX]
     IMAGE.bin : image binaire chargée à l'adresse 0 (au plus 32 Kio, le reste de la RAM vaut 0) ;
     DEBUT, FIN : bornes de la signature (begin_signature, end_signature), en hexadécimal ;
     PAS_MAX : défaut 200 000 (les tests I et M s'arrêtent en moins de 5 000 pas).
   État initial : celui de spec_check (pc 0, mode M, registres et CSR à 0, adresses exécutables [0, 0x4000)).
   Chaque pas est SpecExec.exec_step false (aucune interruption : le fil du timer est à 0 et MSIP n'est pas
   levé par ces tests).  Arrêt quand une instruction reboucle sur elle-même (RVMODEL_HALT : « j . »).
   Sortie : un mot de la signature par ligne (%08x, comme le banc Verilator et QEMU) ; code 1 si la spécification
   refuse un pas (motif sur la sortie d'erreur) ou si PAS_MAX est atteint. *)

open Spec_exec

let rec pos_of_int n =
  if n = 1 then XH else if n land 1 = 1 then XI (pos_of_int (n lsr 1)) else XO (pos_of_int (n lsr 1))

let z_of_int n = if n = 0 then Z0 else if n > 0 then Zpos (pos_of_int n) else Zneg (pos_of_int (- n))

let rec int_of_pos = function XH -> 1 | XI p -> (2 * int_of_pos p) + 1 | XO p -> 2 * int_of_pos p

let int_of_z = function Z0 -> 0 | Zpos p -> int_of_pos p | Zneg p -> - int_of_pos p

let str l = String.of_seq (List.to_seq l)

let ram_bytes = 1 lsl 15
let xaddr_bytes = 1 lsl 14

let () =
  let file = Sys.argv.(1) in
  let lo = int_of_string ("0x" ^ Sys.argv.(2)) and hi = int_of_string ("0x" ^ Sys.argv.(3)) in
  let max_steps = if Array.length Sys.argv > 4 then int_of_string Sys.argv.(4) else 200_000 in
  let ic = open_in_bin file in
  let len = in_channel_length ic in
  let img = really_input_string ic len in
  close_in ic;
  if len > ram_bytes then (Printf.eprintf "image de %d octets > %d\n" len ram_bytes; exit 1);
  let m = ref empty_mem in
  for i = 0 to ram_bytes - 1 do
    m := mem_put !m (z_of_int i) (z_of_int (if i < len then Char.code img.[i] else 0))
  done;
  let xs = List.init xaddr_bytes (fun i -> mk_word (z_of_int i)) in
  let s = ref (init_state !m xs) and n = ref 0 and halted = ref false in
  while not !halted do
    if !n >= max_steps then (Printf.eprintf "spécification : %d pas sans arrêt\n" max_steps; exit 1);
    let pc = int_of_z (st_pc !s) in
    (match step !s with
     | None ->
         Printf.eprintf "spécification : pas refusé à %08x après %d pas (%s)\n" pc !n (str (step_reason !s));
         exit 1
     | Some s' ->
         incr n;
         if int_of_z (st_pc s') = pc then halted := true;
         s := s')
  done;
  Printf.eprintf "spécification : arrêt à %08x après %d pas\n" (int_of_z (st_pc !s)) !n;
  let a = ref lo in
  while !a < hi do
    (match st_word !s (z_of_int !a) with
     | Some w -> Printf.printf "%08x\n" (int_of_z w)
     | None -> Printf.printf "????????\n");
    a := !a + 4
  done
