(* T3, palier 19 : évalue un module de référence par la spécification extraite (SVSemExtract.v) sur des entrées
   pseudo-aléatoires.  Usage : svsem_run.exe <fichier.v> <nombre de vecteurs> <graine>
   Sortie : pour chaque vecteur, « VEC i », une ligne « IN nom largeur hex » par entrée, une ligne « OUT nom hex » par
   sortie (ou « EVAL_FAIL ») ; « PARSE_FAIL » si le texte n'est pas relu. *)
let s l = String.of_seq (List.to_seq l)
let cl str = List.of_seq (String.to_seq str)

let read_file f =
  let ic = open_in_bin f in
  let n = in_channel_length ic in
  let b = really_input_string ic n in close_in ic; b

(* Valeur de [w] bits en hexadécimal : zéro, tout à un, un seul bit, ou bits aléatoires. *)
let rand_hex w =
  let nd = (w + 3) / 4 in
  let top = w - 4 * (nd - 1) in
  let digit i v = if i = 0 then v land ((1 lsl top) - 1) else v in
  let mode = Random.int 8 in
  let b = Buffer.create nd in
  (match mode with
   | 0 -> Buffer.add_char b '0'
   | 1 -> for i = 0 to nd - 1 do Buffer.add_char b (Printf.sprintf "%x" (digit i 15)).[0] done
   | 2 -> let k = Random.int w in
          for i = 0 to nd - 1 do
            let lo = 4 * (nd - 1 - i) in
            let v = if k >= lo && k < lo + 4 then 1 lsl (k - lo) else 0 in
            Buffer.add_char b (Printf.sprintf "%x" v).[0] done
   | _ -> for i = 0 to nd - 1 do Buffer.add_char b (Printf.sprintf "%x" (digit i (Random.int 16))).[0] done);
  Buffer.contents b

let () =
  let file = Sys.argv.(1) and n = int_of_string Sys.argv.(2) and seed = int_of_string Sys.argv.(3) in
  Random.init seed;
  let txt = cl (read_file file) in
  let ports = Svsem.mod_ports txt in
  if ports = [] then (print_endline "PARSE_FAIL"; exit 1);
  let ins = List.filter_map (fun ((isin, w), nm) -> if isin then Some (s nm, w) else None) ports in
  for v = 1 to n do
    let vals = List.map (fun (nm, w) -> (nm, w, rand_hex w)) ins in
    Printf.printf "VEC %d\n" v;
    List.iter (fun (nm, w, h) -> Printf.printf "IN %s %d %s\n" nm w h) vals;
    (match Svsem.run txt (List.map (fun (nm, _, h) -> (cl nm, cl h)) vals) with
     | Some outs -> List.iter (fun (nm, h) -> Printf.printf "OUT %s %s\n" (s nm) (s h)) (List.rev outs)
     | None -> print_endline "EVAL_FAIL");
    flush stdout
  done
