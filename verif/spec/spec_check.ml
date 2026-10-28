(* Aizelin : rejoue une trace d'Aizelin Lab contre la spécification exécutable extraite de Coq.

   Usage : spec_check TRACE [MAX_RETRAITS]

   TRACE est une trace de scripts/lab-trace.sh (lignes « I adresse mot » pour l'image, « R … » pour les
   retraits, « C … » pour les caractères écrits sur le port de sortie).  L'état initial est l'état de reset de
   la spécification (verif/spec/SpecExtract.v, init_state) : pc 0, mode M, registres et CSR à 0, RAM de 32 Kio
   égale à l'image, adresses exécutables [0, 0x4000).  Pour chaque retrait, dans l'ordre :
   - le pc de la spécification est celui de l'instruction retirée, et le mot de sa mémoire à ce pc est
     l'instruction retirée ;
   - un pas de la spécification (SpecExec.exec_step, fil du timer à 0) est calculé ; il ne doit pas être
     refusé ;
   - si le matériel écrit un registre (retraits N et L), la spécification y a écrit la même valeur ;
   - si le matériel lève une faute d'accès (F : lecture, G : écriture), la spécification est en mode M avec la
     cause 5 ou 7.
   À la fin : les caractères écrits par la spécification sur le port 0x1001200c sont ceux de la trace (la trace
   peut en avoir un de plus, écrit sur le bus avant la fin de la simulation et retiré après), et la
   spécification n'a fait aucun autre accès MMIO.  Sortie 0 si tout concorde, 1 au premier écart. *)

open Spec_exec

let rec pos_of_int n =
  if n = 1 then XH else if n land 1 = 1 then XI (pos_of_int (n lsr 1)) else XO (pos_of_int (n lsr 1))

let z_of_int n = if n = 0 then Z0 else if n > 0 then Zpos (pos_of_int n) else Zneg (pos_of_int (- n))

let rec int_of_pos = function XH -> 1 | XI p -> (2 * int_of_pos p) + 1 | XO p -> 2 * int_of_pos p

let int_of_z = function Z0 -> 0 | Zpos p -> int_of_pos p | Zneg p -> - int_of_pos p

let str l = String.of_seq (List.to_seq l)

let hex s = int_of_string ("0x" ^ s)

type retrait = { cyc : int; kind : string; pc : int; inst : int; rd : int option; v : int }

let ram_bytes = 1 lsl 15
let xaddr_bytes = 1 lsl 14
let port = 0x1001200c

let () =
  let file = Sys.argv.(1) in
  let max_r = if Array.length Sys.argv > 2 then int_of_string Sys.argv.(2) else max_int in
  let words = Array.make (ram_bytes / 4) 0 in
  let rets = ref [] and chars = ref [] in
  let ic = open_in file in
  (try
     while true do
       match String.split_on_char ' ' (input_line ic) with
       | [ "I"; a; w ] -> words.(hex a / 4) <- hex w
       | "R" :: c :: k :: pc :: inst :: rd :: v :: _ ->
           rets :=
             { cyc = int_of_string c; kind = k; pc = hex pc; inst = hex inst;
               rd = (if rd = "-" then None else Some (int_of_string rd));
               v = (if v = "-" then 0 else hex v) }
             :: !rets
       | [ "C"; _; ch ] -> chars := int_of_string ch :: !chars
       | _ -> ()
     done
   with End_of_file -> close_in ic);
  let rets = List.rev !rets and chars = List.rev !chars in
  let m = ref empty_mem in
  for i = 0 to ram_bytes - 1 do
    m := mem_put !m (z_of_int i) (z_of_int ((words.(i / 4) lsr (8 * (i land 3))) land 255))
  done;
  let xs = List.init xaddr_bytes (fun i -> mk_word (z_of_int i)) in
  let s = ref (init_state !m xs) in
  let n = ref 0 and nreg = ref 0 and nfault = ref 0 in
  let t0 = Unix.gettimeofday () in
  let fail fmt =
    Printf.ksprintf (fun msg -> Printf.printf "ÉCART au retrait %d : %s\n%!" (!n + 1) msg; exit 1) fmt
  in
  (try
     List.iter
       (fun r ->
         if !n >= max_r then raise Exit;
         let pc = int_of_z (st_pc !s) in
         if pc <> r.pc then fail "cycle %d : pc de la spécification %08x, du matériel %08x" r.cyc pc r.pc;
         (match st_word !s (z_of_int pc) with
          | Some w when int_of_z w = r.inst -> ()
          | Some w -> fail "cycle %d : mot %08x à %08x dans la spécification, %08x retiré" r.cyc (int_of_z w) pc r.inst
          | None -> fail "cycle %d : pas de mot à %08x dans la mémoire de la spécification" r.cyc pc);
         (match step !s with
          | None -> fail "cycle %d : la spécification refuse le pas à %08x (%s)" r.cyc pc (str (step_reason !s))
          | Some s' ->
              (match r.rd with
               | Some rd ->
                   incr nreg;
                   let v = int_of_z (st_reg s' (z_of_int rd)) in
                   if v <> r.v then
                     fail "cycle %d : %08x à %08x écrit x%d = %08x dans la spécification, %08x dans le matériel"
                       r.cyc r.inst pc rd v r.v
               | None -> ());
              if r.kind = "F" || r.kind = "G" then begin
                incr nfault;
                let want = if r.kind = "F" then 5 else 7 in
                if not (st_machine_mode s') || int_of_z (st_mcause s') <> want then
                  fail "cycle %d : faute %s à %08x, la spécification n'a pas levé la cause %d" r.cyc r.kind pc want
              end;
              s := s');
         incr n;
         if !n mod 10000 = 0 then
           Printf.eprintf "  %d retraits rejoués (%.0f s)\n%!" !n (Unix.gettimeofday () -. t0))
       rets
   with Exit -> ());
  let log = List.rev (st_log !s) in
  let spec_chars =
    List.filter_map
      (fun (act, args) ->
        match (str act, List.map int_of_z args) with
        | "MMIOWRITE", [ a; v ] when a = port -> Some ((v lsr 16) land 255)
        | _ -> None)
      log
  in
  let autres = List.length log - List.length spec_chars in
  let ns = List.length spec_chars and nt = List.length chars in
  let rec prefix a b = match (a, b) with [], _ -> true | x :: a', y :: b' -> x = y && prefix a' b' | _ -> false in
  let texte l =
    String.concat ""
      (List.map (fun c -> if c >= 32 && c < 127 then String.make 1 (Char.chr c) else if c = 10 then " / " else "?") l)
  in
  Printf.printf "retraits rejoués : %d sur %d (registres comparés : %d, fautes d'accès : %d), %.0f s\n" !n
    (List.length rets) !nreg !nfault (Unix.gettimeofday () -. t0);
  Printf.printf "caractères : %d par la spécification, %d dans la trace ; accès MMIO autres : %d\n" ns nt autres;
  Printf.printf "sortie de la spécification : %s\n" (texte spec_chars);
  if autres <> 0 then (Printf.printf "ÉCART : accès MMIO autres que le port de sortie\n"; exit 1);
  if !n = List.length rets && not (prefix spec_chars chars && nt - ns <= 1) then
    (Printf.printf "ÉCART : les caractères diffèrent\n"; exit 1);
  if !n < List.length rets && not (prefix spec_chars chars) then
    (Printf.printf "ÉCART : les caractères diffèrent\n"; exit 1);
  Printf.printf "concordance : aucun écart\n"
