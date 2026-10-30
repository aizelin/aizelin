(* Aizelin : rejoue une trace d'Aizelin Lab contre la spécification exécutable extraite de Coq.

   Usage : spec_check TRACE [MAX_RETRAITS]

   TRACE est une trace de scripts/lab-trace.sh (lignes « I adresse mot » pour l'image, « R … » pour les
   retraits, « M … W … » pour les écritures sur le bus, « C … » pour les caractères écrits sur le port de sortie).
   L'état initial est l'état de reset de la spécification (verif/spec/SpecExtract.v, init_state) : pc 0, mode M,
   registres et CSR à 0, RAM de 32 Kio égale à l'image, adresses exécutables [0, 0x4000).

   Pour chaque retrait, dans l'ordre :
   - le pc de la spécification est celui de l'instruction retirée, et le mot de sa mémoire à ce pc est
     l'instruction retirée ;
   - parmi les issues du pas que la spécification autorise (SpecExec.exec_normal : l'instruction s'exécute ou
     lève un trap ; exec_irq b : une interruption en attente est prise, b = valeur du fil du timer), le pilote
     garde toutes celles qui s'accordent avec le matériel (ensemble d'états, comme un automate non déterministe :
     une interruption et un trap peuvent mener au même gestionnaire, la suite les départage ; l'interruption du
     timer n'est gardée que si aucune autre issue ne s'accorde, ou si le gestionnaire lit ensuite dans mcause une
     cause d'interruption, ce qui départage une interruption du timer prise à la place d'un trap) : même registre écrit
     avec la même valeur (retraits N et L), même
     faute d'accès (F : cause 5, G : cause 7, ou cause 1 : faute de fetch de l'instruction, que le matériel retire
     par la même règle), même pc que le retrait suivant ; aucune issue ne s'accorde, ou la
     spécification refuse le pas : écart ;
   - pour un rangement (retrait S), l'écriture suivante sur le bus est à l'adresse calculée par la spécification,
     avec le masque de sa taille et les octets que la spécification a rangés (RAM ; pour le port de sortie,
     l'adresse seulement, la donnée est contrôlée par les caractères).  Codage du bus de system.v : adresse exacte
     de l'octet, masque non décalé (1, 3 ou f), donnée = registre source entier.
   À la fin : les caractères écrits par la spécification sur le port 0x1001200c sont ceux de la trace (la trace
   peut en avoir un de plus, écrit sur le bus avant la fin de la simulation et retiré après), la spécification n'a
   fait aucun autre accès MMIO, et au plus une écriture sur le bus reste sans rangement retiré.
   Sortie 0 si tout concorde, 1 au premier écart. *)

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
let sext v bits = if v land (1 lsl (bits - 1)) <> 0 then v - (1 lsl bits) else v

let () =
  let file = Sys.argv.(1) in
  let max_r = if Array.length Sys.argv > 2 then int_of_string Sys.argv.(2) else max_int in
  let words = Array.make (ram_bytes / 4) 0 in
  let rets = ref [] and chars = ref [] and writes = Queue.create () in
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
       | [ "M"; c; "W"; a; d; m ] -> Queue.add (int_of_string c, hex a, hex d, hex m) writes
       | [ "C"; _; ch ] -> chars := int_of_string ch :: !chars
       | _ -> ()
     done
   with End_of_file -> close_in ic);
  let rets = Array.of_list (List.rev !rets) and chars = List.rev !chars in
  let nr = Array.length rets in
  let m = ref empty_mem in
  for i = 0 to ram_bytes - 1 do
    m := mem_put !m (z_of_int i) (z_of_int ((words.(i / 4) lsr (8 * (i land 3))) land 255))
  done;
  let xs = List.init xaddr_bytes (fun i -> mk_word (z_of_int i)) in
  (* La spécification n'est pas déterministe (une interruption en attente peut être prise ou non, la valeur du
     fil du timer est libre) : on suit l'ensemble des états qu'elle autorise et qui s'accordent avec la trace
     jusque-là, chacun avec ses compteurs (interruptions prises, fautes d'accès).  En pratique un seul état, deux
     quand une interruption et un trap mènent au même gestionnaire ; au plus max_states sont gardés. *)
  let max_states = 8 in
  let debug = Sys.getenv_opt "SPEC_DEBUG" = Some "1" and ndebug = ref 0 in
  let states = ref [ (init_state !m xs, 0, 0) ] in
  let n = ref 0 and nreg = ref 0 and nst = ref 0 and maxset = ref 1 in
  let t0 = Unix.gettimeofday () in
  let fail fmt =
    Printf.ksprintf (fun msg -> Printf.printf "ÉCART au retrait %d : %s\n%!" (!n + 1) msg; exit 1) fmt
  in
  let reg st r = int_of_z (st_reg st (z_of_int r)) in
  (* accord de l'issue s' (genre k) depuis s avec le retrait r ; None si elle s'accorde, sinon le motif *)
  let accord r bus s s' k =
    let ( >>> ) a f = match a with Some e -> Some e | None -> f () in
    (match r.rd with
     | Some rd ->
         let v = reg s' rd in
         if v = r.v then None else Some (Printf.sprintf "x%d = %08x dans la spécification, %08x dans le matériel" rd v r.v)
     | None -> None)
    >>> (fun () ->
          (* F/G (reqLdF/reqStF) : faute de donnée (cause 5 ou 7) ou faute de fetch de l'instruction elle-même
             (cause 1, rv32MemFault la confond avec la faute de donnée) *)
          if r.kind = "F" || r.kind = "G" then
            let want = if r.kind = "F" then 5 else 7 in
            let c = int_of_z (st_mcause s') in
            if st_machine_mode s' && (c = want || c = 1) then None
            else Some (Printf.sprintf "faute %s : la spécification n'a levé ni la cause %d ni la cause 1" r.kind want)
          else None)
    >>> (fun () ->
          (* rangement : l'écriture sur le bus.  Codage du bus de system.v : adresse exacte de l'octet, masque de la
             taille non décalé (1, 3 ou f), donnée = le registre source entier, octet j à l'adresse + j *)
          match bus with
          | None -> None
          | Some (wc, wa, wd, wm) ->
              let i = r.inst in
              let size = match (i lsr 12) land 7 with 0 -> 1 | 1 -> 2 | 2 -> 4 | _ -> 0 in
              if k <> "normale" then Some "rangement retiré, la spécification a pris une interruption"
              else if (i land 0x7f) <> 0x23 || size = 0 then Some (Printf.sprintf "retrait S d'une instruction %08x qui n'est pas un rangement" i)
              else
                let imm = sext (((i lsr 25) lsl 5) lor ((i lsr 7) land 31)) 12 in
                let ea = (reg s ((i lsr 15) land 31) + imm) land 0xFFFFFFFF in
                if wa <> ea then Some (Printf.sprintf "(bus %d) rangement à %08x selon la spécification, écriture à %08x sur le bus" wc ea wa)
                else if ea >= ram_bytes then None
                else if wm <> (1 lsl size) - 1 then Some (Printf.sprintf "(bus %d) %08x range %d octet(s), masque du bus %x" wc i size wm)
                else
                  let rec bytes j =
                    if j = size then None
                    else
                      match st_byte s' (z_of_int (ea + j)) with
                      | Some b when int_of_z b = (wd lsr (8 * j)) land 255 -> bytes (j + 1)
                      | Some b ->
                          Some (Printf.sprintf "(bus %d) octet %08x = %02x dans la spécification, %02x sur le bus" wc (ea + j)
                                  (int_of_z b) ((wd lsr (8 * j)) land 255))
                      | None -> Some (Printf.sprintf "octet %08x absent de la spécification" (ea + j))
                  in
                  bytes 0)
    >>> (fun () ->
          if !n + 1 < nr then
            let p' = int_of_z (st_pc s') in
            if p' = rets.(!n + 1).pc then None
            else Some (Printf.sprintf "après le pas, pc %08x dans la spécification, retrait suivant à %08x" p' rets.(!n + 1).pc)
          else None)
  in
  (try
     while !n < nr do
       if !n >= max_r then raise Exit;
       let r = rets.(!n) in
       let bus =
         if r.kind = "S" then
           if Queue.is_empty writes then fail "cycle %d : rangement retiré sans écriture sur le bus" r.cyc
           else Some (Queue.pop writes)
         else None
       in
       let errs = ref [] in
       let err e = errs := e :: !errs in
       (* issues essayées : normale et interruption (fil du timer à 0) ; l'interruption du timer (fil à 1) seulement
          si aucune d'elles ne s'accorde, pour aucun état, ou si la lecture de mcause qui suit la désigne (plus bas).
          Les garder toutes les deux à chaque trap pris avec MTIE et MIE levés ouvrirait une branche « interruption du
          timer » qui mène au même gestionnaire et survit jusqu'à la lecture de mcause (jusqu'à 8 états sur GEN_TRAP). *)
       let expand with_timer =
         List.concat_map
           (fun (s, ni, nf) ->
             let pc = int_of_z (st_pc s) in
             if pc <> r.pc then (err (Printf.sprintf "pc de la spécification %08x, du matériel %08x" pc r.pc); [])
             else
               match st_word s (z_of_int pc) with
               | Some w when int_of_z w = r.inst ->
                   let normal = if with_timer then None else step_normal s in
                   if (not with_timer) && normal = None then err ("issue normale refusée (" ^ str (step_reason s) ^ ")");
                   (if with_timer then
                      [ ("interruption du timer", if irq_pending false s then None else step_irq true s) ]
                    else [ ("normale", normal); ("interruption", step_irq false s) ])
                   |> List.filter_map (fun (k, o) ->
                          match o with
                          | None -> None
                          | Some s' -> (
                              match accord r bus s s' k with
                              | None ->
                                  Some (s', (if k = "normale" then ni else ni + 1),
                                        if r.kind = "F" || r.kind = "G" then nf + 1 else nf)
                              | Some e -> err ("issue " ^ k ^ " : " ^ e); None))
               | Some w -> err (Printf.sprintf "mot %08x à %08x dans la spécification, %08x retiré" (int_of_z w) pc r.inst); []
               | None -> err (Printf.sprintf "pas de mot à %08x dans la mémoire de la spécification" pc); [])
           !states
       in
       (* Un trap et une interruption du timer prise à la place de son instruction mènent au même gestionnaire : quand les
          deux s'accordent avec ce retrait, la première lecture de mcause par le gestionnaire dans la trace (csrr rd,
          mcause, avant son mret) choisit l'issue que garderait l'ensemble d'états à cette lecture ; sans lecture, la
          priorité reste à l'issue sans interruption du timer. *)
       let mcause_irq () =
         let rec look q =
           if q >= nr || q > !n + 64 || rets.(q).inst = 0x30200073 then None
           else if rets.(q).inst land 0xfffff07f = 0x34202073 && rets.(q).rd <> None then Some (rets.(q).v land 0x80000000 <> 0)
           else look (q + 1)
         in
         look (!n + 1)
       in
       let next =
         match expand false with
         | [] -> expand true
         | l -> ( match expand true with [] -> l | t -> if mcause_irq () = Some true then t else l)
       in
       if next = [] then fail "cycle %d : %08x à %08x, %s" r.cyc r.inst r.pc (String.concat " ; " (List.rev !errs));
       if debug && List.length next > 1 && !ndebug < 40 then begin
         incr ndebug;
         Printf.eprintf "[%d] %08x %08x %s : %s\n" (!n + 1) r.pc r.inst r.kind
           (String.concat " | "
              (List.map (fun (s', ni, _) ->
                   Printf.sprintf "pc %08x %s mcause %x irq %d" (int_of_z (st_pc s'))
                     (if st_machine_mode s' then "M" else "U") (int_of_z (st_mcause s')) ni) next))
       end;
       let next = List.filteri (fun i _ -> i < max_states) next in
       maxset := max !maxset (List.length next);
       states := next;
       if r.rd <> None then incr nreg;
       if r.kind = "S" then incr nst;
       incr n;
       if !n mod 10000 = 0 then Printf.eprintf "  %d retraits rejoués (%.0f s)\n%!" !n (Unix.gettimeofday () -. t0)
     done
   with Exit -> ());
  let complet = !n = nr and nt = List.length chars in
  let rec prefix a b = match (a, b) with [], _ -> true | x :: a', y :: b' -> x = y && prefix a' b' | _ -> false in
  (* contrôles de fin sur un état : caractères, autres accès MMIO *)
  let fin (s, ni, nf) =
    let log = List.rev (st_log s) in
    let spec_chars =
      List.filter_map
        (fun (act, args) ->
          match (str act, List.map int_of_z args) with
          | "MMIOWRITE", [ a; v ] when a = port -> Some ((v lsr 16) land 255)
          | _ -> None)
        log
    in
    let autres = List.length log - List.length spec_chars and ns = List.length spec_chars in
    let ecart =
      if autres <> 0 then Some "accès MMIO autres que le port de sortie"
      else if complet && not (prefix spec_chars chars && nt - ns <= 1) then Some "les caractères diffèrent"
      else if (not complet) && not (prefix spec_chars chars) then Some "les caractères diffèrent"
      else None
    in
    (ecart, spec_chars, autres, ni, nf)
  in
  let results = List.map fin !states in
  let ecart, spec_chars, autres, ni, nf =
    match List.find_opt (fun (e, _, _, _, _) -> e = None) results with Some x -> x | None -> List.hd results
  in
  let texte l =
    String.concat ""
      (List.map (fun c -> if c >= 32 && c < 127 then String.make 1 (Char.chr c) else if c = 10 then " / " else "?") l)
  in
  Printf.printf
    "retraits rejoués : %d sur %d (registres comparés : %d, rangements comparés au bus : %d, fautes d'accès : %d, interruptions : %d, états suivis au plus : %d), %.0f s\n"
    !n nr !nreg !nst nf ni !maxset (Unix.gettimeofday () -. t0);
  Printf.printf "caractères : %d par la spécification, %d dans la trace ; accès MMIO autres : %d ; écritures sur le bus non appariées : %d\n"
    (List.length spec_chars) nt autres (Queue.length writes);
  Printf.printf "sortie de la spécification : %s\n" (texte spec_chars);
  (match ecart with Some e -> Printf.printf "ÉCART : %s\n" e; exit 1 | None -> ());
  if complet && Queue.length writes > 1 then (Printf.printf "ÉCART : écritures sur le bus sans rangement retiré\n"; exit 1);
  Printf.printf "concordance : aucun écart\n";
  (* SPEC_STAMP=1 (scripts/spec-check.sh, STAMP=1) : une phrase pour l'en-tête de la trace (« # spec … »),
     affichée par Aizelin Lab *)
  if Sys.getenv_opt "SPEC_STAMP" = Some "1" && complet then begin
    let fr n =
      let s = string_of_int n in
      let l = String.length s in
      String.concat "" (List.init l (fun i -> (if i > 0 && (l - i) mod 3 = 0 then " " else "") ^ String.make 1 s.[i]))
    in
    (* accord du nom avec le nombre : « 1 interruption », « 4 interruptions » *)
    let nb k un plusieurs = Printf.sprintf "%s %s" (fr k) (if k = 1 then un else plusieurs) in
    let items =
      [ nb !n "instruction" "instructions"; nb !nreg "écriture de registre" "écritures de registre";
        nb !nst "rangement sur le bus" "rangements sur le bus" ]
      @ (if nf > 0 then [ nb nf "faute d'accès" "fautes d'accès" ] else [])
      @ (if ni > 0 then [ nb ni "interruption" "interruptions" ] else [])
      @ (if spec_chars <> [] then [ nb (List.length spec_chars) "caractère" "caractères" ] else [])
    in
    let rec liste = function [] -> "" | [ x ] -> x | [ x; y ] -> x ^ " et " ^ y | x :: r -> x ^ ", " ^ liste r in
    Printf.printf
      "STAMP Trace rejouée contre la spécification des théorèmes, extraite de Coq (scripts/spec-check.sh) : %s identiques à ceux du matériel%s, aucun écart.\n"
      (liste items)
      (if spec_chars = [] then " ; aucun caractère écrit, ni par la spécification ni par le matériel" else "")
  end
