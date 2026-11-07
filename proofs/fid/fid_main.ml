(* Écrit fid_<règle>.v pour chaque règle du processeur aplati (chaînes Coq extraites en listes de caractères).
   FID_CHECK=1 : ne fait que le contrôle de palier 9 (FidFresh : [rule_ok], [rule_translated] pour chaque règle) ;
   code de sortie 1 si une règle échoue. *)
let s l = String.of_seq (List.to_seq l)
let check () =
  let bad = ref 0 and tr = ref 0 and n = ref 0 in
  List.iter (fun (nm, (ok, translated)) ->
      incr n; if translated then incr tr;
      if not ok then incr bad;
      Printf.printf "%-22s rule_ok=%b traduite=%b\n%!" (s nm) ok translated) Fid_gen.chk_rules;
  Printf.printf "fid_check: %d règles, %d traduites par tosv_g true, %d échec(s) de rule_ok\n%!" !n !tr !bad;
  exit (if !bad = 0 && !tr = !n then 0 else 1)
let () =
  if Sys.getenv_opt "FID_CHECK" = Some "1" then check ();
  let dir = if Array.length Sys.argv > 1 then Sys.argv.(1) else "." in
  List.iter (fun nm ->
      let oc = open_out (Filename.concat dir ("fid_" ^ s nm ^ ".v")) in
      output_string oc (s ((if Sys.getenv_opt "FID_SV" = Some "1" then Fid_gen.out2 else Fid_gen.out) nm)); close_out oc;
      Printf.printf "%s\n%!" (s nm)) Fid_gen.rule_names
