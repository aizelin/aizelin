(* Écrit fid_<règle>.v pour chaque règle du processeur aplati (chaînes Coq extraites en listes de caractères).
   FID_SV=1 : imprimeur FidPrint2 ; FID_SV=3 : imprimeur FidPrint3 (module de mk_mod) ; sinon FidPrint.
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
  (* Palier 18 : les lignes de fils de chaque règle sont lisibles (FidReadProg.check_prog). *)
  let bad2 = ref 0 and n2 = ref 0 in
  List.iter (fun nm ->
      incr n2; let ok = Fid_gen.chk_lines nm in
      if not ok then incr bad2;
      Printf.printf "%-22s lignes_lisibles=%b\n%!" (s nm) ok) Fid_gen.rule_names;
  Printf.printf "fid_check_lignes: %d règles, %d échec(s) de check_prog\n%!" !n2 !bad2;
  (* Palier 19 : le texte relu par la spécification de FidSVText.v passe la validation de FidSVCheck.v. *)
  let bad3 = ref 0 and n3 = ref 0 in
  List.iter (fun nm ->
      incr n3; let t0 = Unix.gettimeofday () in let ok = Fid_gen.chk_text nm in
      let dt = Unix.gettimeofday () -. t0 in
      if not ok then incr bad3;
      Printf.printf "%-22s texte_valide=%b etape=%d items=%d (%.1f s)\n%!" (s nm) ok
        (if ok then 0 else Fid_gen.text_stage nm) (Fid_gen.text_items nm) dt) Fid_gen.rule_names;
  Printf.printf "fid_check_texte: %d règles, %d échec(s) de validate\n%!" !n3 !bad3;
  exit (if !bad = 0 && !tr = !n && !bad2 = 0 && !n2 = !n && !bad3 = 0 && !n3 = !n && !n > 0 then 0 else 1)
let () =
  if Sys.getenv_opt "FID_CHECK" = Some "1" then check ();
  let dir = if Array.length Sys.argv > 1 then Sys.argv.(1) else "." in
  List.iter (fun nm ->
      let oc = open_out (Filename.concat dir ("fid_" ^ s nm ^ ".v")) in
      let pr = match Sys.getenv_opt "FID_SV" with
        | Some "1" -> Fid_gen.out2   (* FidPrint2 : une expression à la fois *)
        | Some "3" -> Fid_gen.out3   (* FidPrint3 : le module structuré de mk_mod (palier 17) *)
        | _ -> Fid_gen.out in
      output_string oc (s (pr nm)); close_out oc;
      Printf.printf "%s\n%!" (s nm)) Fid_gen.rule_names
