(* Écrit fid_<règle>.v pour chaque règle du processeur aplati (chaînes Coq extraites en listes de caractères). *)
let s l = String.of_seq (List.to_seq l)
let () =
  let dir = if Array.length Sys.argv > 1 then Sys.argv.(1) else "." in
  List.iter (fun nm ->
      let oc = open_out (Filename.concat dir ("fid_" ^ s nm ^ ".v")) in
      output_string oc (s ((if Sys.getenv_opt "FID_SV" = Some "1" then Fid_gen.out2 else Fid_gen.out) nm)); close_out oc;
      Printf.printf "%s\n%!" (s nm)) Fid_gen.rule_names
