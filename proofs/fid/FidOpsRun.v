(** Écrit les modules de test de [FidOps] (quatre morceaux : le printeur de Coq abrège les chaînes de plus de 4 300
    caractères). *)
From Coq Require Import String List.
Require Import fid.FidSym fid.FidPrint fid.FidOps.
Import ListNotations.
Local Open Scope string_scope.
Redirect "fid_optest_ops" Eval vm_compute in optest_module ex_ops.
Redirect "fid_optest_agg0" Eval vm_compute in optest_module (firstn 1 ex_agg).
Redirect "fid_optest_agg0b" Eval vm_compute in optest_module (firstn 1 (skipn 1 ex_agg)).
Redirect "fid_optest_agg1" Eval vm_compute in optest_module (firstn 4 (skipn 3 ex_agg)).
Redirect "fid_optest_agg2" Eval vm_compute in optest_module (firstn 6 (skipn 7 ex_agg)).
Redirect "fid_optest_agg3" Eval vm_compute in optest_module (skipn 13 ex_agg).
