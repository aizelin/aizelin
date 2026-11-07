(** T3, paliers 15 et 16 : la composition pour les deux retraits [wbNm] et [wbNmZ].

    Leurs hypothèses sont démontrées : [ARrule] dans [FidARwb.v] (hors de la liste par défaut de [scripts/fid-gen.sh],
    car très lourd : environ 80 minutes et 8 Go), [NoNDrule] dans [FidGlueWb.v]. Compilation :
    [scripts/fid-gen.sh --retraits]. Avec [FidComposeA] (16 règles), [FidComposeAN] (5 règles à registre natif) et
    [FidComposeI] ([irqSample]), les 24 règles du processeur aplati sont composées, arguments d'appels compris. *)

From Coq Require Import String List.
Require Import fid.FidSym fid.FidRun fid.FidAR fid.FidARwb fid.FidGlue fid.FidGlueWb fid.FidCompose fid.FidComposeA.
Local Open Scope string_scope.

Definition fidelity_args_wbNm := fun r (Hr: rule_of "wbNm" = Some r) => rule_fidelity_args "wbNm" r Hr ar_wbNm nond_wbNm.
Definition fidelity_args_wbNmZ := fun r (Hr: rule_of "wbNmZ" = Some r) => rule_fidelity_args "wbNmZ" r Hr ar_wbNmZ nond_wbNmZ.

Print Assumptions fidelity_args_wbNm.
Print Assumptions fidelity_args_wbNmZ.
