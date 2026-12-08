(** T3, fidélité : références SystemVerilog de règles du processeur, calculées depuis le terme de Kami aplati par
    [inlineF].  Le terme est la partie processeur de [KamiProc.p4mm] (celui que les théorèmes nomment) :
    [ProcMemCorrect.p4st] appliqué aux mêmes arguments que [KamiProc.p4mm] (la mémoire [mm] et les entrées-sorties
    [iom] en sont les autres facteurs : le côté mémoire de [system.v], vérifié à part, T6).  Le terme d'[Extraction.v]
    que l'imprimeur Bluespec reçoit ([Extraction.targetM], [procInit] à [Default]) donne les mêmes références
    (comparaison par [diff -r] des deux dossiers de références : docs/t3-fidelite-cadrage.md §5.2). *)

From Coq Require Import String List ZArith Lia.
Require Import Kami.Lib.Struct Kami.Lib.Word Kami.Syntax Kami.Inline.
Require Import Kami.Ex.IsaRv32 Kami.Ex.ProcMemCorrect Kami.Ex.MemTypes Kami.Ex.SC.
Require Import Kami.Ex.ProcFetchDecode Kami.Ex.ProcThreeStage.
Require Import processor.KamiProc.
Require Import fid.FidSym fid.FidPrint.
Import ListNotations.
Local Open Scope string_scope.

(** Largeur d'adresse d'instruction de la mémoire programme déployée : 2^10 mots (bram_pgm, pc[11:2]). *)
Definition Hiaddr : (3 <= 14 <= 30)%Z := ltac:(lia).

Definition tgt : Modules :=
  ProcMemCorrect.p4st
    (rv32Fetch _ _ (KamiProc.width_inst_valid Hiaddr)) (rv32Dec _) (rv32Exec _)
    KamiProc.getBTBIndex KamiProc.getBTBTag KamiProc.procInit
    (@f2dPackI _ _) (@f2dRawInstI _ _) (@f2dCurPcI _ _)
    (@f2dNextPcI _ _) (@f2dEpochI _ _)
    (@d2ePackI _ _ _ _ _) (@d2eOpTypeI _ _ _ _ _) (@d2eDstI _ _ _ _ _) (@d2eAddrI _ _ _ _ _)
    (@d2eByteEnI _ _ _ _ _) (@d2eVal1I _ _ _ _ _) (@d2eVal2I _ _ _ _ _)
    (@d2eRawInstI _ _ _ _ _) (@d2eCurPcI _ _ _ _ _) (@d2eNextPcI _ _ _ _ _)
    (@d2eEpochI _ _ _ _ _) (@e2wPackI _ _ _ _ _) (@e2wDecInstI _ _ _ _ _) (@e2wValI _ _ _ _ _).
Definition flatI := inlineF tgt.
Definition flat : Modules := fst flatI.

Definition rule_names : list string := map (@attrName _) (getRules flat).

Definition findRule (nm: string) : option (Attribute (Action Void)) :=
  find (fun r => String.eqb (attrName r) nm) (getRules flat).

Definition out (nm: string) : string :=
  match findRule nm with
  | Some r => sv_rule nm (symRule r)
  | None => "absent : " ++ nm
  end.

Redirect "fid_inline_ok" Eval vm_compute in snd flatI.
Redirect "fid_rules" Eval vm_compute in rule_names.
Redirect "fid_modifyPc" Eval vm_compute in out "modifyPc".
Redirect "fid_wrongEpoch" Eval vm_compute in out "wrongEpoch".

