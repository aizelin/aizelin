(** T6 : le processeur extrait, composé avec le modèle Kami du système mémoire, raffine [p4mm].

    [p4mm = (p4st ++ iom) ++ mm] ([Ex/ProcMemCorrect.v]). [p4sys] garde [p4st], la seule partie extraite en
    Verilog, et remplace [iom ++ mm] par [KSysMem.sysMem] : files bornées, mémoire restreinte à la fenêtre RAM et
    aux registres de périphériques. Toute trace de [p4sys] est une trace de [p4mm] : les théorèmes démontrés sur
    les traces de [p4mm] valent pour [p4sys]. *)
From Coq Require Import Bool String List.
Require Import Kami.Lib.CommonTactics Kami.Lib.ilist Kami.Lib.Word Kami.Lib.Struct Kami.Lib.FMap Kami.Lib.Indexer.
Require Import Kami.Syntax Kami.Semantics Kami.SemFacts Kami.RefinementFacts.
Require Import Kami.Wf Kami.Notations Kami.Tactics Kami.ModuleBoundEx.
Require Import Kami.Ex.MemTypes Kami.Ex.SC Kami.Ex.MemAsync Kami.Ex.ProcMemCorrect.
Require Import KSysMem.

Set Implicit Arguments.

Section SysProc.
  Variables (addrSize maddrSize iaddrSize instBytes dataBytes rfIdx: nat)
            (Hdb: {pdb & dataBytes = S pdb}).
  Variables (fetch: AbsFetch addrSize iaddrSize instBytes dataBytes)
            (dec: AbsDec addrSize instBytes dataBytes rfIdx)
            (exec: AbsExec addrSize instBytes dataBytes rfIdx)
            (ammio: AbsMMIO addrSize).
  Context {indexSize tagSize: nat}.
  Variables (getIndex: forall ty, fullType ty (SyntaxKind (Bit addrSize)) ->
                                  Expr ty (SyntaxKind (Bit indexSize)))
            (getTag: forall ty, fullType ty (SyntaxKind (Bit addrSize)) ->
                                Expr ty (SyntaxKind (Bit tagSize))).
  Variable (procInit: ProcInit addrSize dataBytes rfIdx)
           (memInit: MemInit maddrSize).

  Variables (inRam isDev: IsMMIOT addrSize).
  Hypothesis Hram: forall a, evalExpr (inRam type a) = true -> evalExpr (isMMIO type a) = false.
  Hypothesis Hdev: forall a, evalExpr (isDev type a) = true -> evalExpr (isMMIO type a) = true.
  Variable qsz: nat.

  Definition p4mmK := p4mm Hdb fetch dec exec ammio getIndex getTag procInit memInit.

  (** Le processeur seul, tel qu'il apparaît dans [p4mm]. *)
  Definition p4stK : Modules :=
    ltac:(let t := eval cbv [p4mmK p4mm p4mma p4stf] in p4mmK in
          lazymatch t with
          | ConcatMod (ConcatMod ?p _) _ => exact p
          end).

  Definition p4sys := (p4stK ++ sysMem Hdb memInit inRam isDev qsz)%kami.

  Theorem p4sys_refines_p4mm: p4sys <<== p4mmK.
  Proof.
    unfold p4sys.
    change p4mmK with ((p4stK ++ MemAsync.iom addrSize dataBytes) ++ SC.mm Hdb memInit ammio)%kami.
    ketrans; [|rewrite SemFacts.idElementwiseId; apply traceRefines_assoc_2].
    kmodular.
    - krefl.
    - apply sysMem_refines_memAsync; assumption.
  Qed.

End SysProc.

Goal True. idtac "Print Assumptions p4sys_refines_p4mm:". Abort.
Print Assumptions p4sys_refines_p4mm.
