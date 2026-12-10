"""Prédicats de scripts/exec-invariants.py : un module par famille, liste PREDICATES de Pred.
Un Pred traduit en Python un énoncé Rocq (champ `ref` : fichier:ligne) ; il est TESTÉ sur l'exécution, pas prouvé."""
from dataclasses import dataclass
from typing import Callable


@dataclass
class Pred:
    name: str
    ref: str          # fichier Rocq:lignes traduits
    fn: Callable      # fn(ctx) -> None si vrai, sinon un message (str)
    phase: str = "step"   # "init" : évalué une fois sur l'état de reset ; "step" : après chaque pas
    known: str = ""       # non vide : casse attendue (raison) ; signalée, mais hors du code de sortie


# Constantes de disposition (proofs/kernel/KImageStat.v l.4 : bloc {cur, np} 0x800, contextes 0x840 de 144 octets,
# files 0xA00 ; le mot 32 d'un contexte est son pc : KUConProl.v l.341 `ctxw ctxs 0 32 = pcZ n`).
CUR, CTX, CTXSZ = 0x800, 0x840, 144
CFGP0, CFGP1, CFGP2 = 0x0B000D00, 0x0B000D08, 0x00000D00     # proofs/priv/KernelPmpProc.v l.21-25


def w32(cpu, a):
    return int.from_bytes(cpu.ram[a:a + 4], "little")


def cur(cpu):
    return w32(cpu, CUR)


def ctx_pc(cpu, p):
    return w32(cpu, CTX + CTXSZ * p + 128)
