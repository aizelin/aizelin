#!/usr/bin/env python3
"""Configuration du modèle officiel Sail (sail-riscv) pour le cœur d'Aizelin.

Part de la configuration RV32 par défaut de Sail (sail_riscv_sim --rv32 --print-default-config, JSON commenté) et
la restreint à ce que le cœur implémente : RV32, I, M, Zicsr, Zifencei, modes M et U (pas de S ni de H), mtvec direct,
PMP à 4 entrées TOR, pas de compteurs (cycle, time, instret : trap), RAM de 32 Kio à l'adresse 0 (comme
verif/arch-test/link_hw.ld et system.v), CLINT à 0x02000000, port de sortie et SPI en mémoire d'E/S.

Usage : scripts/sail-config.py DÉFAUT.json SORTIE.json
"""
import json
import re
import sys


def strip_comments(text):
    """Retire les commentaires // (hors chaînes) du JSON commenté de Sail."""
    out = []
    for line in text.splitlines():
        in_str = False
        for i, c in enumerate(line):
            if c == '"' and (i == 0 or line[i - 1] != "\\"):
                in_str = not in_str
            elif c == "/" and not in_str and line[i:i + 2] == "//":
                line = line[:i]
                break
        out.append(line)
    return "\n".join(out)


def word(v, n=64):
    return {"len": n, "value": "0x%x" % v}


def region(base, size, kind):
    main = kind == "ram"
    return {
        "base": word(base), "size": word(size),
        "attributes": {
            "mem_type": "MainMemory" if main else "IOMemory",
            "cacheable": main, "coherent": True,
            "executable": main, "readable": True, "writable": True,
            "read_idempotent": main, "write_idempotent": main,
            "misaligned_exceptions": {"load_store": {"None": None}, "vector": {"None": None},
                                      "amo": "AccessFault", "lrsc": "AccessFault"},
            "atomic_support": "AMONone",
            "misaligned_atomicity_granule_size_exp": 0,
            "vector_misaligned_atomicity_granule_size_exp": 0,
            "reservability": "RsrvNone",
            "supports_cbo_zero": False, "supports_pte_read": False, "supports_pte_write": False,
        },
        "include_in_device_tree": main,
    }


def main():
    c = json.loads(strip_comments(open(sys.argv[1], encoding="utf-8").read()))
    b = c["base"]
    assert b["xlen"] == 32
    b["writable_hpm_counters"] = word(0, 32)          # pas de compteurs de performance
    b["hpmevent_width_bits"] = 32                     # sans Sscofpmf, au plus 32 sur RV32
    b["scounteren_writable_bits"] = word(0, 32)
    b["mcounteren_writable_bits"] = word(0, 32)
    b["hcounteren_writable_bits"] = word(0, 32)
    b["mcountinhibit"]["supported"] = False
    b["mtvec"]["vectored"]["supported"] = False        # mtvec direct seulement (écart volontaire listé)
    # mtval sur ebreak : l'ISA laisse le choix (0 ou l'adresse) ; le cœur, comme QEMU, y met 0
    b["xtval_nonzero"]["software_breakpoint"] = False
    b["mstatus"]["fs_legal_states"] = "ExtContext_Off"
    b["mstatus"]["vs_legal_states"] = "ExtContext_Off"

    m = c["memory"]
    m["physaddr_bits"] = 32
    m["asidlen"] = 0
    m["vmidlen"] = 0
    m["pmp"].update({"grain": 0, "count": 16, "usable_count": 4,   # pmpcfg0, pmpaddr0..3
                     "tor_supported": True, "na4_supported": False, "napot_supported": False})
    # Régions : RAM de system.v (32 Kio à 0), CLINT, port de sortie (GPIO, 0x1001200c), SPI ; une petite ROM hors de
    # la carte d'Aizelin reçoit l'arbre de périphériques que Sail peut y écrire.
    m["regions"] = [region(0x0, 0x8000, "ram"), region(0x02000000, 0x10000, "io"),
                    region(0x10012000, 0x1000, "io"), region(0x10024000, 0x1000, "io"),
                    region(0x20000000, 0x10000, "io")]
    m["dtb_address"] = word(0x20000000)

    p = c["platform"]
    # Pas de CLINT : dans le cœur, le fil du timer est un oracle (mip.MTIP se lit 0, écart volontaire) et MSIP est en
    # lecture seule à 0 (isa-conf) ; avec le CLINT de Sail, mtimecmp = 0 au reset poserait MTIP.
    p["clint"] = {"supported": False, "base": 0, "size": 0}
    p["simple_interrupt_generator"] = {"supported": False, "base": 0}
    p["wfi_is_nop"] = True                              # wfi sans effet (écart volontaire listé)
    p["wfi_available_to_user_mode"] = True              # wfi en U : retirée (nop) comme en M, que mstatus.TW soit 0 ou 1 (le cœur et la spécification font de même ; la branche User de execute_WFI ne lit pas TW)
    p["event_selectors"] = []

    e = c["extensions"]
    keep = {"Zicsr", "Zifencei"}
    for name, v in e.items():
        if not isinstance(v, dict):
            continue
        if name in ("M", "U"):
            v["supported"] = True
            v["mutable_misa"] = False                   # misa en lecture seule : 0x40101100
        elif name == "C":
            v["mutable_misa"] = False                   # C se déduit de Zca, Zcf, Zcd (désactivées)
        elif name == "V":
            v["support_level"] = "Disabled"
            v["mutable_misa"] = False
            v["vlen_exp"] = v["elen_exp"] = v["max_index_eew_exp"] = 3   # valeurs minimales quand V est absent
        elif name == "Stateen":
            for k in ("Smstateen", "Ssstateen"):
                v[k]["supported"] = False
        elif "supported" in v:
            v["supported"] = name in keep
            if "mutable_misa" in v:
                v["mutable_misa"] = False
    json.dump(c, open(sys.argv[2], "w", encoding="utf-8"), indent=2, ensure_ascii=False)
    print("écrit", sys.argv[2])


if __name__ == "__main__":
    main()
