# Formal verification of `system.v` (T6)

[Français](README.md) · **English**

SymbiYosys properties of the hand-written Verilog that plays the role of the processor's memory and peripherals (RAM, address decoding, CLINT, serial transmitter). Run: `scripts/formal-system.sh`; description, results and limits: [docs/t6-system-formel.en.md](../../docs/t6-system-formel.en.md).

- `ram_props.v` — the RAM is equivalent to Kami's byte memory (`memStoreBytes`/`memLoadBytes`), for every address, aligned or not; inserted into module `ram`.
- `clint_props.v` — the CLINT follows the specification in the header of `hw/rtl/clint.v`; module `clint`.
- `system_props.v` — RAM window, known MMIO registers, answer protocol; module `system`.
- `uart_props.v` — 8N1 frame, `DIV` cycles per bit, independent model; module `uart_tx`.
- `mkTop_stub.v` — stub of the processor with free outputs (every sequence of requests).
- `system.sby` — ten tasks: seven proofs (induction k = 3 or bounded check), three counter-proofs (`expect fail`).

The blocks are under `` `ifdef FORMAL `` and inserted by `scripts/formal-system.py` before the `endmodule` of each module of the composed `system.v`; the RAM's `initial $readmemh` is removed (arbitrary initial contents).
