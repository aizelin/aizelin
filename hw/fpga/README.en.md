[Français](README.md) · **English** — translation of the French document, which remains the reference.

**Result of the last attempt (without a board)**: simulation of the serial stream = “Hello from CompCert” in a loop; synthesis and
place and route on LFE5UM5G-85F/CABGA381 complete, the divided clock network reaches 5.90 MHz for a requirement of 3.125 MHz,
`ecppack` produces `system.bit`. `nextpnr` reports an unplaced `uart_tx` pin as long as `UART_PIN` is not provided.
