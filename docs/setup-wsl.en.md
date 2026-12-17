# Setting up the environment (Windows → WSL2)

[Français](setup-wsl.md) · **English** — translation of the French document, which remains the reference.

Machine used for the project (recorded on 2026-10-09 by `scripts/check-new-pc.ps1`): Intel Core Ultra 5 226V (8 cores, 8 threads), 15.7 GB of RAM, Windows 11 Home, **a single disk, C: SSD (155 GB free out of 475)**, hypervisor active. No D: drive: the distribution stays on C: (the goal of at least 60 GB free is met).

Steps 1 and 2 require administrator rights and a reboot.

## 1. Install WSL2 and Ubuntu 24.04

In an **administrator** PowerShell:

```powershell
wsl --install -d Ubuntu-24.04
```

Reboot if asked, create the Linux user at first launch, then check:

```powershell
wsl -l -v
```

## 2. Limit the resources

```powershell
mkdir C:\WSL
copy env\wslconfig.example $env:USERPROFILE\.wslconfig
wsl --shutdown
```

Values: 11 GB of RAM, 6 processors, 8 GB of swap on `C:\WSL\swap.vhdx` (see [env/wslconfig.example](../env/wslconfig.example)).

## 3. Git identity and access to the private repository, in WSL

The repository `aizelin/aizelin-riscv` (formerly `kovarci/RISC-V`) is public; cloning needs no login. (On a private copy, WSL can reuse Windows's `gh` login, without a second login.) In the Ubuntu terminal:

```bash
git config --global user.name "<your name>"
git config --global user.email "<your e-mail>"   # or <id>+<login>@users.noreply.github.com to avoid publishing yours
git config --global credential.helper '!"/mnt/c/Program Files/GitHub CLI/gh.exe" auth git-credential'
```

**Never put a real email address** in `user.email`: commits are public or will become so.

## 4. Where to work

The Rocq builds produce thousands of files; on `/mnt/c/…` (the Windows file system seen from WSL) that is much slower than on the distribution's ext4. So we build in a clone under `~`, and **GitHub synchronises** the two sides:

```bash
git clone https://github.com/aizelin/aizelin-riscv.git ~/risc-v
cd ~/risc-v
```

Editing on the Windows side: `git push`, then `git pull` in `~/risc-v` before building. One can also edit directly in `~/risc-v`.

## 5. Install and build (J0)

```bash
cd ~/risc-v
make setup     # packages, opam, OCaml 4.14.2 switch, Rocq 9.2.0
make proofs    # submodules at the pinned commit, bedrock2's make, axioms of end2end_lightbulb
```

`make proofs` logs into `tmp/` (`j0-build.log`, `assumptions-lightbulb.txt`). `JOBS=4 make proofs` reduces the parallelism if memory runs short. Validated on 2026-10-10 on a fresh clone from GitHub: `make proofs` takes about 41 minutes on 6 cores (of which ~20 min for bedrock2's LiveVerif examples) and ends with the list of axioms of `end2end_lightbulb`.

## Troubleshooting

- `wsl --install` says virtualisation is disabled: enable it in the BIOS/UEFI (Intel VT-x).
- Running out of space: `wsl --manage Ubuntu-24.04 --set-sparse true`, or compact the VHDX after cleaning up.
- `git clone` asks for a password: check `gh auth status` on the Windows side (the active account must be yours) and the `credential.helper` line above.
