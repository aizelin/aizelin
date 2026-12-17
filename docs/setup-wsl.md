# Installation de l'environnement (Windows → WSL2)

**Français** · [English](setup-wsl.en.md)

Machine actuelle (relevée le 2026-10-09 par `scripts/check-new-pc.ps1`) : Intel Core Ultra 5 226V (8 cœurs, 8 threads), 15,7 Go de RAM, Windows 11 Home, **un seul disque, C: SSD (155 Go libres sur 475)**, hyperviseur actif. WSL n'est pas encore installé. Pas de D: : la distribution reste sur C: (l'objectif d'au moins 60 Go libres est tenu).

Les étapes 1 et 2 demandent des droits administrateur et un redémarrage : elles sont à faire par vous.

## 1. Installer WSL2 et Ubuntu 24.04

Dans un PowerShell **administrateur** :

```powershell
wsl --install -d Ubuntu-24.04
```

Redémarrer si demandé, créer le compte Linux au premier lancement, puis vérifier :

```powershell
wsl -l -v
```

## 2. Limiter les ressources

```powershell
mkdir C:\WSL
copy env\wslconfig.example $env:USERPROFILE\.wslconfig
wsl --shutdown
```

Valeurs : 11 Go de RAM, 6 processeurs, 8 Go de swap sur `C:\WSL\swap.vhdx` (voir [env/wslconfig.example](../env/wslconfig.example)).

## 3. Identité git et accès au dépôt privé, dans WSL

Le dépôt `aizelin/aizelin-riscv` (ex-`kovarci/RISC-V`) est public ; le clone n'exige aucune connexion. (Si vous travaillez sur une copie privée, WSL peut réutiliser la connexion `gh` de Windows, sans second login.) Dans le terminal Ubuntu :

```bash
git config --global user.name "<votre nom>"
git config --global user.email "<votre e-mail>"   # ou <id>+<login>@users.noreply.github.com pour ne pas publier le vôtre
git config --global credential.helper '!"/mnt/c/Program Files/GitHub CLI/gh.exe" auth git-credential'
```

**Ne jamais mettre un vrai email** dans `user.email` : les commits sont publics ou le deviennent.

## 4. Où travailler

Les builds Rocq génèrent des milliers de fichiers ; sur `/mnt/c/…` (système de fichiers Windows vu depuis WSL) c'est nettement plus lent que sur l'ext4 de la distribution. On construit donc dans un clone sous `~`, et **GitHub fait la synchronisation** entre les deux côtés :

```bash
git clone https://github.com/aizelin/aizelin-riscv.git ~/risc-v
cd ~/risc-v
```

Édition côté Windows (`C:\Users\<vous>\Documents\RISC-V`) : `git push`, puis `git pull` dans `~/risc-v` avant de construire. On peut aussi éditer directement dans `~/risc-v`.

## 5. Installer et construire (J0)

```bash
cd ~/risc-v
make setup     # paquets, opam, switch OCaml 4.14.2, Rocq 9.2.0
make proofs    # sous-modules au commit épinglé, make de bedrock2, axiomes de end2end_lightbulb
```

`make proofs` journalise dans `tmp/` (`j0-build.log`, `assumptions-lightbulb.txt`). `JOBS=4 make proofs` réduit le parallélisme si la mémoire manque. Validé le 2026-10-10 sur un clone neuf depuis GitHub : `make proofs` dure environ 41 minutes sur 6 cœurs (dont ~20 min pour les exemples LiveVerif de bedrock2) et se termine par la liste d'axiomes de `end2end_lightbulb`.

## Dépannage
- `wsl --install` indique que la virtualisation est désactivée : l'activer dans le BIOS/UEFI (Intel VT-x). Ici l'hyperviseur apparaît déjà actif.
- Manque de place : `wsl --manage Ubuntu-24.04 --set-sparse true`, ou compacter le VHDX après nettoyage.
- `git clone` demande un mot de passe : vérifier `gh auth status` côté Windows (le compte actif doit être le vôtre) et la ligne `credential.helper` ci-dessus.
