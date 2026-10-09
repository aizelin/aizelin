# Installation de l'environnement (Windows → WSL2)

Machine de départ (ancien PC) : Ryzen 5 5600G (6c/12t), 15,6 Go de RAM, virtualisation activée. Disques fixes : C: SSD 38 Go libres, D: SSD 29 Go libres, F: 209 Go libres sur un disque étiqueté « hdd » (type non confirmé comme SSD). Les SSD étaient presque pleins ; un disque dur serait nettement plus lent pour les builds Rocq. Les chemins `D:\WSL` ci-dessous sont à remplacer par le disque choisi.

Sur un autre PC, lancer d'abord `scripts\check-new-pc.ps1` (voir [migration-nouveau-pc.md](migration-nouveau-pc.md)) : il propose le disque et le `.wslconfig` adaptés.

Ces étapes demandent des droits administrateur et un redémarrage ; elles sont à faire par vous.

## 1. Installer WSL2 et Ubuntu 24.04

Dans un PowerShell **administrateur** :

```powershell
wsl --install -d Ubuntu-24.04
```

Redémarrer si demandé, créer l'utilisateur Linux au premier lancement, puis vérifier :

```powershell
wsl -l -v
```

## 2. Déplacer la distribution sur D:

```powershell
mkdir D:\WSL
wsl --shutdown
wsl --export Ubuntu-24.04 D:\WSL\ubuntu-24.04.tar
wsl --unregister Ubuntu-24.04
wsl --import Ubuntu-24.04 D:\WSL\Ubuntu-24.04 D:\WSL\ubuntu-24.04.tar --version 2
```

Après un `--import`, l'utilisateur par défaut redevient `root`. Pour rétablir le vôtre, dans la distribution :

```bash
printf '[user]\ndefault=<votre-utilisateur>\n' | sudo tee -a /etc/wsl.conf
```

puis `wsl --shutdown` depuis Windows. Le fichier `D:\WSL\ubuntu-24.04.tar` peut être supprimé ensuite.

## 3. Limiter les ressources

Copier [env/wslconfig.example](../env/wslconfig.example) vers `C:\Users\<vous>\.wslconfig`, puis `wsl --shutdown`.

## 4. Où travailler

Les builds Rocq génèrent des milliers de fichiers ; sur `/mnt/d/…` (système de fichiers Windows vu depuis WSL) c'est nettement plus lent que sur l'ext4 de la distribution (qui, après l'étape 2, est déjà sur D:).

Méthode recommandée : le dépôt Windows `D:\PROJECT\RISC-V` sert de référence, on construit dans un clone sous WSL.

```bash
# côté Windows (une fois), dans D:\PROJECT\RISC-V :
git config receive.denyCurrentBranch updateInstead

# côté WSL :
git clone /mnt/d/PROJECT/RISC-V ~/risc-v
cd ~/risc-v
# ... travail, commits ...
git push origin HEAD
```

`updateInstead` met à jour l'arbre de travail Windows à chaque push, tant qu'il est propre. Pour de simples éditions de documentation, travailler directement sur `/mnt/d/PROJECT/RISC-V` convient.

## 5. Lancer l'installation

```bash
cd ~/risc-v
# 1) fixer OCAML_VERSION et ROCQ_VERSION dans env/versions.env (jalon J0)
# 2) puis :
bash env/setup-ubuntu.sh
```

## Dépannage
- `wsl --install` indique que la virtualisation est désactivée : l'activer dans le BIOS/UEFI (SVM sur AMD). Elle apparaît déjà activée au démarrage de ce projet.
- Manque de place : `wsl --manage Ubuntu-24.04 --set-sparse true` (si votre version de WSL le propose) ou compacter le VHDX après nettoyage.
