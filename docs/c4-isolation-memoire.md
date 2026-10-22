# C4 — isolation mémoire entre les deux processus et PMP sur le fetch (cadrage, 2026-10-22)

Ordre décidé avec l'utilisateur : tout le reste d'abord, **l'essai sur carte (C1/C2) en tout dernier**. Ce document cadre C4, rien n'est implémenté.

## 1. État actuel
- `PmpBoot` : `pmpcfg0 = 0x0B0B0D08`, entrées TOR : [0,0x2000) interdit, [0x2000,0x4000) R+X, [0x4000,0x10012000) R+W, [0x10012000,0x10013000) R+W (MMIO). **Les deux processus voient la même fenêtre** : ils peuvent lire et écrire la mémoire l'un de l'autre. Le confinement prouvé (`CUser`, `KConf*`) protège le noyau, pas un processus de l'autre.
- Le fetch d'instruction n'est pas vérifié par la PMP (`tcb.md`).

## 2. C4a — PMP par processus (faisable, chaîne de preuves existante)
Cible : en mode U, le processus *p* ne lit/écrit que sa partition, n'exécute que son code, et le port de sortie n'est ouvert qu'au consommateur.
1. **Disposition disjointe** : aujourd'hui P0 occupe [0x2000, 0x6000) et P1 [0x3000, 0x8000) (piles à 0x6000 / 0x8000) : elles se recouvrent. Il faut des partitions disjointes, p. ex. P0 [0x2000,0x4000), P1 [0x4000,0x6000) (script de liens `sw/user`, `mk-image.py`, `Stat`).
2. **Réglage PMP par processus** avec quatre entrées : e0 TOR interdit [0, base) ; e1 TOR R+X [base, base+code) ; e2 TOR R+W [base+code, base+taille) ; e3 NAPOT R+W sur 0x10012000 (consommateur seulement ; sinon OFF). La priorité à l'entrée de plus bas indice rend e3 indépendante des TOR. Les adresses sont en mots (`pmpaddr = octets/4`).
3. **Où le noyau écrit la PMP** : `bedrock2` n'a pas d'instruction CSR, donc dans le stub de sortie `trap_exit` (assembleur prouvé, `KernelExit.v`) : cinq `csrw` avec valeurs lues dans une table (une ligne de 5 mots par processus) adressée depuis le contexte. Un contexte compte 36 mots dont les mots 0, 33, 34 sont libres, insuffisants pour 5 valeurs : table PMP séparée, indexée par `mscratch` (adresse du contexte) via un calcul fixe ou par un mot « index » du contexte (mot 0).
4. **Preuves** : `trap_exit_a0_RT` (`KernelMT2.v`) à refaire avec cinq `csrw` (`MT_csrrw` existe, hypothèse `hw_ok h → hw_ok (csr_set …)` à discuter pour chaque CSR PMP, masque WARL `0x1F1F1F1F`) ; `PmpBoot` devient un invariant « PMP du processus courant » dans `Good2`/`Dyn` ; `Hcode`, `Hklt`, `UEnv_of_Dyn`, `gate_img` (la porte du mode M reste celle de l'image) à ré-instancier ; `S_img` inchangé. Le confinement `CUser` se refait par processus (la fenêtre d'un processus est plus petite, donc l'argument est plus simple).
5. **Nouveau théorème** : isolation mémoire concrète, p. ex. « une écriture du processus p en mode U tombe dans la partition de p ou sur le port » ; combine avec `abs_isolation`.
Coût estimé : plusieurs sessions longues (1 : disposition + image ; 2 : stub + preuves RT ; 3 : invariant et bouclage ; 4 : théorème d'isolation mémoire).

## 3. C4b — PMP sur le fetch (matériel + T-priv)
Ajouter au cœur Kami la vérification de l'accès `Instr` au fetch (faute de cause 1) et étendre T-priv (`KamiPrivGlue.v`, cas fetch) ; `pmp_ok` existe déjà pour `Instr` côté spécification (`PmpSpec.v`). Difficile : le fetch est fait dans un étage différent, le patch Kami et la preuve de raffinement sont lourds (A4.2 a coûté plusieurs jours sur les données). À faire après C4a ; sans C4b, un processus ne peut pas exécuter la zone d'un autre *si* la PMP ne l'autorise pas… ce qui n'est vérifié que pour les données : le saut vers du code non exécutable n'est pas bloqué aujourd'hui.

## 4. Recommandation
C4a d'abord (sans toucher au matériel), puis C4b. Les deux sont longs (> 1 h par session) : à lancer sur accord explicite.
