# Vérification formelle de `system.v` (T6)

**Français** · [English](README.en.md)

Propriétés SymbiYosys du Verilog écrit à la main qui tient le rôle de la mémoire et des périphériques du processeur (RAM, décodage d'adresses, CLINT, émetteur série). Lancement : `scripts/formal-system.sh` ; description, résultats et limites : [docs/t6-system-formel.md](../../docs/t6-system-formel.md).

- `ram_props.v` — la RAM équivaut à la mémoire d'octets de Kami (`memStoreBytes`/`memLoadBytes`), pour toute adresse, alignée ou non ; insérée dans le module `ram`.
- `clint_props.v` — le CLINT suit la spécification de l'en-tête de `hw/rtl/clint.v` ; module `clint`.
- `system_props.v` — fenêtre RAM, registres MMIO connus, protocole de réponse ; module `system`.
- `uart_props.v` — trame 8N1, `DIV` cycles par bit, modèle indépendant ; module `uart_tx`.
- `mkTop_stub.v` — bouchon du processeur aux sorties libres (toute suite de requêtes).
- `system.sby` — dix tâches : sept preuves (induction k = 3 ou contrôle borné), trois contre-épreuves (`expect fail`).
- `fifo2_props.v` — `FIFO2.v` (bibliothèque de `bsc`, les files `rqs`/`rss` de `Top.bsv`) est une file de deux places en ordre ; gardes supposées sous `FIFO2_STANDALONE` seulement.
- `top_props.v` — le Verilog engendré `mkTop.v` respecte le protocole de `system.v` : jamais de file débordée, chargement initial en lectures RAM, une requête en vol ensuite, `mtip` ; `system.v` abstrait par trois hypothèses.
- `top_compose.v` — remplace les hypothèses sur `system.v` de `top_props.v` par des assertions pour la composition du vrai `system.v` avec le vrai `mkTop.v` (`full_prove`) ; relie le compteur « réponse en route » à l'histoire visible ; seule hypothèse : files vides à la mise sous tension.
- `top.sby` — neuf tâches (si `hw/rtl/generated/mkTop.v` et la bibliothèque de `bsc` sont là) : quatre preuves dont la composition, une couverture, quatre contre-épreuves.

Les blocs sont sous `` `ifdef FORMAL `` et insérés par `scripts/formal-system.py` avant le `endmodule` de chaque module du `system.v` composé ; le `initial $readmemh` de la RAM est retiré (contenu initial quelconque).
