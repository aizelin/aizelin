# Signaler un problème de sécurité ou de preuve

**Français** · [English](SECURITY.en.md)

Aizelin est un projet de recherche, sans version « en production ». Sont pourtant à signaler, en privé d'abord :

- une **faille dans une preuve** : contre-exemple à un énoncé, axiome ou lemme admis non listé, écart entre ce que dit un document et ce que prouve le code ;
- une **faille dans le matériel engendré** : un comportement du Verilog différent de la spécification ;
- une **erreur dans la base de confiance** ([docs/tcb.md](docs/tcb.md)) : une hypothèse oubliée ou minimisée.

## Versions concernées

Le dernier tag `v*` et la branche `main`. Les tags plus anciens ne reçoivent pas de correction.

## Comment

Utiliser le signalement privé de GitHub (*Security → Report a vulnerability*) sur le dépôt. À défaut, ouvrir une *issue* sans détail exploitable et demander un contact. Donner le commit, l'énoncé concerné et, si possible, la commande qui reproduit.

Une correction ou une mention dans `docs/tcb.md` est publiée en créditant la personne qui a signalé, si elle le souhaite.

## Délais

Le projet est maintenu sans engagement de service : **aucun délai de réponse ni de correction n'est garanti**.

## Hors périmètre

Le projet n'est pas durci contre un attaquant physique ni contre les canaux auxiliaires (temps, consommation). C'est écrit dans la base de confiance : ce n'est pas un défaut à signaler.
