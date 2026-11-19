# T8 : lire l'Asm avant `Asmexpand` (étude)

**Français** · [English](t8-avant-asmexpand.en.md)

Étude écrite, rien n'est implémenté ni compilé. Estimations non mesurées.

## Situation

Le pilote de CompCert (`driver/Driver.ml`) applique `Compiler.transf_c_program` (partie extraite de Rocq, couverte par le théorème de CompCert) puis `Asmexpand.expand_program` (OCaml écrit à la main, 831 lignes, hors preuve). Le dumper `-sdump` écrit l'`Asm.program` **après** cette seconde étape. T8 contrôle donc que les octets du binaire sont l'expansion (`T8Validate.expand`) d'un `Asm` que le théorème de CompCert ne vise pas : `Asmexpand` est dans la base de confiance (T7), et T8 simule `Asm.exec_instr` sur des instructions que CompCert n'a pas prouvées, d'où des instructions que sa sémantique bloque (`Pfence`, `Pcfi_adjust`) et les accès volatiles déjà aplatis en `lw`/`sw` ordinaires.

## Ce que la piste retirerait

Lire l'`Asm` à la sortie de `transf_c_program`, avant `Asmexpand` :

- `Asmexpand` quitte la base de confiance pour ces programmes : ses expansions (`Pallocframe`, `Pfreeframe`, `Pcsel`, `Pseqw`, `Psnew`, `Pbuiltin`) deviennent des obligations de `T8Validate.expand` contrôlées contre le binaire, au lieu d'être crues ; l'écart « le `Asm` dumpé est la sortie d'`Asmexpand`, extraite, non vérifiée » disparaît.
- La simulation porte sur l'`Asm` que CompCert prouve : les pas `Pallocframe`/`Pfreeframe` sont ceux de sa sémantique (blocs alloués et libérés), non leurs trois instructions.
- Les accès volatiles et `fence` sont des `Pbuiltin` avec leur événement ; ils cessent d'être des instructions bloquées ou aplaties. Le port de sortie (L5, option A retenue) n'y gagne rien : son adresse reste un `Vint` et `volatile_store_sem` exige un `Vptr`.
- Le point 6 de [t9-abi.md](t9-abi.md) perd `Asmexpand`, et le point sur la pile (cadres) se ramène à la sémantique de CompCert.

## Ce qu'elle ne retirerait pas

- `TargetPrinter.ml`, GNU `as` et `ld` : `expand` reste leur spécification écrite à la main, contrôlée contre les octets.
- Le dumper (OCaml, non vérifié) et la lecture Python ; le recoupement avec le texte imprimé continue de couvrir l'imprimeur.
- Les `Parameter` de CompCert (`Archi.ptr64`, `high_half`/`low_half`, `external_functions_sem`) et, par eux, tout `Pbuiltin` qui passe par `external_call` ou `inline_assembly_sem` : l'événement existe mais n'est pas relié aux messages du noyau (points 1 et 2 de t9-abi.md).
- Le front-end C non vérifié (`cparser`), hors T8.

## Coût estimé

- Dumper : écrire les pseudo-instructions (`Pallocframe`, `Pfreeframe`, `Pcsel`, `Pseqw`, `Psnew`, `Pbtbl`, `Pbuiltin`) et, pour `Pbuiltin`, la fonction externe et ses `builtin_arg`/`builtin_res` : 1 à 2 jours, plus la lecture dans `t8_asmread.py` et le recoupement (le texte imprimé est, lui, post-expansion : le recoupement AST/texte change de nature et se fait par `expand`).
- Les deux programmes : `Pallocframe` est déjà simulé (`sim_allocframe`) ; il reste `Pfreeframe` (jamais exécuté) et le `Pbuiltin` du port de sortie si la décision L5 change : 2 à 3 jours.
- Cas général : une simulation par builtin (`memcpy`, `annot`, `va_arg`, `vload`/`vstore`, `fence`…), chacune relative à l'instance de `external_functions_sem` : de l'ordre d'un à deux mois, au prorata des builtins que les programmes emploient.

## Obstacles

- `Asmexpand` change le nombre d'instructions : les adresses et les étiquettes se calculent sur l'expansion ; `layout`/`expand_code` le font déjà par `isize`, mais `Pbuiltin` a une taille qui dépend du builtin et de ses arguments (copies d'agrégats, `memcpy` en boucle), donc une spécification de taille par builtin.
- Les directives CFI (`Pcfi_adjust`, `Pcfi_rel_offset`) sont produites par `Asmexpand` : le texte imprimé les contient, l'`Asm` d'avant non ; le recoupement texte/AST doit les ignorer côté AST.
- Une fois `Pbuiltin` lu, T8 dépend de la sémantique des builtins de CompCert (`Events.v`), non instanciée pour ces programmes ; sans elle l'étape est bloquée comme les appels externes d'aujourd'hui.
- Le point de dump doit être exactement la valeur de `transf_c_program` ; le pilote la passe à `expand_program` sans autre transformation, mais cela se lit dans l'OCaml du pilote, non dans une preuve.

## Recommandation

Faisable en trois à cinq jours pour les deux programmes si le port de sortie reste hors périmètre (option A), pour un gain réel mais borné : `Asmexpand` sort de la base de confiance, les `Parameter` et le front-end y restent. À faire après les simulations mémoire (`lw`, `lh`, `sb`…) et l'extension M, qui touchent les mêmes fichiers (`T8Validate`, `T8Link`, `t8_asmread.py`) ; le cas général ne se justifie que si d'autres programmes que ces deux-là doivent être couverts.
