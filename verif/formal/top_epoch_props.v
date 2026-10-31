  // ---- Vérification formelle (T3, scripts/formal-system.sh, tâche top_epoch_prove) : l'invariant des époques **dans mkTop.v** ----
  // Les propriétés par règle (top_ctl_props.v) disent qu'une instruction d'époque périmée est abandonnée ; il reste à dire
  // que les époques du fetch (fEpoch) et de l'exécution (eEpoch) se suivent : elles ne diffèrent que le temps qu'une
  // correction du pc attend dans la file w2d, et toute instruction que le fetch dépose porte l'époque du fetch. Propriété
  // d'induction sur le pipeline entier (k = 3), avec les hypothèses de top_props.v sur l'environnement (system.v) :
  //  - w2d non vide ⇔ fEpoch ≠ eEpoch (une correction en attente, et une seule, sépare les deux époques) ;
  //  - f2d non vide ⇒ son élément porte fEpoch ;
  //  - pendant le chargement initial, aucune correction en attente et les deux époques égales.
  // Dispositions : f2d (`proc_m3_pff_rv`) valide 97, epoch 0 ; w2d (`proc_m7_pff_rv`) valide 64.
`ifdef FORMAL
  always @(*) if (f_init) begin
    assert (proc_m7_pff_rv[64] == (proc_m10_fEpoch != proc_m8_eEpoch));
    if (proc_m3_pff_rv[97]) assert (proc_m3_pff_rv[0] == proc_m10_fEpoch);
    if (!proc_m10_pinit) assert (!proc_m7_pff_rv[64] && proc_m10_fEpoch == proc_m8_eEpoch && !proc_m3_pff_rv[97]);
  end
`endif
