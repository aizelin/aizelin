
    (* J3b/A2.1 : un mot que le matériel juge privilégié ne passe pas la plateforme de base ;
     * sinon [isP] est faux et le matériel retrouve exactement les équations de T-user. *)
    destruct (m_isP (Zmod.unsigned kinst)) eqn:Hpriv.
    { exfalso.
      match goal with
      | [Hs: mcomp_sat _ _ _ |- _] => exact (base_tail_priv_false kinst _ _ Hpriv Hs)
      end. }
    rewrite (ev_privIs_false _ _ _ _ Hpriv) in *.
    cbv iota in *.
