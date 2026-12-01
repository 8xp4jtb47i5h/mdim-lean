module

public import MultisetDim

@[expose] public section

/-! # Proved solution

The statements of `Challenge.lean`, proved from the explicit graphs in `MultisetDim/Graph*.lean`
and the decision-tree certificates in `MultisetDim/Tree*.lean`. -/

namespace MultisetDim

/-- A connected graph on 12 vertices whose multiset dimension is 12. -/
theorem exists_mdim_eq_card_12 : ∃ G : SimpleGraph (Fin 12), G.Connected ∧ mdim G = 12 :=
  ⟨Graph12.G, Graph12.connected, Graph12.mdim_eq⟩

/-- A connected graph on 13 vertices whose multiset dimension is 13. -/
theorem exists_mdim_eq_card_13 : ∃ G : SimpleGraph (Fin 13), G.Connected ∧ mdim G = 13 :=
  ⟨Graph13.G, Graph13.connected, Graph13.mdim_eq⟩

/-- A connected graph on 14 vertices whose multiset dimension is 14. -/
theorem exists_mdim_eq_card_14 : ∃ G : SimpleGraph (Fin 14), G.Connected ∧ mdim G = 14 :=
  ⟨Graph14.G, Graph14.connected, Graph14.mdim_eq⟩

/-- A connected graph on 15 vertices whose multiset dimension is 15. -/
theorem exists_mdim_eq_card_15 : ∃ G : SimpleGraph (Fin 15), G.Connected ∧ mdim G = 15 :=
  ⟨Graph15.G, Graph15.connected, Graph15.mdim_eq⟩

/-- A connected graph on 16 vertices whose multiset dimension is 16. -/
theorem exists_mdim_eq_card_16 : ∃ G : SimpleGraph (Fin 16), G.Connected ∧ mdim G = 16 :=
  ⟨Graph16.G, Graph16.connected, Graph16.mdim_eq⟩

/-- A connected graph on 17 vertices whose multiset dimension is 17. -/
theorem exists_mdim_eq_card_17 : ∃ G : SimpleGraph (Fin 17), G.Connected ∧ mdim G = 17 :=
  ⟨Graph17.G, Graph17.connected, Graph17.mdim_eq⟩

/-- A connected graph on 18 vertices whose multiset dimension is 18. -/
theorem exists_mdim_eq_card_18 : ∃ G : SimpleGraph (Fin 18), G.Connected ∧ mdim G = 18 :=
  ⟨Graph18.G, Graph18.connected, Graph18.mdim_eq⟩

/-- A connected graph on 19 vertices whose multiset dimension is 19. -/
theorem exists_mdim_eq_card_19 : ∃ G : SimpleGraph (Fin 19), G.Connected ∧ mdim G = 19 :=
  ⟨Graph19.G, Graph19.connected, Graph19.mdim_eq⟩

/-- A connected graph on 20 vertices whose multiset dimension is 20. -/
theorem exists_mdim_eq_card_20 : ∃ G : SimpleGraph (Fin 20), G.Connected ∧ mdim G = 20 :=
  ⟨Graph20.G, Graph20.connected, Graph20.mdim_eq⟩

/-- A connected graph on 21 vertices whose multiset dimension is 21. -/
theorem exists_mdim_eq_card_21 : ∃ G : SimpleGraph (Fin 21), G.Connected ∧ mdim G = 21 :=
  ⟨Graph21.G, Graph21.connected, Graph21.mdim_eq⟩

/-- A connected graph on 22 vertices whose multiset dimension is 22. -/
theorem exists_mdim_eq_card_22 : ∃ G : SimpleGraph (Fin 22), G.Connected ∧ mdim G = 22 :=
  ⟨Graph22.G, Graph22.connected, Graph22.mdim_eq⟩

/-- A connected graph on 23 vertices whose multiset dimension is 23. -/
theorem exists_mdim_eq_card_23 : ∃ G : SimpleGraph (Fin 23), G.Connected ∧ mdim G = 23 :=
  ⟨Graph23.G, Graph23.connected, Graph23.mdim_eq⟩

/-- A connected graph on 24 vertices whose multiset dimension is 24. -/
theorem exists_mdim_eq_card_24 : ∃ G : SimpleGraph (Fin 24), G.Connected ∧ mdim G = 24 :=
  ⟨Graph24.G, Graph24.connected, Graph24.mdim_eq⟩

end MultisetDim
