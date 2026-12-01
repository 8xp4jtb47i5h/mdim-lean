module

public import Mathlib

@[expose] public section

/-!
# Graphs whose multiset dimension equals their order, on every order from 12 to 24

J. Allikvere, *The Multiset Dimension of Graphs: Extremal Values and King Grids*, arXiv:2607.28813.
For a set `W` of vertices (landmarks), the multiset representation of a vertex `v` is the multiset
of distances from `v` to the vertices of `W`; `W` is *m-resolving* if distinct vertices have
distinct representations, and the multiset dimension `mdim G` is the least size of an
m-resolving set (`⊤` if there is none). The paper shows by an exhaustive search that the connected
graphs with `mdim G = n(G)` on at most 11 vertices are exactly eight graphs on 11 vertices, notes
that none is known on 12 or more vertices, and asks (Problem `prob:all-n`) whether such graphs
exist for infinitely many `n`, or for every `n ≥ 11`.

Here are connected graphs with `mdim G = n(G)` on every order from 12 to 24.
-/

namespace MultisetDim

variable {V : Type*} [Fintype V]

/-- The multiset of distances from `v` to the vertices of `W`. -/
noncomputable def mrep (G : SimpleGraph V) (W : Finset V) (v : V) : Multiset ℕ :=
  W.val.map (fun w => G.dist v w)

/-- `W` is m-resolving: distinct vertices have distinct multiset representations. -/
def IsMResolving (G : SimpleGraph V) (W : Finset V) : Prop :=
  Function.Injective (mrep G W)

/-- The multiset dimension: the least size of an m-resolving set, or `⊤` if there is none. -/
noncomputable def mdim (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (W : Finset V) (_ : IsMResolving G W), (W.card : ℕ∞)

/-- A connected graph on 12 vertices whose multiset dimension is 12. -/
theorem exists_mdim_eq_card_12 : ∃ G : SimpleGraph (Fin 12), G.Connected ∧ mdim G = 12 := by
  sorry

/-- A connected graph on 13 vertices whose multiset dimension is 13. -/
theorem exists_mdim_eq_card_13 : ∃ G : SimpleGraph (Fin 13), G.Connected ∧ mdim G = 13 := by
  sorry

/-- A connected graph on 14 vertices whose multiset dimension is 14. -/
theorem exists_mdim_eq_card_14 : ∃ G : SimpleGraph (Fin 14), G.Connected ∧ mdim G = 14 := by
  sorry

/-- A connected graph on 15 vertices whose multiset dimension is 15. -/
theorem exists_mdim_eq_card_15 : ∃ G : SimpleGraph (Fin 15), G.Connected ∧ mdim G = 15 := by
  sorry

/-- A connected graph on 16 vertices whose multiset dimension is 16. -/
theorem exists_mdim_eq_card_16 : ∃ G : SimpleGraph (Fin 16), G.Connected ∧ mdim G = 16 := by
  sorry

/-- A connected graph on 17 vertices whose multiset dimension is 17. -/
theorem exists_mdim_eq_card_17 : ∃ G : SimpleGraph (Fin 17), G.Connected ∧ mdim G = 17 := by
  sorry

/-- A connected graph on 18 vertices whose multiset dimension is 18. -/
theorem exists_mdim_eq_card_18 : ∃ G : SimpleGraph (Fin 18), G.Connected ∧ mdim G = 18 := by
  sorry

/-- A connected graph on 19 vertices whose multiset dimension is 19. -/
theorem exists_mdim_eq_card_19 : ∃ G : SimpleGraph (Fin 19), G.Connected ∧ mdim G = 19 := by
  sorry

/-- A connected graph on 20 vertices whose multiset dimension is 20. -/
theorem exists_mdim_eq_card_20 : ∃ G : SimpleGraph (Fin 20), G.Connected ∧ mdim G = 20 := by
  sorry

/-- A connected graph on 21 vertices whose multiset dimension is 21. -/
theorem exists_mdim_eq_card_21 : ∃ G : SimpleGraph (Fin 21), G.Connected ∧ mdim G = 21 := by
  sorry

/-- A connected graph on 22 vertices whose multiset dimension is 22. -/
theorem exists_mdim_eq_card_22 : ∃ G : SimpleGraph (Fin 22), G.Connected ∧ mdim G = 22 := by
  sorry

/-- A connected graph on 23 vertices whose multiset dimension is 23. -/
theorem exists_mdim_eq_card_23 : ∃ G : SimpleGraph (Fin 23), G.Connected ∧ mdim G = 23 := by
  sorry

/-- A connected graph on 24 vertices whose multiset dimension is 24. -/
theorem exists_mdim_eq_card_24 : ∃ G : SimpleGraph (Fin 24), G.Connected ∧ mdim G = 24 := by
  sorry

end MultisetDim
