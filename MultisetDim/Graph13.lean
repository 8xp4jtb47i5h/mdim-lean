module

public import MultisetDim.Bridge

@[expose] public section

/-!
# The graph `LlJOpmcTYRNGQO` on 13 vertices

Edges: 0-1, 0-3, 0-5, 0-8, 1-2, 1-5, 1-9, 1-10, 1-11, 1-12, 2-3, 2-4, 2-7, 2-8, 2-11, 3-5, 3-6, 3-7, 3-9, 3-11, 4-6, 4-10, 4-11, 4-12, 5-7, 5-8, 5-9, 6-7, 7-9, 7-10, 7-11, 7-12, 8-9, 8-10.
-/

namespace MultisetDim.Graph13

/-- Adjacency rows as bit masks. -/
def rows : List ℕ := [298, 7717, 2458, 2789, 7236, 907, 152, 7788, 1573, 426, 402, 158, 146]

def adjB (i j : Fin 13) : Bool := (rows.getD i.val 0).testBit j.val

theorem adjB_symm : ∀ i j : Fin 13, adjB i j = adjB j i := by decide

theorem adjB_irrefl : ∀ i : Fin 13, adjB i i = false := by decide

/-- The graph. -/
def G : SimpleGraph (Fin 13) where
  Adj i j := adjB i j = true
  symm := ⟨fun i j (h : adjB i j = true) => (adjB_symm j i).trans h⟩
  loopless := ⟨fun i (h : adjB i i = true) => by rw [adjB_irrefl] at h; exact Bool.false_ne_true h⟩

theorem G_adj (i j : Fin 13) : G.Adj i j ↔ adjB i j = true := Iff.rfl

instance : DecidableRel G.Adj := fun i j => decidable_of_iff _ (G_adj i j).symm

/-- The distance table, computed by breadth-first search outside Lean. -/
def distTable : List (List ℕ) := [[0, 1, 2, 1, 3, 1, 2, 2, 1, 2, 2, 2, 2], [1, 0, 1, 2, 2, 1, 3, 2, 2, 1, 1, 1, 1], [2, 1, 0, 1, 1, 2, 2, 1, 1, 2, 2, 1, 2], [1, 2, 1, 0, 2, 1, 1, 1, 2, 1, 2, 1, 2], [3, 2, 1, 2, 0, 3, 1, 2, 2, 3, 1, 1, 1], [1, 1, 2, 1, 3, 0, 2, 1, 1, 1, 2, 2, 2], [2, 3, 2, 1, 1, 2, 0, 1, 3, 2, 2, 2, 2], [2, 2, 1, 1, 2, 1, 1, 0, 2, 1, 1, 1, 1], [1, 2, 1, 2, 2, 1, 3, 2, 0, 1, 1, 2, 3], [2, 1, 2, 1, 3, 1, 2, 1, 1, 0, 2, 2, 2], [2, 1, 2, 2, 1, 2, 2, 1, 1, 2, 0, 2, 2], [2, 1, 1, 1, 1, 2, 2, 1, 2, 2, 2, 0, 2], [2, 1, 2, 2, 1, 2, 2, 1, 3, 2, 2, 2, 0]]

def D (u v : Fin 13) : ℕ := (distTable.getD u.val []).getD v.val 0

theorem D_self : ∀ s : Fin 13, D s s = 0 := by decide

theorem D_step : ∀ s v : Fin 13, v ≠ s → ∃ w, G.Adj v w ∧ D s w + 1 = D s v := by decide

theorem D_lip : ∀ s u w : Fin 13, G.Adj u w → D s w ≤ D s u + 1 := by decide

theorem D_le : ∀ u v : Fin 13, D u v ≤ 3 := by decide

theorem dist_eq (s v : Fin 13) : G.dist s v = D s v :=
  (dist_eq_of_potential s (D s) (D_self s) (D_step s) (D_lip s) v).2

theorem connected : G.Connected := by
  have : Nonempty (Fin 13) := ⟨0⟩
  exact ⟨fun u v => (dist_eq_of_potential u (D u) (D_self u) (D_step u) (D_lip u) v).1⟩

end MultisetDim.Graph13
