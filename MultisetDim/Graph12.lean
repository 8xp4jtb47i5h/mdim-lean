module

public import MultisetDim.Bridge

@[expose] public section

/-!
# The graph `KeeP^oQ^?EQG` on 12 vertices

Edges: 0-1, 0-3, 0-4, 0-5, 0-7, 0-11, 1-3, 1-7, 1-9, 2-6, 2-7, 2-9, 3-4, 3-5, 3-7, 3-8, 3-9, 3-11, 4-6, 4-7, 4-9, 5-6, 5-9, 6-8, 6-10, 7-10, 7-11.
-/

namespace MultisetDim.Graph12

/-- Adjacency rows as bit masks. -/
def rows : List ℕ := [2234, 649, 704, 2995, 713, 585, 1332, 3103, 72, 62, 192, 137]

def adjB (i j : Fin 12) : Bool := (rows.getD i.val 0).testBit j.val

theorem adjB_symm : ∀ i j : Fin 12, adjB i j = adjB j i := by decide

theorem adjB_irrefl : ∀ i : Fin 12, adjB i i = false := by decide

/-- The graph. -/
def G : SimpleGraph (Fin 12) where
  Adj i j := adjB i j = true
  symm := ⟨fun i j (h : adjB i j = true) => (adjB_symm j i).trans h⟩
  loopless := ⟨fun i (h : adjB i i = true) => by rw [adjB_irrefl] at h; exact Bool.false_ne_true h⟩

theorem G_adj (i j : Fin 12) : G.Adj i j ↔ adjB i j = true := Iff.rfl

instance : DecidableRel G.Adj := fun i j => decidable_of_iff _ (G_adj i j).symm

/-- The distance table, computed by breadth-first search outside Lean. -/
def distTable : List (List ℕ) := [[0, 1, 2, 1, 1, 1, 2, 1, 2, 2, 2, 1], [1, 0, 2, 1, 2, 2, 3, 1, 2, 1, 2, 2], [2, 2, 0, 2, 2, 2, 1, 1, 2, 1, 2, 2], [1, 1, 2, 0, 1, 1, 2, 1, 1, 1, 2, 1], [1, 2, 2, 1, 0, 2, 1, 1, 2, 1, 2, 2], [1, 2, 2, 1, 2, 0, 1, 2, 2, 1, 2, 2], [2, 3, 1, 2, 1, 1, 0, 2, 1, 2, 1, 3], [1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1], [2, 2, 2, 1, 2, 2, 1, 2, 0, 2, 2, 2], [2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 3, 2], [2, 2, 2, 2, 2, 2, 1, 1, 2, 3, 0, 2], [1, 2, 2, 1, 2, 2, 3, 1, 2, 2, 2, 0]]

def D (u v : Fin 12) : ℕ := (distTable.getD u.val []).getD v.val 0

theorem D_self : ∀ s : Fin 12, D s s = 0 := by decide

theorem D_step : ∀ s v : Fin 12, v ≠ s → ∃ w, G.Adj v w ∧ D s w + 1 = D s v := by decide

theorem D_lip : ∀ s u w : Fin 12, G.Adj u w → D s w ≤ D s u + 1 := by decide

theorem D_le : ∀ u v : Fin 12, D u v ≤ 3 := by decide

theorem dist_eq (s v : Fin 12) : G.dist s v = D s v :=
  (dist_eq_of_potential s (D s) (D_self s) (D_step s) (D_lip s) v).2

theorem connected : G.Connected := by
  have : Nonempty (Fin 12) := ⟨0⟩
  exact ⟨fun u v => (dist_eq_of_potential u (D u) (D_self u) (D_step u) (D_lip u) v).1⟩

end MultisetDim.Graph12
