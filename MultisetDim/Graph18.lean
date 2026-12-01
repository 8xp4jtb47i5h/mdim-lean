module

public import MultisetDim.Bridge

@[expose] public section

/-!
# The graph `QUG[d@KhMhCGoPuuGH]DZsQRDHW` on 18 vertices

Edges: 0-2, 0-3, 0-6, 0-7, 0-9, 0-10, 0-12, 0-13, 0-15, 0-16, 0-17, 1-3, 1-8, 1-10, 1-12, 1-13, 1-14, 1-15, 1-16, 1-17, 2-4, 2-7, 2-9, 2-11, 3-5, 3-6, 3-10, 3-13, 3-16, 4-5, 4-8, 4-13, 5-8, 5-9, 5-10, 5-17, 6-13, 6-15, 7-11, 7-12, 7-13, 7-14, 7-16, 7-17, 8-9, 8-10, 8-15, 9-13, 10-13, 10-14, 10-15, 10-16, 10-17, 11-12, 11-15, 12-14, 13-14, 13-15, 13-16, 13-17, 14-15, 15-17, 16-17.
-/

namespace MultisetDim.Graph18

/-- Adjacency rows as bit masks. -/
def rows : List ℕ := [243404, 259336, 2705, 74851, 8484, 132888, 40969, 227333, 34354, 8485, 254251, 36996, 18563, 247515, 46210, 159043, 140427, 107683]

def adjB (i j : Fin 18) : Bool := (rows.getD i.val 0).testBit j.val

theorem adjB_symm : ∀ i j : Fin 18, adjB i j = adjB j i := by decide

theorem adjB_irrefl : ∀ i : Fin 18, adjB i i = false := by decide

/-- The graph. -/
def G : SimpleGraph (Fin 18) where
  Adj i j := adjB i j = true
  symm := ⟨fun i j (h : adjB i j = true) => (adjB_symm j i).trans h⟩
  loopless := ⟨fun i (h : adjB i i = true) => by rw [adjB_irrefl] at h; exact Bool.false_ne_true h⟩

theorem G_adj (i j : Fin 18) : G.Adj i j ↔ adjB i j = true := Iff.rfl

instance : DecidableRel G.Adj := fun i j => decidable_of_iff _ (G_adj i j).symm

/-- The distance table, computed by breadth-first search outside Lean. -/
def distTable : List (List ℕ) := [[0, 2, 1, 1, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 1], [2, 0, 3, 1, 2, 2, 2, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1], [1, 3, 0, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2], [1, 1, 2, 0, 2, 1, 1, 2, 2, 2, 1, 3, 2, 1, 2, 2, 1, 2], [2, 2, 1, 2, 0, 1, 2, 2, 1, 2, 2, 2, 3, 1, 2, 2, 2, 2], [2, 2, 2, 1, 1, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 2, 1], [1, 2, 2, 1, 2, 2, 0, 2, 2, 2, 2, 2, 2, 1, 2, 1, 2, 2], [1, 2, 1, 2, 2, 2, 2, 0, 3, 2, 2, 1, 1, 1, 1, 2, 1, 1], [2, 1, 2, 2, 1, 1, 2, 3, 0, 1, 1, 2, 2, 2, 2, 1, 2, 2], [1, 2, 1, 2, 2, 1, 2, 2, 1, 0, 2, 2, 2, 1, 2, 2, 2, 2], [1, 1, 2, 1, 2, 1, 2, 2, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1], [2, 2, 1, 3, 2, 3, 2, 1, 2, 2, 2, 0, 1, 2, 2, 1, 2, 2], [1, 1, 2, 2, 3, 3, 2, 1, 2, 2, 2, 1, 0, 2, 1, 2, 2, 2], [1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 0, 1, 1, 1, 1], [2, 1, 2, 2, 2, 2, 2, 1, 2, 2, 1, 2, 1, 1, 0, 1, 2, 2], [1, 1, 2, 2, 2, 2, 1, 2, 1, 2, 1, 1, 2, 1, 1, 0, 2, 1], [1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 0, 1], [1, 1, 2, 2, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 1, 0]]

def D (u v : Fin 18) : ℕ := (distTable.getD u.val []).getD v.val 0

theorem D_self : ∀ s : Fin 18, D s s = 0 := by decide

theorem D_step : ∀ s v : Fin 18, v ≠ s → ∃ w, G.Adj v w ∧ D s w + 1 = D s v := by decide

theorem D_lip : ∀ s u w : Fin 18, G.Adj u w → D s w ≤ D s u + 1 := by decide

theorem D_le : ∀ u v : Fin 18, D u v ≤ 3 := by decide

theorem dist_eq (s v : Fin 18) : G.dist s v = D s v :=
  (dist_eq_of_potential s (D s) (D_self s) (D_step s) (D_lip s) v).2

theorem connected : G.Connected := by
  have : Nonempty (Fin 18) := ⟨0⟩
  exact ⟨fun u v => (dist_eq_of_potential u (D u) (D_self u) (D_step u) (D_lip u) v).1⟩

end MultisetDim.Graph18
