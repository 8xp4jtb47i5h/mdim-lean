module

public import MultisetDim.Bridge

@[expose] public section

/-!
# The graph `OQPwKtmbAu@?XGR@rvz\F` on 16 vertices

Edges: 0-2, 0-7, 0-9, 0-14, 1-3, 1-4, 1-5, 1-8, 1-10, 1-12, 1-13, 1-15, 2-5, 2-8, 2-12, 2-15, 3-5, 3-7, 3-10, 3-14, 4-5, 4-7, 4-8, 4-9, 4-10, 4-11, 4-13, 4-14, 4-15, 5-6, 5-8, 5-9, 5-12, 5-13, 5-14, 5-15, 6-7, 6-8, 6-10, 6-14, 6-15, 7-10, 8-12, 8-14, 8-15, 9-14, 10-14, 11-13, 11-14, 12-13, 12-14, 12-15, 13-14, 13-15, 14-15.
-/

namespace MultisetDim.Graph16

/-- Adjacency rows as bit masks. -/
def rows : List ℕ := [17028, 46392, 37153, 17570, 61346, 62302, 50592, 1113, 53366, 16433, 16602, 24592, 57638, 55346, 49017, 29046]

def adjB (i j : Fin 16) : Bool := (rows.getD i.val 0).testBit j.val

theorem adjB_symm : ∀ i j : Fin 16, adjB i j = adjB j i := by decide

theorem adjB_irrefl : ∀ i : Fin 16, adjB i i = false := by decide

/-- The graph. -/
def G : SimpleGraph (Fin 16) where
  Adj i j := adjB i j = true
  symm := ⟨fun i j (h : adjB i j = true) => (adjB_symm j i).trans h⟩
  loopless := ⟨fun i (h : adjB i i = true) => by rw [adjB_irrefl] at h; exact Bool.false_ne_true h⟩

theorem G_adj (i j : Fin 16) : G.Adj i j ↔ adjB i j = true := Iff.rfl

instance : DecidableRel G.Adj := fun i j => decidable_of_iff _ (G_adj i j).symm

/-- The distance table, computed by breadth-first search outside Lean. -/
def distTable : List (List ℕ) := [[0, 3, 1, 2, 2, 2, 2, 1, 2, 1, 2, 2, 2, 2, 1, 2], [3, 0, 2, 1, 1, 1, 2, 2, 1, 2, 1, 2, 1, 1, 2, 1], [1, 2, 0, 2, 2, 1, 2, 2, 1, 2, 3, 3, 1, 2, 2, 1], [2, 1, 2, 0, 2, 1, 2, 1, 2, 2, 1, 2, 2, 2, 1, 2], [2, 1, 2, 2, 0, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1], [2, 1, 1, 1, 1, 0, 1, 2, 1, 1, 2, 2, 1, 1, 1, 1], [2, 2, 2, 2, 2, 1, 0, 1, 1, 2, 1, 2, 2, 2, 1, 1], [1, 2, 2, 1, 1, 2, 1, 0, 2, 2, 1, 2, 3, 2, 2, 2], [2, 1, 1, 2, 1, 1, 1, 2, 0, 2, 2, 2, 1, 2, 1, 1], [1, 2, 2, 2, 1, 1, 2, 2, 2, 0, 2, 2, 2, 2, 1, 2], [2, 1, 3, 1, 1, 2, 1, 1, 2, 2, 0, 2, 2, 2, 1, 2], [2, 2, 3, 2, 1, 2, 2, 2, 2, 2, 2, 0, 2, 1, 1, 2], [2, 1, 1, 2, 2, 1, 2, 3, 1, 2, 2, 2, 0, 1, 1, 1], [2, 1, 2, 2, 1, 1, 2, 2, 2, 2, 2, 1, 1, 0, 1, 1], [1, 2, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 0, 1], [2, 1, 1, 2, 1, 1, 1, 2, 1, 2, 2, 2, 1, 1, 1, 0]]

def D (u v : Fin 16) : ℕ := (distTable.getD u.val []).getD v.val 0

theorem D_self : ∀ s : Fin 16, D s s = 0 := by decide

theorem D_step : ∀ s v : Fin 16, v ≠ s → ∃ w, G.Adj v w ∧ D s w + 1 = D s v := by decide

theorem D_lip : ∀ s u w : Fin 16, G.Adj u w → D s w ≤ D s u + 1 := by decide

theorem D_le : ∀ u v : Fin 16, D u v ≤ 3 := by decide

theorem dist_eq (s v : Fin 16) : G.dist s v = D s v :=
  (dist_eq_of_potential s (D s) (D_self s) (D_step s) (D_lip s) v).2

theorem connected : G.Connected := by
  have : Nonempty (Fin 16) := ⟨0⟩
  exact ⟨fun u v => (dist_eq_of_potential u (D u) (D_self u) (D_step u) (D_lip u) v).1⟩

end MultisetDim.Graph16
