module

public import MultisetDim.Bridge

@[expose] public section

/-!
# The graph `MvHemyAs}Wp_TKaC?` on 14 vertices

Edges: 0-1, 0-2, 0-3, 0-6, 0-7, 0-8, 0-9, 0-10, 0-11, 0-13, 1-3, 1-5, 1-6, 1-7, 1-9, 1-10, 1-12, 2-3, 2-4, 2-5, 3-6, 3-7, 3-9, 3-12, 4-7, 4-10, 4-11, 4-13, 5-6, 5-7, 5-10, 5-11, 5-12, 6-8, 6-9, 7-9, 8-9, 8-12, 9-10, 9-12, 9-13.
-/

namespace MultisetDim.Graph14

/-- Adjacency rows as bit masks. -/
def rows : List ℕ := [12238, 5865, 57, 4807, 11396, 7366, 811, 571, 4673, 13771, 563, 49, 810, 529]

def adjB (i j : Fin 14) : Bool := (rows.getD i.val 0).testBit j.val

theorem adjB_symm : ∀ i j : Fin 14, adjB i j = adjB j i := by decide

theorem adjB_irrefl : ∀ i : Fin 14, adjB i i = false := by decide

/-- The graph. -/
def G : SimpleGraph (Fin 14) where
  Adj i j := adjB i j = true
  symm := ⟨fun i j (h : adjB i j = true) => (adjB_symm j i).trans h⟩
  loopless := ⟨fun i (h : adjB i i = true) => by rw [adjB_irrefl] at h; exact Bool.false_ne_true h⟩

theorem G_adj (i j : Fin 14) : G.Adj i j ↔ adjB i j = true := Iff.rfl

instance : DecidableRel G.Adj := fun i j => decidable_of_iff _ (G_adj i j).symm

/-- The distance table, computed by breadth-first search outside Lean. -/
def distTable : List (List ℕ) := [[0, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 2, 1], [1, 0, 2, 1, 2, 1, 1, 1, 2, 1, 1, 2, 1, 2], [1, 2, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 0, 2, 2, 1, 1, 2, 1, 2, 2, 1, 2], [2, 2, 1, 2, 0, 2, 3, 1, 3, 2, 1, 1, 3, 1], [2, 1, 1, 2, 2, 0, 1, 1, 2, 2, 1, 1, 1, 3], [1, 1, 2, 1, 3, 1, 0, 2, 1, 1, 2, 2, 2, 2], [1, 1, 2, 1, 1, 1, 2, 0, 2, 1, 2, 2, 2, 2], [1, 2, 2, 2, 3, 2, 1, 2, 0, 1, 2, 2, 1, 2], [1, 1, 2, 1, 2, 2, 1, 1, 1, 0, 1, 2, 1, 1], [1, 1, 2, 2, 1, 1, 2, 2, 2, 1, 0, 2, 2, 2], [1, 2, 2, 2, 1, 1, 2, 2, 2, 2, 2, 0, 2, 2], [2, 1, 2, 1, 3, 1, 2, 2, 1, 1, 2, 2, 0, 2], [1, 2, 2, 2, 1, 3, 2, 2, 2, 1, 2, 2, 2, 0]]

def D (u v : Fin 14) : ℕ := (distTable.getD u.val []).getD v.val 0

theorem D_self : ∀ s : Fin 14, D s s = 0 := by decide

theorem D_step : ∀ s v : Fin 14, v ≠ s → ∃ w, G.Adj v w ∧ D s w + 1 = D s v := by decide

theorem D_lip : ∀ s u w : Fin 14, G.Adj u w → D s w ≤ D s u + 1 := by decide

theorem D_le : ∀ u v : Fin 14, D u v ≤ 3 := by decide

theorem dist_eq (s v : Fin 14) : G.dist s v = D s v :=
  (dist_eq_of_potential s (D s) (D_self s) (D_step s) (D_lip s) v).2

theorem connected : G.Connected := by
  have : Nonempty (Fin 14) := ⟨0⟩
  exact ⟨fun u v => (dist_eq_of_potential u (D u) (D_self u) (D_step u) (D_lip u) v).1⟩

end MultisetDim.Graph14
