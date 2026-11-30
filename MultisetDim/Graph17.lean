module

public import MultisetDim.Bridge

@[expose] public section

/-!
# The graph `PEgSfcoP]qqgbrbve?sMaGCc` on 17 vertices

Edges: 0-3, 0-4, 0-6, 0-7, 0-10, 0-11, 0-12, 0-13, 0-15, 1-3, 1-7, 1-9, 1-10, 2-4, 2-7, 2-8, 2-14, 2-16, 3-5, 3-6, 3-7, 3-8, 3-10, 3-11, 3-14, 4-10, 4-12, 4-13, 5-9, 5-11, 5-12, 5-13, 5-15, 6-7, 6-12, 6-13, 6-15, 7-9, 7-10, 7-11, 7-12, 7-13, 7-15, 8-9, 9-10, 9-13, 9-15, 9-16, 10-12, 10-13, 11-12, 11-13, 11-14, 12-13, 12-14, 12-16, 13-15, 15-16.
-/

namespace MultisetDim.Graph17

/-- Adjacency rows as bit masks. -/
def rows : List ℕ := [48344, 1672, 82320, 19939, 13317, 47624, 45193, 48719, 524, 107938, 12955, 28841, 93425, 40689, 6156, 74465, 37380]

def adjB (i j : Fin 17) : Bool := (rows.getD i.val 0).testBit j.val

theorem adjB_symm : ∀ i j : Fin 17, adjB i j = adjB j i := by decide

theorem adjB_irrefl : ∀ i : Fin 17, adjB i i = false := by decide

/-- The graph. -/
def G : SimpleGraph (Fin 17) where
  Adj i j := adjB i j = true
  symm := ⟨fun i j (h : adjB i j = true) => (adjB_symm j i).trans h⟩
  loopless := ⟨fun i (h : adjB i i = true) => by rw [adjB_irrefl] at h; exact Bool.false_ne_true h⟩

theorem G_adj (i j : Fin 17) : G.Adj i j ↔ adjB i j = true := Iff.rfl

instance : DecidableRel G.Adj := fun i j => decidable_of_iff _ (G_adj i j).symm

/-- The distance table, computed by breadth-first search outside Lean. -/
def distTable : List (List ℕ) := [[0, 2, 2, 1, 1, 2, 1, 1, 2, 2, 1, 1, 1, 1, 2, 1, 2], [2, 0, 2, 1, 2, 2, 2, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2], [2, 2, 0, 2, 1, 3, 2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1], [1, 1, 2, 0, 2, 1, 1, 1, 1, 2, 1, 1, 2, 2, 1, 2, 3], [1, 2, 1, 2, 0, 2, 2, 2, 2, 2, 1, 2, 1, 1, 2, 2, 2], [2, 2, 3, 1, 2, 0, 2, 2, 2, 1, 2, 1, 1, 1, 2, 1, 2], [1, 2, 2, 1, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 2, 1, 2], [1, 1, 1, 1, 2, 2, 1, 0, 2, 1, 1, 1, 1, 1, 2, 1, 2], [2, 2, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 3, 2, 2, 2, 2], [2, 1, 2, 2, 2, 1, 2, 1, 1, 0, 1, 2, 2, 1, 3, 1, 1], [1, 1, 2, 1, 1, 2, 2, 1, 2, 1, 0, 2, 1, 1, 2, 2, 2], [1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 2, 0, 1, 1, 1, 2, 2], [1, 2, 2, 2, 1, 1, 1, 1, 3, 2, 1, 1, 0, 1, 1, 2, 1], [1, 2, 2, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 2, 1, 2], [2, 2, 1, 1, 2, 2, 2, 2, 2, 3, 2, 1, 1, 2, 0, 3, 2], [1, 2, 2, 2, 2, 1, 1, 1, 2, 1, 2, 2, 2, 1, 3, 0, 1], [2, 2, 1, 3, 2, 2, 2, 2, 2, 1, 2, 2, 1, 2, 2, 1, 0]]

def D (u v : Fin 17) : ℕ := (distTable.getD u.val []).getD v.val 0

theorem D_self : ∀ s : Fin 17, D s s = 0 := by decide

theorem D_step : ∀ s v : Fin 17, v ≠ s → ∃ w, G.Adj v w ∧ D s w + 1 = D s v := by decide

theorem D_lip : ∀ s u w : Fin 17, G.Adj u w → D s w ≤ D s u + 1 := by decide

theorem D_le : ∀ u v : Fin 17, D u v ≤ 3 := by decide

theorem dist_eq (s v : Fin 17) : G.dist s v = D s v :=
  (dist_eq_of_potential s (D s) (D_self s) (D_step s) (D_lip s) v).2

theorem connected : G.Connected := by
  have : Nonempty (Fin 17) := ⟨0⟩
  exact ⟨fun u v => (dist_eq_of_potential u (D u) (D_self u) (D_step u) (D_lip u) v).1⟩

end MultisetDim.Graph17
