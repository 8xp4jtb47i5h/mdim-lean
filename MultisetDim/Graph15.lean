module

public import MultisetDim.Bridge

@[expose] public section

/-!
# The graph `Nt`EAZfUkA\}?Wq\AtO` on 15 vertices

Edges: 0-1, 0-2, 0-3, 0-4, 0-6, 0-8, 0-10, 0-11, 0-13, 1-5, 1-6, 1-7, 1-8, 1-9, 1-11, 1-13, 2-3, 2-8, 2-11, 3-9, 3-14, 4-7, 4-9, 4-11, 4-13, 5-7, 5-8, 5-11, 5-14, 6-8, 6-9, 6-11, 6-14, 7-8, 7-10, 7-11, 7-12, 7-13, 8-9, 8-11, 8-12, 8-13, 8-14, 9-11, 9-13, 10-14, 11-13, 12-14.
-/

namespace MultisetDim.Graph15

/-- Adjacency rows as bit masks. -/
def rows : List ℕ := [11614, 11233, 2313, 16901, 10881, 18818, 19203, 15666, 31463, 10586, 16513, 9207, 16768, 2963, 5480]

def adjB (i j : Fin 15) : Bool := (rows.getD i.val 0).testBit j.val

theorem adjB_symm : ∀ i j : Fin 15, adjB i j = adjB j i := by decide

theorem adjB_irrefl : ∀ i : Fin 15, adjB i i = false := by decide

/-- The graph. -/
def G : SimpleGraph (Fin 15) where
  Adj i j := adjB i j = true
  symm := ⟨fun i j (h : adjB i j = true) => (adjB_symm j i).trans h⟩
  loopless := ⟨fun i (h : adjB i i = true) => by rw [adjB_irrefl] at h; exact Bool.false_ne_true h⟩

theorem G_adj (i j : Fin 15) : G.Adj i j ↔ adjB i j = true := Iff.rfl

instance : DecidableRel G.Adj := fun i j => decidable_of_iff _ (G_adj i j).symm

/-- The distance table, computed by breadth-first search outside Lean. -/
def distTable : List (List ℕ) := [[0, 1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 2, 1, 2], [1, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2], [1, 2, 0, 1, 2, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2], [1, 2, 1, 0, 2, 2, 2, 3, 2, 1, 2, 2, 2, 2, 1], [1, 2, 2, 2, 0, 2, 2, 1, 2, 1, 2, 1, 2, 1, 3], [2, 1, 2, 2, 2, 0, 2, 1, 1, 2, 2, 1, 2, 2, 1], [1, 1, 2, 2, 2, 2, 0, 2, 1, 1, 2, 1, 2, 2, 1], [2, 1, 2, 3, 1, 1, 2, 0, 1, 2, 1, 1, 1, 1, 2], [1, 1, 1, 2, 2, 1, 1, 1, 0, 1, 2, 1, 1, 1, 1], [2, 1, 2, 1, 1, 2, 1, 2, 1, 0, 3, 1, 2, 1, 2], [1, 2, 2, 2, 2, 2, 2, 1, 2, 3, 0, 2, 2, 2, 1], [1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 0, 2, 1, 2], [2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 2, 0, 2, 1], [1, 1, 2, 2, 1, 2, 2, 1, 1, 1, 2, 1, 2, 0, 2], [2, 2, 2, 1, 3, 1, 1, 2, 1, 2, 1, 2, 1, 2, 0]]

def D (u v : Fin 15) : ℕ := (distTable.getD u.val []).getD v.val 0

theorem D_self : ∀ s : Fin 15, D s s = 0 := by decide

theorem D_step : ∀ s v : Fin 15, v ≠ s → ∃ w, G.Adj v w ∧ D s w + 1 = D s v := by decide

theorem D_lip : ∀ s u w : Fin 15, G.Adj u w → D s w ≤ D s u + 1 := by decide

theorem D_le : ∀ u v : Fin 15, D u v ≤ 3 := by decide

theorem dist_eq (s v : Fin 15) : G.dist s v = D s v :=
  (dist_eq_of_potential s (D s) (D_self s) (D_step s) (D_lip s) v).2

theorem connected : G.Connected := by
  have : Nonempty (Fin 15) := ⟨0⟩
  exact ⟨fun u v => (dist_eq_of_potential u (D u) (D_self u) (D_step u) (D_lip u) v).1⟩

end MultisetDim.Graph15
