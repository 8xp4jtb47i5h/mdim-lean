module

public import MultisetDim.Bridge

@[expose] public section

/-!
# The graph `SAu_^tW]oHAAOK_C\MaoPSKa?E_^~oR`s` on 20 vertices

Edges: 0-4, 0-5, 0-7, 0-13, 0-14, 0-17, 1-3, 1-4, 1-7, 1-8, 1-9, 1-12, 1-14, 1-15, 1-16, 2-5, 2-7, 2-9, 2-14, 3-4, 3-7, 3-8, 3-9, 3-11, 3-15, 3-16, 4-6, 4-7, 4-8, 4-9, 4-14, 4-15, 4-18, 4-19, 5-6, 5-10, 5-18, 6-7, 6-9, 6-18, 7-9, 7-14, 7-18, 7-19, 8-10, 8-12, 8-14, 8-16, 8-18, 8-19, 9-11, 9-12, 9-13, 9-14, 9-16, 9-18, 9-19, 10-15, 10-18, 11-14, 11-17, 11-18, 12-16, 12-17, 12-18, 13-18, 14-15, 14-17, 14-18, 14-19, 15-18, 15-19, 16-18, 16-19, 18-19.
-/

namespace MultisetDim.Graph20

/-- Adjacency rows as bit masks. -/
def rows : List ℕ := [155824, 119704, 17056, 101266, 836555, 263237, 262832, 803423, 873498, 882910, 295200, 410120, 459522, 262657, 953239, 803866, 791306, 22529, 655344, 377744]

def adjB (i j : Fin 20) : Bool := (rows.getD i.val 0).testBit j.val

theorem adjB_symm : ∀ i j : Fin 20, adjB i j = adjB j i := by decide

theorem adjB_irrefl : ∀ i : Fin 20, adjB i i = false := by decide

/-- The graph. -/
def G : SimpleGraph (Fin 20) where
  Adj i j := adjB i j = true
  symm := ⟨fun i j (h : adjB i j = true) => (adjB_symm j i).trans h⟩
  loopless := ⟨fun i (h : adjB i i = true) => by rw [adjB_irrefl] at h; exact Bool.false_ne_true h⟩

theorem G_adj (i j : Fin 20) : G.Adj i j ↔ adjB i j = true := Iff.rfl

instance : DecidableRel G.Adj := fun i j => decidable_of_iff _ (G_adj i j).symm

/-- The distance table, computed by breadth-first search outside Lean. -/
def distTable : List (List ℕ) := [[0, 2, 2, 2, 1, 1, 2, 1, 2, 2, 2, 2, 2, 1, 1, 2, 3, 1, 2, 2], [2, 0, 2, 1, 1, 3, 2, 1, 1, 1, 2, 2, 1, 2, 1, 1, 1, 2, 2, 2], [2, 2, 0, 2, 2, 1, 2, 1, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2], [2, 1, 2, 0, 1, 3, 2, 1, 1, 1, 2, 1, 2, 2, 2, 1, 1, 2, 2, 2], [1, 1, 2, 1, 0, 2, 1, 1, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2, 1, 1], [1, 3, 1, 3, 2, 0, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 1, 2], [2, 2, 2, 2, 1, 1, 0, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 3, 1, 2], [1, 1, 1, 1, 1, 2, 1, 0, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 1, 1], [2, 1, 2, 1, 1, 2, 2, 2, 0, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1], [2, 1, 1, 1, 1, 2, 1, 1, 2, 0, 2, 1, 1, 1, 1, 2, 1, 2, 1, 1], [2, 2, 2, 2, 2, 1, 2, 2, 1, 2, 0, 2, 2, 2, 2, 1, 2, 3, 1, 2], [2, 2, 2, 1, 2, 2, 2, 2, 2, 1, 2, 0, 2, 2, 1, 2, 2, 1, 1, 2], [2, 1, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2], [1, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 0, 2, 2, 2, 2, 1, 2], [1, 1, 1, 2, 1, 2, 2, 1, 1, 1, 2, 1, 2, 2, 0, 1, 2, 1, 1, 1], [2, 1, 2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 2, 2, 1, 0, 2, 2, 1, 1], [3, 1, 2, 1, 2, 2, 2, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0, 2, 1, 1], [1, 2, 2, 2, 2, 2, 3, 2, 2, 2, 3, 1, 1, 2, 1, 2, 2, 0, 2, 2], [2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0, 1], [2, 2, 2, 2, 1, 2, 2, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2, 1, 0]]

def D (u v : Fin 20) : ℕ := (distTable.getD u.val []).getD v.val 0

theorem D_self : ∀ s : Fin 20, D s s = 0 := by decide

theorem D_step : ∀ s v : Fin 20, v ≠ s → ∃ w, G.Adj v w ∧ D s w + 1 = D s v := by decide

theorem D_lip : ∀ s u w : Fin 20, G.Adj u w → D s w ≤ D s u + 1 := by decide

theorem D_le : ∀ u v : Fin 20, D u v ≤ 3 := by decide

theorem dist_eq (s v : Fin 20) : G.dist s v = D s v :=
  (dist_eq_of_potential s (D s) (D_self s) (D_step s) (D_lip s) v).2

theorem connected : G.Connected := by
  have : Nonempty (Fin 20) := ⟨0⟩
  exact ⟨fun u v => (dist_eq_of_potential u (D u) (D_self u) (D_step u) (D_lip u) v).1⟩

end MultisetDim.Graph20
