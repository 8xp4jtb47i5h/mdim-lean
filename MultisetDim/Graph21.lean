module

public import MultisetDim.Bridge

@[expose] public section

/-!
# The graph `T??ODSOSOGC?GA?J_DoG]Ac[WU{Dny\R~fml` on 21 vertices

Edges: 0-7, 0-18, 0-20, 1-9, 1-19, 1-20, 2-7, 2-11, 2-12, 2-20, 3-5, 3-8, 3-9, 3-17, 4-7, 4-16, 4-17, 4-19, 5-10, 5-15, 5-19, 5-20, 6-7, 6-16, 6-18, 6-19, 6-20, 7-9, 7-20, 8-13, 8-14, 8-18, 8-19, 8-20, 9-16, 9-17, 9-18, 10-12, 10-13, 10-14, 10-15, 10-19, 10-20, 11-13, 11-14, 11-15, 11-17, 11-18, 11-20, 12-13, 12-14, 12-15, 12-17, 12-18, 12-20, 13-15, 13-16, 13-18, 13-19, 14-16, 14-17, 14-18, 14-19, 14-20, 15-16, 15-17, 15-18, 15-19, 16-17, 16-18, 16-19, 16-20, 17-18, 17-19, 17-20, 18-19, 19-20.
-/

namespace MultisetDim.Graph21

/-- Adjacency rows as bit masks. -/
def rows : List ℕ := [1310848, 1573376, 1054848, 131872, 721024, 1606664, 1900672, 1049173, 1859592, 458890, 1634336, 1499140, 1500164, 892160, 2039040, 998432, 2024016, 1956376, 785217, 1566066, 744935]

def adjB (i j : Fin 21) : Bool := (rows.getD i.val 0).testBit j.val

theorem adjB_symm : ∀ i j : Fin 21, adjB i j = adjB j i := by decide

theorem adjB_irrefl : ∀ i : Fin 21, adjB i i = false := by decide

/-- The graph. -/
def G : SimpleGraph (Fin 21) where
  Adj i j := adjB i j = true
  symm := ⟨fun i j (h : adjB i j = true) => (adjB_symm j i).trans h⟩
  loopless := ⟨fun i (h : adjB i i = true) => by rw [adjB_irrefl] at h; exact Bool.false_ne_true h⟩

theorem G_adj (i j : Fin 21) : G.Adj i j ↔ adjB i j = true := Iff.rfl

instance : DecidableRel G.Adj := fun i j => decidable_of_iff _ (G_adj i j).symm

/-- The distance table, computed by breadth-first search outside Lean. -/
def distTable : List (List ℕ) := [[0, 2, 2, 3, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1], [2, 0, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], [2, 2, 0, 3, 2, 2, 2, 1, 2, 2, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1], [3, 2, 3, 0, 2, 1, 3, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2], [2, 2, 2, 2, 0, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 1, 2], [2, 2, 2, 1, 2, 0, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 1, 1], [2, 2, 2, 3, 2, 2, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1, 1, 1], [1, 2, 1, 2, 1, 2, 1, 0, 2, 1, 2, 2, 2, 3, 2, 3, 2, 2, 2, 2, 1], [2, 2, 2, 1, 2, 2, 2, 2, 0, 2, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1, 1], [2, 1, 2, 1, 2, 2, 2, 1, 2, 0, 3, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2], [2, 2, 2, 2, 2, 1, 2, 2, 2, 3, 0, 2, 1, 1, 1, 1, 2, 2, 2, 1, 1], [2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 1, 1, 1, 2, 1, 1, 2, 1], [2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 1, 2, 0, 1, 1, 1, 2, 1, 1, 2, 1], [2, 2, 2, 2, 2, 2, 2, 3, 1, 2, 1, 1, 1, 0, 2, 1, 1, 2, 1, 1, 2], [2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1, 1, 1, 2, 0, 2, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2, 1, 2, 3, 2, 2, 1, 1, 1, 1, 2, 0, 1, 1, 1, 1, 2], [2, 2, 2, 2, 1, 2, 1, 2, 2, 1, 2, 2, 2, 1, 1, 1, 0, 1, 1, 1, 1], [2, 2, 2, 1, 1, 2, 2, 2, 2, 1, 2, 1, 1, 2, 1, 1, 1, 0, 1, 1, 1], [1, 2, 2, 2, 2, 2, 1, 2, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 0, 1, 2], [2, 1, 2, 2, 1, 1, 1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 1, 1, 1, 0, 1], [1, 1, 1, 2, 2, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 0]]

def D (u v : Fin 21) : ℕ := (distTable.getD u.val []).getD v.val 0

theorem D_self : ∀ s : Fin 21, D s s = 0 := by decide

theorem D_step : ∀ s v : Fin 21, v ≠ s → ∃ w, G.Adj v w ∧ D s w + 1 = D s v := by decide

theorem D_lip : ∀ s u w : Fin 21, G.Adj u w → D s w ≤ D s u + 1 := by decide

theorem D_le : ∀ u v : Fin 21, D u v ≤ 3 := by decide

theorem dist_eq (s v : Fin 21) : G.dist s v = D s v :=
  (dist_eq_of_potential s (D s) (D_self s) (D_step s) (D_lip s) v).2

theorem connected : G.Connected := by
  have : Nonempty (Fin 21) := ⟨0⟩
  exact ⟨fun u v => (dist_eq_of_potential u (D u) (D_self u) (D_step u) (D_lip u) v).1⟩

end MultisetDim.Graph21
