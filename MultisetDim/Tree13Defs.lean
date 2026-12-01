module

public import MultisetDim.Graph13
public import MultisetDim.Tree

@[expose] public section

/-! # Distance masks for the decision-tree certificate of the graph on 13 vertices -/

namespace MultisetDim.Graph13

theorem D_lt (x y : Fin 13) : D x y < 4 := by have := D_le x y; omega

/-- Bits `(u * 4 + d) * 13` to `(u * 4 + d) * 13 + 12` of `masks` are the set of `w` with `D u w = d`. -/
def masks : ℕ := 9815020176302078547659943904867978071801625290091575860341791518268353495104230221204706274248863236722963529355105381066296425880711831807983135496044965942833676681224135078972057501203033825055424513

theorem masks_spec : ∀ u w : Fin 13, ∀ d, d < 4 → (Tree.mk (n := 13) 4 masks u d).testBit w = decide (D u w = d) := by
  decide +kernel

end MultisetDim.Graph13
