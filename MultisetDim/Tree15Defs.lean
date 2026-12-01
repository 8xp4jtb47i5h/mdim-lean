module

public import MultisetDim.Graph15
public import MultisetDim.Tree

@[expose] public section

/-! # Distance masks for the decision-tree certificate of the graph on 15 vertices -/

namespace MultisetDim.Graph15

theorem D_lt (x y : Fin 15) : D x y < 4 := by have := D_le x y; omega

/-- Bits `(u * 4 + d) * 15` to `(u * 4 + d) * 15 + 14` of `masks` are the set of `w` with `D u w = d`. -/
def masks : ℕ := 4213007003942554275499732395971498635989052143642502894814735214142000636592713015972775799256762833879164090052822642987858860286421663400288286713244779687685184056741646436377790236404957128553475365456309318388648146538807359703521218152442270424536850518728704001

theorem masks_spec : ∀ u w : Fin 15, ∀ d, d < 4 → (Tree.mk (n := 15) 4 masks u d).testBit w = decide (D u w = d) := by
  decide +kernel

end MultisetDim.Graph15
