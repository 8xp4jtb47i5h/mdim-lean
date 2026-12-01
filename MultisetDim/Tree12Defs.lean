module

public import MultisetDim.Graph12
public import MultisetDim.Tree

@[expose] public section

/-! # Distance masks for the decision-tree certificate of the graph on 12 vertices -/

namespace MultisetDim.Graph12

theorem D_lt (x y : Fin 12) : D x y < 4 := by have := D_le x y; omega

/-- Bits `(u * 4 + d) * 12` to `(u * 4 + d) * 12 + 11` of `masks` are the set of `w` with `D u w = d`. -/
def masks : ℕ := 3891751825070622288526502767483032285465973843458964626209423641085632206218931935754736109741675889519831167233169842443803938557450905544911044786671305549672115159670785

theorem masks_spec : ∀ u w : Fin 12, ∀ d, d < 4 → (Tree.mk (n := 12) 4 masks u d).testBit w = decide (D u w = d) := by
  decide +kernel

end MultisetDim.Graph12
