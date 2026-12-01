module

public import MultisetDim.Graph14
public import MultisetDim.Tree

@[expose] public section

/-! # Distance masks for the decision-tree certificate of the graph on 14 vertices -/

namespace MultisetDim.Graph14

theorem D_lt (x y : Fin 14) : D x y < 4 := by have := D_le x y; omega

/-- Bits `(u * 4 + d) * 14` to `(u * 4 + d) * 14 + 13` of `masks` are the set of `w` with `D u w = d`. -/
def masks : ℕ := 201614347850309353439426477410817028410954440682164932030726891958272477711134169185359743681846272169719241363094733338774765775899776643130172537524249709743242257537122202463675520954570306316550247083366932824906634277632750092289

theorem masks_spec : ∀ u w : Fin 14, ∀ d, d < 4 → (Tree.mk (n := 14) 4 masks u d).testBit w = decide (D u w = d) := by
  decide +kernel

end MultisetDim.Graph14
