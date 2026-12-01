module

public import MultisetDim.Graph17
public import MultisetDim.Tree

@[expose] public section

/-! # Distance masks for the decision-tree certificate of the graph on 17 vertices -/

namespace MultisetDim.Graph17

theorem D_lt (x y : Fin 17) : D x y < 4 := by have := D_le x y; omega

/-- Bits `(u * 4 + d) * 17` to `(u * 4 + d) * 17 + 16` of `masks` are the set of `w` with `D u w = d`. -/
def masks : ℕ := 61342184823800318366071230524885309525065201751235025817613565786130413270672997360958142639495675308255212143307270089350765401859683338260916408073275726536621867480809523043361648508379755977273744469586383777267076475486552878938842719130491816320745889134384433339796791582133407485916755886094316897168232946276078724582799728475213135873

theorem masks_spec : ∀ u w : Fin 17, ∀ d, d < 4 → (Tree.mk (n := 17) 4 masks u d).testBit w = decide (D u w = d) := by
  decide +kernel

end MultisetDim.Graph17
