module

public import MultisetDim.Graph16
public import MultisetDim.Tree

@[expose] public section

/-! # Distance masks for the decision-tree certificate of the graph on 16 vertices -/

namespace MultisetDim.Graph16

theorem D_lt (x y : Fin 16) : D x y < 4 := by have := D_le x y; omega

/-- Bits `(u * 4 + d) * 16` to `(u * 4 + d) * 16 + 15` of `masks` are the set of `w` with `D u w = d`. -/
def masks : ℕ := 155764001382898971719331275507397825400179051605846977557817184533318902324464480161834669369174587053654277154527884987241888759818078350325611975386367135311401636851842012094111470905894895041641324274365218559026603715968614398773750276356071116701690751784775695176608048355374138454075706546847745

theorem masks_spec : ∀ u w : Fin 16, ∀ d, d < 4 → (Tree.mk (n := 16) 4 masks u d).testBit w = decide (D u w = d) := by
  decide +kernel

end MultisetDim.Graph16
