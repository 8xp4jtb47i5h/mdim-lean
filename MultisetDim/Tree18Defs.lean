module

public import MultisetDim.Graph18
public import MultisetDim.Tree

@[expose] public section

/-! # Distance masks for the decision-tree certificate of the graph on 18 vertices -/

namespace MultisetDim.Graph18

theorem D_lt (x y : Fin 18) : D x y < 4 := by have := D_le x y; omega

/-- Bits `(u * 4 + d) * 18` to `(u * 4 + d) * 18 + 17` of `masks` are the set of `w` with `D u w = d`. -/
def masks : ℕ := 464296328618447776124736478387385818629819936607009747008411053820657130968073877540767159978853442049548576793917544269069659241475455659375343120578335374657622304150899276221068033513150835978293478859505245268869428295781918918714722662845572170875786455491018757641089270156746490479156099117845348214084747790321593606686360155490249981680111246392492190191565220195224945426433

theorem masks_spec : ∀ u w : Fin 18, ∀ d, d < 4 → (Tree.mk (n := 18) 4 masks u d).testBit w = decide (D u w = d) := by
  decide +kernel

end MultisetDim.Graph18
