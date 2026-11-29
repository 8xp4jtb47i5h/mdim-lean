module

public import Mathlib

@[expose] public section

/-!
# Multiset dimension

Definitions from Simanjuntak, Siagian and Vetrík (2017), as used in arXiv:2607.28813.
For a set `W` of landmarks, the multiset representation of a vertex `v` is the multiset of the
distances from `v` to the landmarks. `W` is *m-resolving* if distinct vertices have distinct
representations. The multiset dimension `mdim G` is the least size of an m-resolving set, and `⊤`
if there is none.
-/

namespace MultisetDim

variable {V : Type*} [Fintype V]

/-- The multiset of distances from `v` to the vertices of `W`. -/
noncomputable def mrep (G : SimpleGraph V) (W : Finset V) (v : V) : Multiset ℕ :=
  W.val.map (fun w => G.dist v w)

/-- `W` is m-resolving: distinct vertices have distinct multiset representations. -/
def IsMResolving (G : SimpleGraph V) (W : Finset V) : Prop :=
  Function.Injective (mrep G W)

/-- The multiset dimension: the least size of an m-resolving set, or `⊤` if there is none. -/
noncomputable def mdim (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (W : Finset V) (_ : IsMResolving G W), (W.card : ℕ∞)

end MultisetDim
