"""Emit MultisetDim/Main<n>.lean: no proper subset of V is m-resolving, and mdim G = n.
usage: genmain.py n diam"""
import sys
from itertools import product
n, diam = int(sys.argv[1]), int(sys.argv[2])
k = n - 6
def L(bits): return "[" + ", ".join("true" if x else "false" for x in bits) + "]"
prefixes = list(product([False, True], repeat=k))
# allBits builds lists by consing at the front, in this order:
def allbits(m):
    if m == 0: return [[]]
    return [[b] + l for l in allbits(m - 1) for b in (False, True)]
order = allbits(k)
out = [f'''module

public import MultisetDim.Graph{n}
public import MultisetDim.Counting

@[expose] public section

/-!
# No proper subset of `V(G)` is m-resolving, so `mdim G = {n}`

Each subset `W` is written as a bit list `p ++ s` with `p` of length {k} and `s` of length 6. For every prefix `p`
a kernel computation finds, for each `s`, two distinct vertices with the same number of landmarks
at each distance.
-/

set_option linter.unusedSectionVars false

namespace MultisetDim.Graph{n}

/-- Two distinct vertices have the same distance counts towards `ofBits b`. -/
def Q (b : List Bool) : Prop := ∃ u v : Fin {n}, u ≠ v ∧ ∀ d < {diam+1},
  ((ofBits b : Finset (Fin {n})).filter (fun w => D u w = d)).card =
  ((ofBits b : Finset (Fin {n})).filter (fun w => D v w = d)).card

instance (b : List Bool) : Decidable (Q b) := by unfold Q; infer_instance

/-- The predicate checked for each prefix. -/
def R (p : List Bool) : Prop := ∀ s ∈ allBits 6, p ++ s ≠ List.replicate {n} true → Q (p ++ s)

instance (p : List Bool) : Decidable (R p) := by unfold R; infer_instance
''']
for idx, p in enumerate(order):
    out.append(f"theorem chunk{idx} : R {L(p)} := by decide +kernel\n")
out.append(f"set_option maxRecDepth 100000 in\ntheorem allBitsK : allBits {k} = [{', '.join(L(p) for p in order)}] := by decide +kernel\n")
cons = "List.forall_mem_nil _"
for idx in reversed(range(len(order))):
    cons = f"List.forall_mem_cons.2 ⟨chunk{idx}, {cons}⟩"
out.append(f'''set_option maxRecDepth 100000 in
theorem all_chunks : ∀ p ∈ allBits {k}, R p := by
  rw [allBitsK]
  exact {cons}

theorem Q_of_length (b : List Bool) (hb : b.length = {n}) (hne : b ≠ List.replicate {n} true) :
    Q b := by
  have hp : (b.take {k}).length = {k} := by simp [hb]
  have hs : (b.drop {k}).length = 6 := by simp [hb]
  have h1 : b.take {k} ∈ allBits {k} := by have := mem_allBits (b.take {k}); rwa [hp] at this
  have h2 : b.drop {k} ∈ allBits 6 := by have := mem_allBits (b.drop {k}); rwa [hs] at this
  have h := all_chunks (b.take {k}) h1 (b.drop {k}) h2
  rw [List.take_append_drop] at h
  exact h hne

theorem ofBits_replicate : (ofBits (List.replicate {n} true) : Finset (Fin {n})) = Finset.univ := by
  decide +kernel

theorem dist_lt (x y : Fin {n}) : G.dist x y < {diam+1} := by
  rw [dist_eq]; have := D_le x y; omega

theorem not_isMResolving (W : Finset (Fin {n})) (hW : W ≠ Finset.univ) : ¬ IsMResolving G W := by
  set b := List.ofFn (fun i : Fin {n} => decide (i ∈ W)) with hbdef
  have hWb : W = ofBits b := eq_ofBits W
  have hb : b.length = {n} := by simp [hbdef]
  have hne : b ≠ List.replicate {n} true := by
    intro h; apply hW; rw [hWb, h, ofBits_replicate]
  obtain ⟨u, v, huv, h⟩ := Q_of_length b hb hne
  rw [hWb]
  exact not_isMResolving_of_counts G _ u v huv {diam+1} dist_lt (by simpa only [dist_eq] using h)

theorem univ_counts : ∀ u v : Fin {n}, u ≠ v → ∃ d, d < {diam+1} ∧
    ((Finset.univ : Finset (Fin {n})).filter (fun w => D u w = d)).card ≠
    ((Finset.univ : Finset (Fin {n})).filter (fun w => D v w = d)).card := by
  decide +kernel

theorem isMResolving_univ : IsMResolving G Finset.univ := by
  apply isMResolving_of_counts
  intro u v huv
  obtain ⟨d, -, hd⟩ := univ_counts u v huv
  exact ⟨d, by simpa only [dist_eq] using hd⟩

theorem mdim_eq : mdim G = {n} := by
  apply le_antisymm
  · calc mdim G ≤ ((Finset.univ : Finset (Fin {n})).card : ℕ∞) :=
          iInf₂_le (f := fun (W : Finset (Fin {n})) (_ : IsMResolving G W) => (W.card : ℕ∞))
            Finset.univ isMResolving_univ
      _ = {n} := by simp
  · refine le_iInf₂ (fun W hW => ?_)
    by_cases h : W = Finset.univ
    · subst h; simp
    · exact absurd hW (not_isMResolving W h)

end MultisetDim.Graph{n}
''')
open(f"MultisetDim/Main{n}.lean", "w").write("\n".join(out))
