module

public import MultisetDim.Bridge

@[expose] public section

/-!
# Comparing multiset representations through distance counts
-/

set_option linter.unusedSectionVars false

namespace MultisetDim

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem count_mrep (G : SimpleGraph V) (W : Finset V) (u : V) (d : ℕ) :
    (mrep G W u).count d = (W.filter (fun w => G.dist u w = d)).card := by
  unfold mrep
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr (fun w _ => eq_comm)

/-- Two vertices with the same number of landmarks at each distance `d < m`, where every
distance is below `m`, have equal representations. -/
theorem mrep_eq_of_counts (G : SimpleGraph V) (W : Finset V) (u v : V) (m : ℕ)
    (hm : ∀ x y : V, G.dist x y < m)
    (h : ∀ d < m, (W.filter (fun w => G.dist u w = d)).card =
      (W.filter (fun w => G.dist v w = d)).card) :
    mrep G W u = mrep G W v := by
  ext d
  rw [count_mrep, count_mrep]
  by_cases hd : d < m
  · exact h d hd
  · have e : ∀ x, W.filter (fun w => G.dist x w = d) = ∅ := fun x =>
      Finset.filter_eq_empty_iff.2 (fun w _ hw => hd (hw ▸ hm x w))
    rw [e u, e v]

theorem not_isMResolving_of_counts (G : SimpleGraph V) (W : Finset V) (u v : V) (huv : u ≠ v)
    (m : ℕ) (hm : ∀ x y : V, G.dist x y < m)
    (h : ∀ d < m, (W.filter (fun w => G.dist u w = d)).card =
      (W.filter (fun w => G.dist v w = d)).card) :
    ¬ IsMResolving G W :=
  fun hinj => huv (hinj (mrep_eq_of_counts G W u v m hm h))

theorem isMResolving_of_counts (G : SimpleGraph V) (W : Finset V)
    (h : ∀ u v : V, u ≠ v → ∃ d, (W.filter (fun w => G.dist u w = d)).card ≠
      (W.filter (fun w => G.dist v w = d)).card) :
    IsMResolving G W := by
  intro u v huv
  by_contra hne
  obtain ⟨d, hd⟩ := h u v hne
  apply hd
  rw [← count_mrep, ← count_mrep, huv]

/-- Finsets of `Fin n` from bit lists. -/
def ofBits {n : ℕ} (b : List Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => b.getD i.val false = true)

theorem eq_ofBits {n : ℕ} (W : Finset (Fin n)) :
    W = ofBits (List.ofFn (fun i : Fin n => decide (i ∈ W))) := by
  ext i
  simp [ofBits, List.getD_eq_getElem?_getD]

/-- All bit lists of length `n`. -/
def allBits : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBits n).flatMap (fun l => [false :: l, true :: l])

theorem mem_allBits : ∀ (l : List Bool), l ∈ allBits l.length
  | [] => by simp [allBits]
  | b :: l => by
      simp only [allBits, List.length_cons, List.mem_flatMap]
      exact ⟨l, mem_allBits l, by cases b <;> simp⟩

end MultisetDim
