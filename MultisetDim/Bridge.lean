module

public import MultisetDim.Defs

@[expose] public section

/-!
# Certifying distances by a potential function

If `f s = 0`, every vertex `v ≠ s` has a neighbour `w` with `f w + 1 = f v`, and `f` grows by at
most one along every edge, then `f v` is the distance from `s` to `v`.
-/

namespace MultisetDim

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

theorem le_of_walk (f : V → ℕ) (hlip : ∀ u w, G.Adj u w → f w ≤ f u + 1) :
    ∀ {u v : V} (p : G.Walk u v), f v ≤ f u + p.length
  | _, _, .nil => by simp
  | _, _, .cons h p => by
      have := le_of_walk f hlip p
      have := hlip _ _ h
      simp only [Walk.length_cons]; omega

theorem exists_walk (s : V) (f : V → ℕ) (h0 : f s = 0)
    (hstep : ∀ v, v ≠ s → ∃ w, G.Adj v w ∧ f w + 1 = f v) :
    ∀ k, ∀ v, f v = k → ∃ p : G.Walk v s, p.length = k := by
  intro k
  induction k with
  | zero =>
    intro v hv
    by_cases hvs : v = s
    · subst hvs; exact ⟨.nil, rfl⟩
    · obtain ⟨w, -, hw⟩ := hstep v hvs; omega
  | succ k ih =>
    intro v hv
    have hvs : v ≠ s := by rintro rfl; omega
    obtain ⟨w, hadj, hw⟩ := hstep v hvs
    obtain ⟨p, hp⟩ := ih w (by omega)
    exact ⟨.cons hadj p, by simp [hp]⟩

theorem dist_eq_of_potential (s : V) (f : V → ℕ) (h0 : f s = 0)
    (hstep : ∀ v, v ≠ s → ∃ w, G.Adj v w ∧ f w + 1 = f v)
    (hlip : ∀ u w, G.Adj u w → f w ≤ f u + 1) (v : V) :
    G.Reachable s v ∧ G.dist s v = f v := by
  obtain ⟨p, hp⟩ := exists_walk s f h0 hstep (f v) v rfl
  have hr : G.Reachable s v := ⟨p.reverse⟩
  refine ⟨hr, le_antisymm ?_ ?_⟩
  · calc G.dist s v ≤ p.reverse.length := dist_le _
      _ = f v := by simp [hp]
  · obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
    have := le_of_walk f hlip q
    omega

end MultisetDim
