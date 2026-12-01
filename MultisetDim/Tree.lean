module

public import Mathlib

@[expose] public section

/-!
# Decision-tree certificates that no proper subset is m-resolving

Fix a distance table `D` on `Fin n`. A node of the tree stands for all sets `W` that agree with a
partial assignment: the vertices in the bit mask `F` are decided, and those among them in `W` are
the bits of `S`.

* A leaf `leaf u v F S` first checks that `F` and `S` are the node's masks (stored as literals,
  so that the kernel evaluates the path only once). Then it checks two things. First, `D u w = D v w` for every vertex `w` outside `F`.
  Second, `u` and `v` have equal distance counts towards the decided members `F ∩ S`. Then `u` and
  `v` have equal counts towards every `W` in the node, because the vertices outside `F`
  contribute equally to both counts.
* `top` is the node `F = S = V`, that is the set `W = V`, which is excluded.
* `node i t₀ t₁` decides vertex `i` (outside `W` in `t₀`, inside `W` in `t₁`).
-/

namespace MultisetDim.Tree

/-- Decision trees; vertices are given by their indices. -/
inductive T where
  | top : T
  | leaf (u v F S : ℕ) : T
  | node (i : ℕ) (t₀ t₁ : T) : T

variable {n : ℕ} (D : Fin n → Fin n → ℕ) (m : ℕ)

/-- The number of `w ∈ F ∩ S` with `D u w = d`. -/
def cnt (F S : ℕ) (u : Fin n) (d : ℕ) : ℕ :=
  ((List.finRange n).filter (fun w : Fin n => F.testBit w.val && S.testBit w.val && D u w == d)).length

/-- The leaf test. -/
def leafOK (F S : ℕ) (u v : Fin n) : Bool :=
  u != v && (List.finRange n).all (fun w : Fin n => F.testBit w.val || D u w == D v w) &&
    (List.range m).all (fun d => cnt D F S u d == cnt D F S v d)

variable (M : ℕ)

/-- The mask table, packed into one number: `mk (n := n) m M u d` should be the set of `w` with `D u w = d`. -/
def mk (u d : ℕ) : ℕ := (M >>> ((u * m + d) * n)) % 2 ^ n

/-- The number of set bits of `x` below `n`. -/
def pc (x : ℕ) : ℕ := ((List.finRange n).filter (fun w : Fin n => x.testBit w.val)).length

/-- Popcount of the low `k` bits, by recursion on `k` (fast in the kernel). -/
def pcR (k x : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ r x => x % 2 + r (x / 2)) k x

theorem pcR_succ (k x : ℕ) : pcR (k + 1) x = x % 2 + pcR k (x / 2) := rfl

theorem pcR_eq : ∀ k x, pcR k x = ((List.range k).filter (fun i => x.testBit i)).length
  | 0, x => rfl
  | k + 1, x => by
      rw [pcR_succ, pcR_eq k (x / 2), List.range_succ_eq_map, List.filter_cons, List.filter_map]
      have e : ((fun i => x.testBit i) ∘ Nat.succ) = (fun i => (x / 2).testBit i) := by
        funext i; simp [Nat.testBit_succ]
      rw [e, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h, Nat.add_comm]

theorem pc_eq (n x : ℕ) :
    ((List.finRange n).filter (fun w : Fin n => x.testBit w.val)).length = pcR n x := by
  rw [pcR_eq, ← List.map_coe_finRange_eq_range, List.filter_map, List.length_map]
  rfl

/-- The leaf test on masks (fast in the kernel: only `Nat` bit operations). -/
def leafM (F S u v : ℕ) : Bool :=
  u != v && (List.range m).all (fun d => ((mk (n := n) m M u d ^^^ mk (n := n) m M v d) ||| F) == F &&
    pcR n (F &&& S &&& mk (n := n) m M u d) == pcR n (F &&& S &&& mk (n := n) m M v d))

/-- The certificate check. -/
def check : T → ℕ → ℕ → Bool
  | .top, F, S => (List.finRange n).all (fun w : Fin n => F.testBit w.val && S.testBit w.val)
  | .leaf u v F' S', F, S => F == F' && S == S' && decide (u < n) && decide (v < n) &&
      leafM (n := n) m M F' S' u v
  | .node i t₀ t₁, F, S => decide (i < n) && !S.testBit i &&
      check t₀ (F ||| 2 ^ i) S && check t₁ (F ||| 2 ^ i) (S ||| 2 ^ i)

theorem leafOK_of_leafM (hm : ∀ x y : Fin n, D x y < m)
    (hM : ∀ u w : Fin n, ∀ d, d < m → (mk (n := n) m M u d).testBit w = decide (D u w = d))
    (F S : ℕ) (u v : Fin n) (h : leafM (n := n) m M F S u v = true) : leafOK D m F S u v = true := by
  simp only [leafM, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  obtain ⟨huv, hd⟩ := h
  simp only [leafOK, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_finRange,
    true_implies, Bool.or_eq_true, beq_iff_eq, List.mem_range]
  refine ⟨⟨fun e => huv (congrArg Fin.val e), fun w => ?_⟩, fun d hdm => ?_⟩
  · cases hF : F.testBit w.val
    · right
      have hdu := hm u w
      have h1 := congrArg (fun x => x.testBit w.val) (hd _ hdu).1
      simp only [Nat.testBit_or, Nat.testBit_xor, hF, Bool.or_false] at h1
      rw [hM u w _ hdu, hM v w _ hdu] at h1
      simp only [decide_true, Bool.true_xor, Bool.not_eq_false', decide_eq_true_eq] at h1
      exact h1.symm
    · left; rfl
  · have key : ∀ x : Fin n, cnt D F S x d = pc (n := n) (F &&& S &&& mk (n := n) m M x d) := by
      intro x
      unfold cnt pc
      congr 1
      apply List.filter_congr
      intro w _
      rw [Nat.testBit_and, Nat.testBit_and, hM x w d hdm]
      by_cases e : D x w = d <;> simp [e]
    rw [key u, key v]
    unfold pc
    rw [pc_eq, pc_eq]
    exact (hd d hdm).2

/-- All sets in the node `(F, S)`, except `V` itself, have two vertices with equal counts. -/
def Good (F S : ℕ) : Prop :=
  ∀ W : Finset (Fin n), (∀ w : Fin n, F.testBit w.val = true → (w ∈ W ↔ S.testBit w.val = true)) →
    W ≠ Finset.univ → ∃ u v : Fin n, u ≠ v ∧ ∀ d,
      (W.filter (fun w : Fin n => D u w = d)).card = (W.filter (fun w : Fin n => D v w = d)).card

theorem cnt_eq (F S : ℕ) (u : Fin n) (d : ℕ) :
    cnt D F S u d = (Finset.univ.filter
      (fun w : Fin n => F.testBit w.val = true ∧ S.testBit w.val = true ∧ D u w = d)).card := by
  unfold cnt
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext w
  simp [and_assoc]

theorem good_leaf (hm : ∀ x y : Fin n, D x y < m) (F S : ℕ) (u v : Fin n)
    (h : leafOK D m F S u v = true) : Good D F S := by
  simp only [leafOK, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_finRange,
    true_implies, Bool.or_eq_true, beq_iff_eq, List.mem_range] at h
  obtain ⟨⟨huv, hout⟩, hc⟩ := h
  intro W hW _
  refine ⟨u, v, huv, fun d => ?_⟩
  by_cases hd : d < m
  · have key : ∀ x : Fin n, (W.filter (fun w : Fin n => D x w = d)).card =
        (W.filter (fun w : Fin n => F.testBit w.val = true ∧ D x w = d)).card +
        (W.filter (fun w : Fin n => F.testBit w.val = false ∧ D x w = d)).card := by
      intro x
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext w
        simp only [Finset.mem_filter, Finset.mem_union]
        cases F.testBit w.val <;> simp
      · rw [Finset.disjoint_filter]
        intro w _ h1 h2
        rw [h1.1] at h2
        exact Bool.noConfusion h2.1
    have fixed : ∀ x : Fin n, (W.filter (fun w : Fin n => F.testBit w.val = true ∧ D x w = d)).card =
        cnt D F S x d := by
      intro x
      rw [cnt_eq]
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hw, hF, hD⟩
        exact ⟨hF, (hW w hF).1 hw, hD⟩
      · rintro ⟨hF, hS, hD⟩
        exact ⟨(hW w hF).2 hS, hF, hD⟩
    have free : (W.filter (fun w : Fin n => F.testBit w.val = false ∧ D u w = d)) =
        (W.filter (fun w : Fin n => F.testBit w.val = false ∧ D v w = d)) := by
      ext w
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hw, hF, hD⟩
        refine ⟨hw, hF, ?_⟩
        rcases hout w with h | h
        · rw [hF] at h; exact Bool.noConfusion h
        · rw [← h]; exact hD
      · rintro ⟨hw, hF, hD⟩
        refine ⟨hw, hF, ?_⟩
        rcases hout w with h | h
        · rw [hF] at h; exact Bool.noConfusion h
        · rw [h]; exact hD
    rw [key u, key v, fixed u, fixed v, free, hc d hd]
  · have e : ∀ x, W.filter (fun w : Fin n => D x w = d) = ∅ := fun x =>
      Finset.filter_eq_empty_iff.2 (fun w _ hw => hd (hw ▸ hm x w))
    rw [e u, e v]

theorem good_top (F S : ℕ) (h : ∀ w : Fin n, F.testBit w.val = true ∧ S.testBit w.val = true) :
    Good D F S := by
  intro W hW hne
  exact absurd (Finset.eq_univ_of_forall (fun w : Fin n => (hW w (h w).1).2 (h w).2)) hne

theorem testBit_or_two_pow (x i j : ℕ) :
    (x ||| 2 ^ i).testBit j = (x.testBit j || decide (i = j)) := by
  rw [Nat.testBit_or, Nat.testBit_two_pow]

theorem good_node (F S i : ℕ) (hi : i < n) (hS : S.testBit i = false)
    (h₀ : Good D (F ||| 2 ^ i) S) (h₁ : Good D (F ||| 2 ^ i) (S ||| 2 ^ i)) : Good D F S := by
  intro W hW hne
  by_cases hiW : (⟨i, hi⟩ : Fin n) ∈ W
  · apply h₁ W _ hne
    intro w hF
    rw [testBit_or_two_pow] at hF ⊢
    by_cases hw : i = w.val
    · have : w = ⟨i, hi⟩ := Fin.ext hw.symm
      subst this
      simp [hiW]
    · simp only [hw, decide_false, Bool.or_false] at hF ⊢
      exact hW w hF
  · apply h₀ W _ hne
    intro w hF
    rw [testBit_or_two_pow] at hF
    by_cases hw : i = w.val
    · have : w = ⟨i, hi⟩ := Fin.ext hw.symm
      subst this
      simp [hiW, hS]
    · simp only [hw, decide_false, Bool.or_false] at hF
      exact hW w hF

/-- `good_node` with the children's masks given as literals. -/
theorem good_node' (F S i F' S' : ℕ) (hi : i < n) (hS : S.testBit i = false)
    (hF : F ||| 2 ^ i = F') (hS' : S ||| 2 ^ i = S')
    (h₀ : Good D F' S) (h₁ : Good D F' S') : Good D F S := by
  subst hF hS'
  exact good_node D F S i hi hS h₀ h₁

theorem good_of_check (hm : ∀ x y : Fin n, D x y < m)
    (hM : ∀ u w : Fin n, ∀ d, d < m → (mk (n := n) m M u d).testBit w = decide (D u w = d)) :
    ∀ (t : T) (F S : ℕ), check (n := n) m M t F S = true → Good D F S
  | .top, F, S, h => by
      simp only [check, List.all_eq_true, List.mem_finRange, true_implies,
        Bool.and_eq_true] at h
      exact good_top D F S h
  | .leaf u v F' S', F, S, h => by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨rfl, rfl⟩, hu⟩, hv⟩, h⟩ := h
      exact good_leaf D m hm F S ⟨u, hu⟩ ⟨v, hv⟩ (leafOK_of_leafM D m M hm hM F S _ _ h)
  | .node i t₀ t₁, F, S, h => by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨hi, hS⟩, h₀⟩, h₁⟩ := h
      exact good_node D F S i hi hS (good_of_check hm hM t₀ _ _ h₀) (good_of_check hm hM t₁ _ _ h₁)

end MultisetDim.Tree
