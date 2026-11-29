module

public import MultisetDim.Graph12
public import MultisetDim.Counting

@[expose] public section

/-!
# No proper subset of `V(G)` is m-resolving, so `mdim G = 12`

Each subset `W` is written as a bit list `p ++ s` with `p` of length 6 and `s` of length 6. For every prefix `p`
a kernel computation finds, for each `s`, two distinct vertices with the same number of landmarks
at each distance.
-/

set_option linter.unusedSectionVars false

namespace MultisetDim.Graph12

/-- Two distinct vertices have the same distance counts towards `ofBits b`. -/
def Q (b : List Bool) : Prop := ∃ u v : Fin 12, u ≠ v ∧ ∀ d < 4,
  ((ofBits b : Finset (Fin 12)).filter (fun w => D u w = d)).card =
  ((ofBits b : Finset (Fin 12)).filter (fun w => D v w = d)).card

instance (b : List Bool) : Decidable (Q b) := by unfold Q; infer_instance

/-- The predicate checked for each prefix. -/
def R (p : List Bool) : Prop := ∀ s ∈ allBits 6, p ++ s ≠ List.replicate 12 true → Q (p ++ s)

instance (p : List Bool) : Decidable (R p) := by unfold R; infer_instance

theorem chunk0 : R [false, false, false, false, false, false] := by decide +kernel

theorem chunk1 : R [true, false, false, false, false, false] := by decide +kernel

theorem chunk2 : R [false, true, false, false, false, false] := by decide +kernel

theorem chunk3 : R [true, true, false, false, false, false] := by decide +kernel

theorem chunk4 : R [false, false, true, false, false, false] := by decide +kernel

theorem chunk5 : R [true, false, true, false, false, false] := by decide +kernel

theorem chunk6 : R [false, true, true, false, false, false] := by decide +kernel

theorem chunk7 : R [true, true, true, false, false, false] := by decide +kernel

theorem chunk8 : R [false, false, false, true, false, false] := by decide +kernel

theorem chunk9 : R [true, false, false, true, false, false] := by decide +kernel

theorem chunk10 : R [false, true, false, true, false, false] := by decide +kernel

theorem chunk11 : R [true, true, false, true, false, false] := by decide +kernel

theorem chunk12 : R [false, false, true, true, false, false] := by decide +kernel

theorem chunk13 : R [true, false, true, true, false, false] := by decide +kernel

theorem chunk14 : R [false, true, true, true, false, false] := by decide +kernel

theorem chunk15 : R [true, true, true, true, false, false] := by decide +kernel

theorem chunk16 : R [false, false, false, false, true, false] := by decide +kernel

theorem chunk17 : R [true, false, false, false, true, false] := by decide +kernel

theorem chunk18 : R [false, true, false, false, true, false] := by decide +kernel

theorem chunk19 : R [true, true, false, false, true, false] := by decide +kernel

theorem chunk20 : R [false, false, true, false, true, false] := by decide +kernel

theorem chunk21 : R [true, false, true, false, true, false] := by decide +kernel

theorem chunk22 : R [false, true, true, false, true, false] := by decide +kernel

theorem chunk23 : R [true, true, true, false, true, false] := by decide +kernel

theorem chunk24 : R [false, false, false, true, true, false] := by decide +kernel

theorem chunk25 : R [true, false, false, true, true, false] := by decide +kernel

theorem chunk26 : R [false, true, false, true, true, false] := by decide +kernel

theorem chunk27 : R [true, true, false, true, true, false] := by decide +kernel

theorem chunk28 : R [false, false, true, true, true, false] := by decide +kernel

theorem chunk29 : R [true, false, true, true, true, false] := by decide +kernel

theorem chunk30 : R [false, true, true, true, true, false] := by decide +kernel

theorem chunk31 : R [true, true, true, true, true, false] := by decide +kernel

theorem chunk32 : R [false, false, false, false, false, true] := by decide +kernel

theorem chunk33 : R [true, false, false, false, false, true] := by decide +kernel

theorem chunk34 : R [false, true, false, false, false, true] := by decide +kernel

theorem chunk35 : R [true, true, false, false, false, true] := by decide +kernel

theorem chunk36 : R [false, false, true, false, false, true] := by decide +kernel

theorem chunk37 : R [true, false, true, false, false, true] := by decide +kernel

theorem chunk38 : R [false, true, true, false, false, true] := by decide +kernel

theorem chunk39 : R [true, true, true, false, false, true] := by decide +kernel

theorem chunk40 : R [false, false, false, true, false, true] := by decide +kernel

theorem chunk41 : R [true, false, false, true, false, true] := by decide +kernel

theorem chunk42 : R [false, true, false, true, false, true] := by decide +kernel

theorem chunk43 : R [true, true, false, true, false, true] := by decide +kernel

theorem chunk44 : R [false, false, true, true, false, true] := by decide +kernel

theorem chunk45 : R [true, false, true, true, false, true] := by decide +kernel

theorem chunk46 : R [false, true, true, true, false, true] := by decide +kernel

theorem chunk47 : R [true, true, true, true, false, true] := by decide +kernel

theorem chunk48 : R [false, false, false, false, true, true] := by decide +kernel

theorem chunk49 : R [true, false, false, false, true, true] := by decide +kernel

theorem chunk50 : R [false, true, false, false, true, true] := by decide +kernel

theorem chunk51 : R [true, true, false, false, true, true] := by decide +kernel

theorem chunk52 : R [false, false, true, false, true, true] := by decide +kernel

theorem chunk53 : R [true, false, true, false, true, true] := by decide +kernel

theorem chunk54 : R [false, true, true, false, true, true] := by decide +kernel

theorem chunk55 : R [true, true, true, false, true, true] := by decide +kernel

theorem chunk56 : R [false, false, false, true, true, true] := by decide +kernel

theorem chunk57 : R [true, false, false, true, true, true] := by decide +kernel

theorem chunk58 : R [false, true, false, true, true, true] := by decide +kernel

theorem chunk59 : R [true, true, false, true, true, true] := by decide +kernel

theorem chunk60 : R [false, false, true, true, true, true] := by decide +kernel

theorem chunk61 : R [true, false, true, true, true, true] := by decide +kernel

theorem chunk62 : R [false, true, true, true, true, true] := by decide +kernel

theorem chunk63 : R [true, true, true, true, true, true] := by decide +kernel

set_option maxRecDepth 100000 in
theorem allBitsK : allBits 6 = [[false, false, false, false, false, false], [true, false, false, false, false, false], [false, true, false, false, false, false], [true, true, false, false, false, false], [false, false, true, false, false, false], [true, false, true, false, false, false], [false, true, true, false, false, false], [true, true, true, false, false, false], [false, false, false, true, false, false], [true, false, false, true, false, false], [false, true, false, true, false, false], [true, true, false, true, false, false], [false, false, true, true, false, false], [true, false, true, true, false, false], [false, true, true, true, false, false], [true, true, true, true, false, false], [false, false, false, false, true, false], [true, false, false, false, true, false], [false, true, false, false, true, false], [true, true, false, false, true, false], [false, false, true, false, true, false], [true, false, true, false, true, false], [false, true, true, false, true, false], [true, true, true, false, true, false], [false, false, false, true, true, false], [true, false, false, true, true, false], [false, true, false, true, true, false], [true, true, false, true, true, false], [false, false, true, true, true, false], [true, false, true, true, true, false], [false, true, true, true, true, false], [true, true, true, true, true, false], [false, false, false, false, false, true], [true, false, false, false, false, true], [false, true, false, false, false, true], [true, true, false, false, false, true], [false, false, true, false, false, true], [true, false, true, false, false, true], [false, true, true, false, false, true], [true, true, true, false, false, true], [false, false, false, true, false, true], [true, false, false, true, false, true], [false, true, false, true, false, true], [true, true, false, true, false, true], [false, false, true, true, false, true], [true, false, true, true, false, true], [false, true, true, true, false, true], [true, true, true, true, false, true], [false, false, false, false, true, true], [true, false, false, false, true, true], [false, true, false, false, true, true], [true, true, false, false, true, true], [false, false, true, false, true, true], [true, false, true, false, true, true], [false, true, true, false, true, true], [true, true, true, false, true, true], [false, false, false, true, true, true], [true, false, false, true, true, true], [false, true, false, true, true, true], [true, true, false, true, true, true], [false, false, true, true, true, true], [true, false, true, true, true, true], [false, true, true, true, true, true], [true, true, true, true, true, true]] := by decide +kernel

set_option maxRecDepth 100000 in
theorem all_chunks : ∀ p ∈ allBits 6, R p := by
  rw [allBitsK]
  exact List.forall_mem_cons.2 ⟨chunk0, List.forall_mem_cons.2 ⟨chunk1, List.forall_mem_cons.2 ⟨chunk2, List.forall_mem_cons.2 ⟨chunk3, List.forall_mem_cons.2 ⟨chunk4, List.forall_mem_cons.2 ⟨chunk5, List.forall_mem_cons.2 ⟨chunk6, List.forall_mem_cons.2 ⟨chunk7, List.forall_mem_cons.2 ⟨chunk8, List.forall_mem_cons.2 ⟨chunk9, List.forall_mem_cons.2 ⟨chunk10, List.forall_mem_cons.2 ⟨chunk11, List.forall_mem_cons.2 ⟨chunk12, List.forall_mem_cons.2 ⟨chunk13, List.forall_mem_cons.2 ⟨chunk14, List.forall_mem_cons.2 ⟨chunk15, List.forall_mem_cons.2 ⟨chunk16, List.forall_mem_cons.2 ⟨chunk17, List.forall_mem_cons.2 ⟨chunk18, List.forall_mem_cons.2 ⟨chunk19, List.forall_mem_cons.2 ⟨chunk20, List.forall_mem_cons.2 ⟨chunk21, List.forall_mem_cons.2 ⟨chunk22, List.forall_mem_cons.2 ⟨chunk23, List.forall_mem_cons.2 ⟨chunk24, List.forall_mem_cons.2 ⟨chunk25, List.forall_mem_cons.2 ⟨chunk26, List.forall_mem_cons.2 ⟨chunk27, List.forall_mem_cons.2 ⟨chunk28, List.forall_mem_cons.2 ⟨chunk29, List.forall_mem_cons.2 ⟨chunk30, List.forall_mem_cons.2 ⟨chunk31, List.forall_mem_cons.2 ⟨chunk32, List.forall_mem_cons.2 ⟨chunk33, List.forall_mem_cons.2 ⟨chunk34, List.forall_mem_cons.2 ⟨chunk35, List.forall_mem_cons.2 ⟨chunk36, List.forall_mem_cons.2 ⟨chunk37, List.forall_mem_cons.2 ⟨chunk38, List.forall_mem_cons.2 ⟨chunk39, List.forall_mem_cons.2 ⟨chunk40, List.forall_mem_cons.2 ⟨chunk41, List.forall_mem_cons.2 ⟨chunk42, List.forall_mem_cons.2 ⟨chunk43, List.forall_mem_cons.2 ⟨chunk44, List.forall_mem_cons.2 ⟨chunk45, List.forall_mem_cons.2 ⟨chunk46, List.forall_mem_cons.2 ⟨chunk47, List.forall_mem_cons.2 ⟨chunk48, List.forall_mem_cons.2 ⟨chunk49, List.forall_mem_cons.2 ⟨chunk50, List.forall_mem_cons.2 ⟨chunk51, List.forall_mem_cons.2 ⟨chunk52, List.forall_mem_cons.2 ⟨chunk53, List.forall_mem_cons.2 ⟨chunk54, List.forall_mem_cons.2 ⟨chunk55, List.forall_mem_cons.2 ⟨chunk56, List.forall_mem_cons.2 ⟨chunk57, List.forall_mem_cons.2 ⟨chunk58, List.forall_mem_cons.2 ⟨chunk59, List.forall_mem_cons.2 ⟨chunk60, List.forall_mem_cons.2 ⟨chunk61, List.forall_mem_cons.2 ⟨chunk62, List.forall_mem_cons.2 ⟨chunk63, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem Q_of_length (b : List Bool) (hb : b.length = 12) (hne : b ≠ List.replicate 12 true) :
    Q b := by
  have hp : (b.take 6).length = 6 := by simp [hb]
  have hs : (b.drop 6).length = 6 := by simp [hb]
  have h1 : b.take 6 ∈ allBits 6 := by have := mem_allBits (b.take 6); rwa [hp] at this
  have h2 : b.drop 6 ∈ allBits 6 := by have := mem_allBits (b.drop 6); rwa [hs] at this
  have h := all_chunks (b.take 6) h1 (b.drop 6) h2
  rw [List.take_append_drop] at h
  exact h hne

theorem ofBits_replicate : (ofBits (List.replicate 12 true) : Finset (Fin 12)) = Finset.univ := by
  decide +kernel

theorem dist_lt (x y : Fin 12) : G.dist x y < 4 := by
  rw [dist_eq]; have := D_le x y; omega

theorem not_isMResolving (W : Finset (Fin 12)) (hW : W ≠ Finset.univ) : ¬ IsMResolving G W := by
  set b := List.ofFn (fun i : Fin 12 => decide (i ∈ W)) with hbdef
  have hWb : W = ofBits b := eq_ofBits W
  have hb : b.length = 12 := by simp [hbdef]
  have hne : b ≠ List.replicate 12 true := by
    intro h; apply hW; rw [hWb, h, ofBits_replicate]
  obtain ⟨u, v, huv, h⟩ := Q_of_length b hb hne
  rw [hWb]
  exact not_isMResolving_of_counts G _ u v huv 4 dist_lt (by simpa only [dist_eq] using h)

theorem univ_counts : ∀ u v : Fin 12, u ≠ v → ∃ d, d < 4 ∧
    ((Finset.univ : Finset (Fin 12)).filter (fun w => D u w = d)).card ≠
    ((Finset.univ : Finset (Fin 12)).filter (fun w => D v w = d)).card := by
  decide +kernel

theorem isMResolving_univ : IsMResolving G Finset.univ := by
  apply isMResolving_of_counts
  intro u v huv
  obtain ⟨d, -, hd⟩ := univ_counts u v huv
  exact ⟨d, by simpa only [dist_eq] using hd⟩

theorem mdim_eq : mdim G = 12 := by
  apply le_antisymm
  · calc mdim G ≤ ((Finset.univ : Finset (Fin 12)).card : ℕ∞) :=
          iInf₂_le (f := fun (W : Finset (Fin 12)) (_ : IsMResolving G W) => (W.card : ℕ∞))
            Finset.univ isMResolving_univ
      _ = 12 := by simp
  · refine le_iInf₂ (fun W hW => ?_)
    by_cases h : W = Finset.univ
    · subst h; simp
    · exact absurd hW (not_isMResolving W h)

end MultisetDim.Graph12
