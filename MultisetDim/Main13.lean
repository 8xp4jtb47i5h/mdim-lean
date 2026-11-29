module

public import MultisetDim.Graph13
public import MultisetDim.Counting

@[expose] public section

/-!
# No proper subset of `V(G)` is m-resolving, so `mdim G = 13`

Each subset `W` is written as a bit list `p ++ s` with `p` of length 7 and `s` of length 6. For every prefix `p`
a kernel computation finds, for each `s`, two distinct vertices with the same number of landmarks
at each distance.
-/

set_option linter.unusedSectionVars false

namespace MultisetDim.Graph13

/-- Two distinct vertices have the same distance counts towards `ofBits b`. -/
def Q (b : List Bool) : Prop := ∃ u v : Fin 13, u ≠ v ∧ ∀ d < 4,
  ((ofBits b : Finset (Fin 13)).filter (fun w => D u w = d)).card =
  ((ofBits b : Finset (Fin 13)).filter (fun w => D v w = d)).card

instance (b : List Bool) : Decidable (Q b) := by unfold Q; infer_instance

/-- The predicate checked for each prefix. -/
def R (p : List Bool) : Prop := ∀ s ∈ allBits 6, p ++ s ≠ List.replicate 13 true → Q (p ++ s)

instance (p : List Bool) : Decidable (R p) := by unfold R; infer_instance

theorem chunk0 : R [false, false, false, false, false, false, false] := by decide +kernel

theorem chunk1 : R [true, false, false, false, false, false, false] := by decide +kernel

theorem chunk2 : R [false, true, false, false, false, false, false] := by decide +kernel

theorem chunk3 : R [true, true, false, false, false, false, false] := by decide +kernel

theorem chunk4 : R [false, false, true, false, false, false, false] := by decide +kernel

theorem chunk5 : R [true, false, true, false, false, false, false] := by decide +kernel

theorem chunk6 : R [false, true, true, false, false, false, false] := by decide +kernel

theorem chunk7 : R [true, true, true, false, false, false, false] := by decide +kernel

theorem chunk8 : R [false, false, false, true, false, false, false] := by decide +kernel

theorem chunk9 : R [true, false, false, true, false, false, false] := by decide +kernel

theorem chunk10 : R [false, true, false, true, false, false, false] := by decide +kernel

theorem chunk11 : R [true, true, false, true, false, false, false] := by decide +kernel

theorem chunk12 : R [false, false, true, true, false, false, false] := by decide +kernel

theorem chunk13 : R [true, false, true, true, false, false, false] := by decide +kernel

theorem chunk14 : R [false, true, true, true, false, false, false] := by decide +kernel

theorem chunk15 : R [true, true, true, true, false, false, false] := by decide +kernel

theorem chunk16 : R [false, false, false, false, true, false, false] := by decide +kernel

theorem chunk17 : R [true, false, false, false, true, false, false] := by decide +kernel

theorem chunk18 : R [false, true, false, false, true, false, false] := by decide +kernel

theorem chunk19 : R [true, true, false, false, true, false, false] := by decide +kernel

theorem chunk20 : R [false, false, true, false, true, false, false] := by decide +kernel

theorem chunk21 : R [true, false, true, false, true, false, false] := by decide +kernel

theorem chunk22 : R [false, true, true, false, true, false, false] := by decide +kernel

theorem chunk23 : R [true, true, true, false, true, false, false] := by decide +kernel

theorem chunk24 : R [false, false, false, true, true, false, false] := by decide +kernel

theorem chunk25 : R [true, false, false, true, true, false, false] := by decide +kernel

theorem chunk26 : R [false, true, false, true, true, false, false] := by decide +kernel

theorem chunk27 : R [true, true, false, true, true, false, false] := by decide +kernel

theorem chunk28 : R [false, false, true, true, true, false, false] := by decide +kernel

theorem chunk29 : R [true, false, true, true, true, false, false] := by decide +kernel

theorem chunk30 : R [false, true, true, true, true, false, false] := by decide +kernel

theorem chunk31 : R [true, true, true, true, true, false, false] := by decide +kernel

theorem chunk32 : R [false, false, false, false, false, true, false] := by decide +kernel

theorem chunk33 : R [true, false, false, false, false, true, false] := by decide +kernel

theorem chunk34 : R [false, true, false, false, false, true, false] := by decide +kernel

theorem chunk35 : R [true, true, false, false, false, true, false] := by decide +kernel

theorem chunk36 : R [false, false, true, false, false, true, false] := by decide +kernel

theorem chunk37 : R [true, false, true, false, false, true, false] := by decide +kernel

theorem chunk38 : R [false, true, true, false, false, true, false] := by decide +kernel

theorem chunk39 : R [true, true, true, false, false, true, false] := by decide +kernel

theorem chunk40 : R [false, false, false, true, false, true, false] := by decide +kernel

theorem chunk41 : R [true, false, false, true, false, true, false] := by decide +kernel

theorem chunk42 : R [false, true, false, true, false, true, false] := by decide +kernel

theorem chunk43 : R [true, true, false, true, false, true, false] := by decide +kernel

theorem chunk44 : R [false, false, true, true, false, true, false] := by decide +kernel

theorem chunk45 : R [true, false, true, true, false, true, false] := by decide +kernel

theorem chunk46 : R [false, true, true, true, false, true, false] := by decide +kernel

theorem chunk47 : R [true, true, true, true, false, true, false] := by decide +kernel

theorem chunk48 : R [false, false, false, false, true, true, false] := by decide +kernel

theorem chunk49 : R [true, false, false, false, true, true, false] := by decide +kernel

theorem chunk50 : R [false, true, false, false, true, true, false] := by decide +kernel

theorem chunk51 : R [true, true, false, false, true, true, false] := by decide +kernel

theorem chunk52 : R [false, false, true, false, true, true, false] := by decide +kernel

theorem chunk53 : R [true, false, true, false, true, true, false] := by decide +kernel

theorem chunk54 : R [false, true, true, false, true, true, false] := by decide +kernel

theorem chunk55 : R [true, true, true, false, true, true, false] := by decide +kernel

theorem chunk56 : R [false, false, false, true, true, true, false] := by decide +kernel

theorem chunk57 : R [true, false, false, true, true, true, false] := by decide +kernel

theorem chunk58 : R [false, true, false, true, true, true, false] := by decide +kernel

theorem chunk59 : R [true, true, false, true, true, true, false] := by decide +kernel

theorem chunk60 : R [false, false, true, true, true, true, false] := by decide +kernel

theorem chunk61 : R [true, false, true, true, true, true, false] := by decide +kernel

theorem chunk62 : R [false, true, true, true, true, true, false] := by decide +kernel

theorem chunk63 : R [true, true, true, true, true, true, false] := by decide +kernel

theorem chunk64 : R [false, false, false, false, false, false, true] := by decide +kernel

theorem chunk65 : R [true, false, false, false, false, false, true] := by decide +kernel

theorem chunk66 : R [false, true, false, false, false, false, true] := by decide +kernel

theorem chunk67 : R [true, true, false, false, false, false, true] := by decide +kernel

theorem chunk68 : R [false, false, true, false, false, false, true] := by decide +kernel

theorem chunk69 : R [true, false, true, false, false, false, true] := by decide +kernel

theorem chunk70 : R [false, true, true, false, false, false, true] := by decide +kernel

theorem chunk71 : R [true, true, true, false, false, false, true] := by decide +kernel

theorem chunk72 : R [false, false, false, true, false, false, true] := by decide +kernel

theorem chunk73 : R [true, false, false, true, false, false, true] := by decide +kernel

theorem chunk74 : R [false, true, false, true, false, false, true] := by decide +kernel

theorem chunk75 : R [true, true, false, true, false, false, true] := by decide +kernel

theorem chunk76 : R [false, false, true, true, false, false, true] := by decide +kernel

theorem chunk77 : R [true, false, true, true, false, false, true] := by decide +kernel

theorem chunk78 : R [false, true, true, true, false, false, true] := by decide +kernel

theorem chunk79 : R [true, true, true, true, false, false, true] := by decide +kernel

theorem chunk80 : R [false, false, false, false, true, false, true] := by decide +kernel

theorem chunk81 : R [true, false, false, false, true, false, true] := by decide +kernel

theorem chunk82 : R [false, true, false, false, true, false, true] := by decide +kernel

theorem chunk83 : R [true, true, false, false, true, false, true] := by decide +kernel

theorem chunk84 : R [false, false, true, false, true, false, true] := by decide +kernel

theorem chunk85 : R [true, false, true, false, true, false, true] := by decide +kernel

theorem chunk86 : R [false, true, true, false, true, false, true] := by decide +kernel

theorem chunk87 : R [true, true, true, false, true, false, true] := by decide +kernel

theorem chunk88 : R [false, false, false, true, true, false, true] := by decide +kernel

theorem chunk89 : R [true, false, false, true, true, false, true] := by decide +kernel

theorem chunk90 : R [false, true, false, true, true, false, true] := by decide +kernel

theorem chunk91 : R [true, true, false, true, true, false, true] := by decide +kernel

theorem chunk92 : R [false, false, true, true, true, false, true] := by decide +kernel

theorem chunk93 : R [true, false, true, true, true, false, true] := by decide +kernel

theorem chunk94 : R [false, true, true, true, true, false, true] := by decide +kernel

theorem chunk95 : R [true, true, true, true, true, false, true] := by decide +kernel

theorem chunk96 : R [false, false, false, false, false, true, true] := by decide +kernel

theorem chunk97 : R [true, false, false, false, false, true, true] := by decide +kernel

theorem chunk98 : R [false, true, false, false, false, true, true] := by decide +kernel

theorem chunk99 : R [true, true, false, false, false, true, true] := by decide +kernel

theorem chunk100 : R [false, false, true, false, false, true, true] := by decide +kernel

theorem chunk101 : R [true, false, true, false, false, true, true] := by decide +kernel

theorem chunk102 : R [false, true, true, false, false, true, true] := by decide +kernel

theorem chunk103 : R [true, true, true, false, false, true, true] := by decide +kernel

theorem chunk104 : R [false, false, false, true, false, true, true] := by decide +kernel

theorem chunk105 : R [true, false, false, true, false, true, true] := by decide +kernel

theorem chunk106 : R [false, true, false, true, false, true, true] := by decide +kernel

theorem chunk107 : R [true, true, false, true, false, true, true] := by decide +kernel

theorem chunk108 : R [false, false, true, true, false, true, true] := by decide +kernel

theorem chunk109 : R [true, false, true, true, false, true, true] := by decide +kernel

theorem chunk110 : R [false, true, true, true, false, true, true] := by decide +kernel

theorem chunk111 : R [true, true, true, true, false, true, true] := by decide +kernel

theorem chunk112 : R [false, false, false, false, true, true, true] := by decide +kernel

theorem chunk113 : R [true, false, false, false, true, true, true] := by decide +kernel

theorem chunk114 : R [false, true, false, false, true, true, true] := by decide +kernel

theorem chunk115 : R [true, true, false, false, true, true, true] := by decide +kernel

theorem chunk116 : R [false, false, true, false, true, true, true] := by decide +kernel

theorem chunk117 : R [true, false, true, false, true, true, true] := by decide +kernel

theorem chunk118 : R [false, true, true, false, true, true, true] := by decide +kernel

theorem chunk119 : R [true, true, true, false, true, true, true] := by decide +kernel

theorem chunk120 : R [false, false, false, true, true, true, true] := by decide +kernel

theorem chunk121 : R [true, false, false, true, true, true, true] := by decide +kernel

theorem chunk122 : R [false, true, false, true, true, true, true] := by decide +kernel

theorem chunk123 : R [true, true, false, true, true, true, true] := by decide +kernel

theorem chunk124 : R [false, false, true, true, true, true, true] := by decide +kernel

theorem chunk125 : R [true, false, true, true, true, true, true] := by decide +kernel

theorem chunk126 : R [false, true, true, true, true, true, true] := by decide +kernel

theorem chunk127 : R [true, true, true, true, true, true, true] := by decide +kernel

set_option maxRecDepth 100000 in
theorem allBitsK : allBits 7 = [[false, false, false, false, false, false, false], [true, false, false, false, false, false, false], [false, true, false, false, false, false, false], [true, true, false, false, false, false, false], [false, false, true, false, false, false, false], [true, false, true, false, false, false, false], [false, true, true, false, false, false, false], [true, true, true, false, false, false, false], [false, false, false, true, false, false, false], [true, false, false, true, false, false, false], [false, true, false, true, false, false, false], [true, true, false, true, false, false, false], [false, false, true, true, false, false, false], [true, false, true, true, false, false, false], [false, true, true, true, false, false, false], [true, true, true, true, false, false, false], [false, false, false, false, true, false, false], [true, false, false, false, true, false, false], [false, true, false, false, true, false, false], [true, true, false, false, true, false, false], [false, false, true, false, true, false, false], [true, false, true, false, true, false, false], [false, true, true, false, true, false, false], [true, true, true, false, true, false, false], [false, false, false, true, true, false, false], [true, false, false, true, true, false, false], [false, true, false, true, true, false, false], [true, true, false, true, true, false, false], [false, false, true, true, true, false, false], [true, false, true, true, true, false, false], [false, true, true, true, true, false, false], [true, true, true, true, true, false, false], [false, false, false, false, false, true, false], [true, false, false, false, false, true, false], [false, true, false, false, false, true, false], [true, true, false, false, false, true, false], [false, false, true, false, false, true, false], [true, false, true, false, false, true, false], [false, true, true, false, false, true, false], [true, true, true, false, false, true, false], [false, false, false, true, false, true, false], [true, false, false, true, false, true, false], [false, true, false, true, false, true, false], [true, true, false, true, false, true, false], [false, false, true, true, false, true, false], [true, false, true, true, false, true, false], [false, true, true, true, false, true, false], [true, true, true, true, false, true, false], [false, false, false, false, true, true, false], [true, false, false, false, true, true, false], [false, true, false, false, true, true, false], [true, true, false, false, true, true, false], [false, false, true, false, true, true, false], [true, false, true, false, true, true, false], [false, true, true, false, true, true, false], [true, true, true, false, true, true, false], [false, false, false, true, true, true, false], [true, false, false, true, true, true, false], [false, true, false, true, true, true, false], [true, true, false, true, true, true, false], [false, false, true, true, true, true, false], [true, false, true, true, true, true, false], [false, true, true, true, true, true, false], [true, true, true, true, true, true, false], [false, false, false, false, false, false, true], [true, false, false, false, false, false, true], [false, true, false, false, false, false, true], [true, true, false, false, false, false, true], [false, false, true, false, false, false, true], [true, false, true, false, false, false, true], [false, true, true, false, false, false, true], [true, true, true, false, false, false, true], [false, false, false, true, false, false, true], [true, false, false, true, false, false, true], [false, true, false, true, false, false, true], [true, true, false, true, false, false, true], [false, false, true, true, false, false, true], [true, false, true, true, false, false, true], [false, true, true, true, false, false, true], [true, true, true, true, false, false, true], [false, false, false, false, true, false, true], [true, false, false, false, true, false, true], [false, true, false, false, true, false, true], [true, true, false, false, true, false, true], [false, false, true, false, true, false, true], [true, false, true, false, true, false, true], [false, true, true, false, true, false, true], [true, true, true, false, true, false, true], [false, false, false, true, true, false, true], [true, false, false, true, true, false, true], [false, true, false, true, true, false, true], [true, true, false, true, true, false, true], [false, false, true, true, true, false, true], [true, false, true, true, true, false, true], [false, true, true, true, true, false, true], [true, true, true, true, true, false, true], [false, false, false, false, false, true, true], [true, false, false, false, false, true, true], [false, true, false, false, false, true, true], [true, true, false, false, false, true, true], [false, false, true, false, false, true, true], [true, false, true, false, false, true, true], [false, true, true, false, false, true, true], [true, true, true, false, false, true, true], [false, false, false, true, false, true, true], [true, false, false, true, false, true, true], [false, true, false, true, false, true, true], [true, true, false, true, false, true, true], [false, false, true, true, false, true, true], [true, false, true, true, false, true, true], [false, true, true, true, false, true, true], [true, true, true, true, false, true, true], [false, false, false, false, true, true, true], [true, false, false, false, true, true, true], [false, true, false, false, true, true, true], [true, true, false, false, true, true, true], [false, false, true, false, true, true, true], [true, false, true, false, true, true, true], [false, true, true, false, true, true, true], [true, true, true, false, true, true, true], [false, false, false, true, true, true, true], [true, false, false, true, true, true, true], [false, true, false, true, true, true, true], [true, true, false, true, true, true, true], [false, false, true, true, true, true, true], [true, false, true, true, true, true, true], [false, true, true, true, true, true, true], [true, true, true, true, true, true, true]] := by decide +kernel

set_option maxRecDepth 100000 in
theorem all_chunks : ∀ p ∈ allBits 7, R p := by
  rw [allBitsK]
  exact List.forall_mem_cons.2 ⟨chunk0, List.forall_mem_cons.2 ⟨chunk1, List.forall_mem_cons.2 ⟨chunk2, List.forall_mem_cons.2 ⟨chunk3, List.forall_mem_cons.2 ⟨chunk4, List.forall_mem_cons.2 ⟨chunk5, List.forall_mem_cons.2 ⟨chunk6, List.forall_mem_cons.2 ⟨chunk7, List.forall_mem_cons.2 ⟨chunk8, List.forall_mem_cons.2 ⟨chunk9, List.forall_mem_cons.2 ⟨chunk10, List.forall_mem_cons.2 ⟨chunk11, List.forall_mem_cons.2 ⟨chunk12, List.forall_mem_cons.2 ⟨chunk13, List.forall_mem_cons.2 ⟨chunk14, List.forall_mem_cons.2 ⟨chunk15, List.forall_mem_cons.2 ⟨chunk16, List.forall_mem_cons.2 ⟨chunk17, List.forall_mem_cons.2 ⟨chunk18, List.forall_mem_cons.2 ⟨chunk19, List.forall_mem_cons.2 ⟨chunk20, List.forall_mem_cons.2 ⟨chunk21, List.forall_mem_cons.2 ⟨chunk22, List.forall_mem_cons.2 ⟨chunk23, List.forall_mem_cons.2 ⟨chunk24, List.forall_mem_cons.2 ⟨chunk25, List.forall_mem_cons.2 ⟨chunk26, List.forall_mem_cons.2 ⟨chunk27, List.forall_mem_cons.2 ⟨chunk28, List.forall_mem_cons.2 ⟨chunk29, List.forall_mem_cons.2 ⟨chunk30, List.forall_mem_cons.2 ⟨chunk31, List.forall_mem_cons.2 ⟨chunk32, List.forall_mem_cons.2 ⟨chunk33, List.forall_mem_cons.2 ⟨chunk34, List.forall_mem_cons.2 ⟨chunk35, List.forall_mem_cons.2 ⟨chunk36, List.forall_mem_cons.2 ⟨chunk37, List.forall_mem_cons.2 ⟨chunk38, List.forall_mem_cons.2 ⟨chunk39, List.forall_mem_cons.2 ⟨chunk40, List.forall_mem_cons.2 ⟨chunk41, List.forall_mem_cons.2 ⟨chunk42, List.forall_mem_cons.2 ⟨chunk43, List.forall_mem_cons.2 ⟨chunk44, List.forall_mem_cons.2 ⟨chunk45, List.forall_mem_cons.2 ⟨chunk46, List.forall_mem_cons.2 ⟨chunk47, List.forall_mem_cons.2 ⟨chunk48, List.forall_mem_cons.2 ⟨chunk49, List.forall_mem_cons.2 ⟨chunk50, List.forall_mem_cons.2 ⟨chunk51, List.forall_mem_cons.2 ⟨chunk52, List.forall_mem_cons.2 ⟨chunk53, List.forall_mem_cons.2 ⟨chunk54, List.forall_mem_cons.2 ⟨chunk55, List.forall_mem_cons.2 ⟨chunk56, List.forall_mem_cons.2 ⟨chunk57, List.forall_mem_cons.2 ⟨chunk58, List.forall_mem_cons.2 ⟨chunk59, List.forall_mem_cons.2 ⟨chunk60, List.forall_mem_cons.2 ⟨chunk61, List.forall_mem_cons.2 ⟨chunk62, List.forall_mem_cons.2 ⟨chunk63, List.forall_mem_cons.2 ⟨chunk64, List.forall_mem_cons.2 ⟨chunk65, List.forall_mem_cons.2 ⟨chunk66, List.forall_mem_cons.2 ⟨chunk67, List.forall_mem_cons.2 ⟨chunk68, List.forall_mem_cons.2 ⟨chunk69, List.forall_mem_cons.2 ⟨chunk70, List.forall_mem_cons.2 ⟨chunk71, List.forall_mem_cons.2 ⟨chunk72, List.forall_mem_cons.2 ⟨chunk73, List.forall_mem_cons.2 ⟨chunk74, List.forall_mem_cons.2 ⟨chunk75, List.forall_mem_cons.2 ⟨chunk76, List.forall_mem_cons.2 ⟨chunk77, List.forall_mem_cons.2 ⟨chunk78, List.forall_mem_cons.2 ⟨chunk79, List.forall_mem_cons.2 ⟨chunk80, List.forall_mem_cons.2 ⟨chunk81, List.forall_mem_cons.2 ⟨chunk82, List.forall_mem_cons.2 ⟨chunk83, List.forall_mem_cons.2 ⟨chunk84, List.forall_mem_cons.2 ⟨chunk85, List.forall_mem_cons.2 ⟨chunk86, List.forall_mem_cons.2 ⟨chunk87, List.forall_mem_cons.2 ⟨chunk88, List.forall_mem_cons.2 ⟨chunk89, List.forall_mem_cons.2 ⟨chunk90, List.forall_mem_cons.2 ⟨chunk91, List.forall_mem_cons.2 ⟨chunk92, List.forall_mem_cons.2 ⟨chunk93, List.forall_mem_cons.2 ⟨chunk94, List.forall_mem_cons.2 ⟨chunk95, List.forall_mem_cons.2 ⟨chunk96, List.forall_mem_cons.2 ⟨chunk97, List.forall_mem_cons.2 ⟨chunk98, List.forall_mem_cons.2 ⟨chunk99, List.forall_mem_cons.2 ⟨chunk100, List.forall_mem_cons.2 ⟨chunk101, List.forall_mem_cons.2 ⟨chunk102, List.forall_mem_cons.2 ⟨chunk103, List.forall_mem_cons.2 ⟨chunk104, List.forall_mem_cons.2 ⟨chunk105, List.forall_mem_cons.2 ⟨chunk106, List.forall_mem_cons.2 ⟨chunk107, List.forall_mem_cons.2 ⟨chunk108, List.forall_mem_cons.2 ⟨chunk109, List.forall_mem_cons.2 ⟨chunk110, List.forall_mem_cons.2 ⟨chunk111, List.forall_mem_cons.2 ⟨chunk112, List.forall_mem_cons.2 ⟨chunk113, List.forall_mem_cons.2 ⟨chunk114, List.forall_mem_cons.2 ⟨chunk115, List.forall_mem_cons.2 ⟨chunk116, List.forall_mem_cons.2 ⟨chunk117, List.forall_mem_cons.2 ⟨chunk118, List.forall_mem_cons.2 ⟨chunk119, List.forall_mem_cons.2 ⟨chunk120, List.forall_mem_cons.2 ⟨chunk121, List.forall_mem_cons.2 ⟨chunk122, List.forall_mem_cons.2 ⟨chunk123, List.forall_mem_cons.2 ⟨chunk124, List.forall_mem_cons.2 ⟨chunk125, List.forall_mem_cons.2 ⟨chunk126, List.forall_mem_cons.2 ⟨chunk127, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem Q_of_length (b : List Bool) (hb : b.length = 13) (hne : b ≠ List.replicate 13 true) :
    Q b := by
  have hp : (b.take 7).length = 7 := by simp [hb]
  have hs : (b.drop 7).length = 6 := by simp [hb]
  have h1 : b.take 7 ∈ allBits 7 := by have := mem_allBits (b.take 7); rwa [hp] at this
  have h2 : b.drop 7 ∈ allBits 6 := by have := mem_allBits (b.drop 7); rwa [hs] at this
  have h := all_chunks (b.take 7) h1 (b.drop 7) h2
  rw [List.take_append_drop] at h
  exact h hne

theorem ofBits_replicate : (ofBits (List.replicate 13 true) : Finset (Fin 13)) = Finset.univ := by
  decide +kernel

theorem dist_lt (x y : Fin 13) : G.dist x y < 4 := by
  rw [dist_eq]; have := D_le x y; omega

theorem not_isMResolving (W : Finset (Fin 13)) (hW : W ≠ Finset.univ) : ¬ IsMResolving G W := by
  set b := List.ofFn (fun i : Fin 13 => decide (i ∈ W)) with hbdef
  have hWb : W = ofBits b := eq_ofBits W
  have hb : b.length = 13 := by simp [hbdef]
  have hne : b ≠ List.replicate 13 true := by
    intro h; apply hW; rw [hWb, h, ofBits_replicate]
  obtain ⟨u, v, huv, h⟩ := Q_of_length b hb hne
  rw [hWb]
  exact not_isMResolving_of_counts G _ u v huv 4 dist_lt (by simpa only [dist_eq] using h)

theorem univ_counts : ∀ u v : Fin 13, u ≠ v → ∃ d, d < 4 ∧
    ((Finset.univ : Finset (Fin 13)).filter (fun w => D u w = d)).card ≠
    ((Finset.univ : Finset (Fin 13)).filter (fun w => D v w = d)).card := by
  decide +kernel

theorem isMResolving_univ : IsMResolving G Finset.univ := by
  apply isMResolving_of_counts
  intro u v huv
  obtain ⟨d, -, hd⟩ := univ_counts u v huv
  exact ⟨d, by simpa only [dist_eq] using hd⟩

theorem mdim_eq : mdim G = 13 := by
  apply le_antisymm
  · calc mdim G ≤ ((Finset.univ : Finset (Fin 13)).card : ℕ∞) :=
          iInf₂_le (f := fun (W : Finset (Fin 13)) (_ : IsMResolving G W) => (W.card : ℕ∞))
            Finset.univ isMResolving_univ
      _ = 13 := by simp
  · refine le_iInf₂ (fun W hW => ?_)
    by_cases h : W = Finset.univ
    · subst h; simp
    · exact absurd hW (not_isMResolving W h)

end MultisetDim.Graph13
