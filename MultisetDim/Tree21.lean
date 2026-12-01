module

public import MultisetDim.Tree21Part0
public import MultisetDim.Tree21Part1
public import MultisetDim.Tree21Part2
public import MultisetDim.Tree21Part3
public import MultisetDim.Counting

@[expose] public section

/-!
# No proper subset of `V(G)` is m-resolving, so `mdim G = 21`

The decision-tree certificate (`MultisetDim.Tree`): the subtrees below depth 7 are checked in
`Tree21Part*`; here they are glued with `Tree.good_node`.
-/

set_option linter.unusedSectionVars false

namespace MultisetDim.Graph21

theorem g_001001 : Tree.Good D 269317 1028 :=
  Tree.good_node' D 269317 1028 19 793605 525316 (by decide) (by decide) (by decide) (by decide) g_0010010 g_0010011

theorem g_00100 : Tree.Good D 269313 1024 :=
  Tree.good_node' D 269313 1024 2 269317 1028 (by decide) (by decide) (by decide) (by decide) g_001000 g_001001

theorem g_001010 : Tree.Good D 269317 263168 :=
  Tree.good_node' D 269317 263168 19 793605 787456 (by decide) (by decide) (by decide) (by decide) g_0010100 g_0010101

theorem g_001011 : Tree.Good D 269317 263172 :=
  Tree.good_node' D 269317 263172 19 793605 787460 (by decide) (by decide) (by decide) (by decide) g_0010110 g_0010111

theorem g_00101 : Tree.Good D 269313 263168 :=
  Tree.good_node' D 269313 263168 2 269317 263172 (by decide) (by decide) (by decide) (by decide) g_001010 g_001011

theorem g_0010 : Tree.Good D 7169 1024 :=
  Tree.good_node' D 7169 1024 18 269313 263168 (by decide) (by decide) (by decide) (by decide) g_00100 g_00101

theorem g_001100 : Tree.Good D 269317 1025 :=
  Tree.good_node' D 269317 1025 19 793605 525313 (by decide) (by decide) (by decide) (by decide) g_0011000 g_0011001

theorem g_00110 : Tree.Good D 269313 1025 :=
  Tree.good_node' D 269313 1025 2 269317 1029 (by decide) (by decide) (by decide) (by decide) g_001100 g_001101

theorem g_001110 : Tree.Good D 269317 263169 :=
  Tree.good_node' D 269317 263169 19 793605 787457 (by decide) (by decide) (by decide) (by decide) g_0011100 g_0011101

theorem g_001111 : Tree.Good D 269317 263173 :=
  Tree.good_node' D 269317 263173 19 793605 787461 (by decide) (by decide) (by decide) (by decide) g_0011110 g_0011111

theorem g_00111 : Tree.Good D 269313 263169 :=
  Tree.good_node' D 269313 263169 2 269317 263173 (by decide) (by decide) (by decide) (by decide) g_001110 g_001111

theorem g_0011 : Tree.Good D 7169 1025 :=
  Tree.good_node' D 7169 1025 18 269313 263169 (by decide) (by decide) (by decide) (by decide) g_00110 g_00111

theorem g_001 : Tree.Good D 7168 1024 :=
  Tree.good_node' D 7168 1024 0 7169 1025 (by decide) (by decide) (by decide) (by decide) g_0010 g_0011

theorem g_00 : Tree.Good D 6144 0 :=
  Tree.good_node' D 6144 0 10 7168 1024 (by decide) (by decide) (by decide) (by decide) g_000 g_001

theorem g_010000 : Tree.Good D 269317 2048 :=
  Tree.good_node' D 269317 2048 19 793605 526336 (by decide) (by decide) (by decide) (by decide) g_0100000 g_0100001

theorem g_010001 : Tree.Good D 269317 2052 :=
  Tree.good_node' D 269317 2052 19 793605 526340 (by decide) (by decide) (by decide) (by decide) g_0100010 g_0100011

theorem g_01000 : Tree.Good D 269313 2048 :=
  Tree.good_node' D 269313 2048 2 269317 2052 (by decide) (by decide) (by decide) (by decide) g_010000 g_010001

theorem g_010011 : Tree.Good D 269317 264196 :=
  Tree.good_node' D 269317 264196 19 793605 788484 (by decide) (by decide) (by decide) (by decide) g_0100110 g_0100111

theorem g_01001 : Tree.Good D 269313 264192 :=
  Tree.good_node' D 269313 264192 2 269317 264196 (by decide) (by decide) (by decide) (by decide) g_010010 g_010011

theorem g_0100 : Tree.Good D 7169 2048 :=
  Tree.good_node' D 7169 2048 18 269313 264192 (by decide) (by decide) (by decide) (by decide) g_01000 g_01001

theorem g_010100 : Tree.Good D 269317 2049 :=
  Tree.good_node' D 269317 2049 19 793605 526337 (by decide) (by decide) (by decide) (by decide) g_0101000 g_0101001

theorem g_010101 : Tree.Good D 269317 2053 :=
  Tree.good_node' D 269317 2053 19 793605 526341 (by decide) (by decide) (by decide) (by decide) g_0101010 g_0101011

theorem g_01010 : Tree.Good D 269313 2049 :=
  Tree.good_node' D 269313 2049 2 269317 2053 (by decide) (by decide) (by decide) (by decide) g_010100 g_010101

theorem g_010110 : Tree.Good D 269317 264193 :=
  Tree.good_node' D 269317 264193 19 793605 788481 (by decide) (by decide) (by decide) (by decide) g_0101100 g_0101101

theorem g_01011 : Tree.Good D 269313 264193 :=
  Tree.good_node' D 269313 264193 2 269317 264197 (by decide) (by decide) (by decide) (by decide) g_010110 g_010111

theorem g_0101 : Tree.Good D 7169 2049 :=
  Tree.good_node' D 7169 2049 18 269313 264193 (by decide) (by decide) (by decide) (by decide) g_01010 g_01011

theorem g_010 : Tree.Good D 7168 2048 :=
  Tree.good_node' D 7168 2048 0 7169 2049 (by decide) (by decide) (by decide) (by decide) g_0100 g_0101

theorem g_011000 : Tree.Good D 269317 3072 :=
  Tree.good_node' D 269317 3072 19 793605 527360 (by decide) (by decide) (by decide) (by decide) g_0110000 g_0110001

theorem g_011001 : Tree.Good D 269317 3076 :=
  Tree.good_node' D 269317 3076 19 793605 527364 (by decide) (by decide) (by decide) (by decide) g_0110010 g_0110011

theorem g_01100 : Tree.Good D 269313 3072 :=
  Tree.good_node' D 269313 3072 2 269317 3076 (by decide) (by decide) (by decide) (by decide) g_011000 g_011001

theorem g_011011 : Tree.Good D 269317 265220 :=
  Tree.good_node' D 269317 265220 19 793605 789508 (by decide) (by decide) (by decide) (by decide) g_0110110 g_0110111

theorem g_01101 : Tree.Good D 269313 265216 :=
  Tree.good_node' D 269313 265216 2 269317 265220 (by decide) (by decide) (by decide) (by decide) g_011010 g_011011

theorem g_0110 : Tree.Good D 7169 3072 :=
  Tree.good_node' D 7169 3072 18 269313 265216 (by decide) (by decide) (by decide) (by decide) g_01100 g_01101

theorem g_011100 : Tree.Good D 269317 3073 :=
  Tree.good_node' D 269317 3073 19 793605 527361 (by decide) (by decide) (by decide) (by decide) g_0111000 g_0111001

theorem g_011101 : Tree.Good D 269317 3077 :=
  Tree.good_node' D 269317 3077 19 793605 527365 (by decide) (by decide) (by decide) (by decide) g_0111010 g_0111011

theorem g_01110 : Tree.Good D 269313 3073 :=
  Tree.good_node' D 269313 3073 2 269317 3077 (by decide) (by decide) (by decide) (by decide) g_011100 g_011101

theorem g_011110 : Tree.Good D 269317 265217 :=
  Tree.good_node' D 269317 265217 19 793605 789505 (by decide) (by decide) (by decide) (by decide) g_0111100 g_0111101

theorem g_01111 : Tree.Good D 269313 265217 :=
  Tree.good_node' D 269313 265217 2 269317 265221 (by decide) (by decide) (by decide) (by decide) g_011110 g_011111

theorem g_0111 : Tree.Good D 7169 3073 :=
  Tree.good_node' D 7169 3073 18 269313 265217 (by decide) (by decide) (by decide) (by decide) g_01110 g_01111

theorem g_011 : Tree.Good D 7168 3072 :=
  Tree.good_node' D 7168 3072 0 7169 3073 (by decide) (by decide) (by decide) (by decide) g_0110 g_0111

theorem g_01 : Tree.Good D 6144 2048 :=
  Tree.good_node' D 6144 2048 10 7168 3072 (by decide) (by decide) (by decide) (by decide) g_010 g_011

theorem g_0 : Tree.Good D 4096 0 :=
  Tree.good_node' D 4096 0 11 6144 2048 (by decide) (by decide) (by decide) (by decide) g_00 g_01

theorem g_100000 : Tree.Good D 269317 4096 :=
  Tree.good_node' D 269317 4096 19 793605 528384 (by decide) (by decide) (by decide) (by decide) g_1000000 g_1000001

theorem g_100001 : Tree.Good D 269317 4100 :=
  Tree.good_node' D 269317 4100 19 793605 528388 (by decide) (by decide) (by decide) (by decide) g_1000010 g_1000011

theorem g_10000 : Tree.Good D 269313 4096 :=
  Tree.good_node' D 269313 4096 2 269317 4100 (by decide) (by decide) (by decide) (by decide) g_100000 g_100001

theorem g_100011 : Tree.Good D 269317 266244 :=
  Tree.good_node' D 269317 266244 19 793605 790532 (by decide) (by decide) (by decide) (by decide) g_1000110 g_1000111

theorem g_10001 : Tree.Good D 269313 266240 :=
  Tree.good_node' D 269313 266240 2 269317 266244 (by decide) (by decide) (by decide) (by decide) g_100010 g_100011

theorem g_1000 : Tree.Good D 7169 4096 :=
  Tree.good_node' D 7169 4096 18 269313 266240 (by decide) (by decide) (by decide) (by decide) g_10000 g_10001

theorem g_100100 : Tree.Good D 269317 4097 :=
  Tree.good_node' D 269317 4097 19 793605 528385 (by decide) (by decide) (by decide) (by decide) g_1001000 g_1001001

theorem g_100101 : Tree.Good D 269317 4101 :=
  Tree.good_node' D 269317 4101 19 793605 528389 (by decide) (by decide) (by decide) (by decide) g_1001010 g_1001011

theorem g_10010 : Tree.Good D 269313 4097 :=
  Tree.good_node' D 269313 4097 2 269317 4101 (by decide) (by decide) (by decide) (by decide) g_100100 g_100101

theorem g_100110 : Tree.Good D 269317 266241 :=
  Tree.good_node' D 269317 266241 19 793605 790529 (by decide) (by decide) (by decide) (by decide) g_1001100 g_1001101

theorem g_10011 : Tree.Good D 269313 266241 :=
  Tree.good_node' D 269313 266241 2 269317 266245 (by decide) (by decide) (by decide) (by decide) g_100110 g_100111

theorem g_1001 : Tree.Good D 7169 4097 :=
  Tree.good_node' D 7169 4097 18 269313 266241 (by decide) (by decide) (by decide) (by decide) g_10010 g_10011

theorem g_100 : Tree.Good D 7168 4096 :=
  Tree.good_node' D 7168 4096 0 7169 4097 (by decide) (by decide) (by decide) (by decide) g_1000 g_1001

theorem g_101000 : Tree.Good D 269317 5120 :=
  Tree.good_node' D 269317 5120 19 793605 529408 (by decide) (by decide) (by decide) (by decide) g_1010000 g_1010001

theorem g_101001 : Tree.Good D 269317 5124 :=
  Tree.good_node' D 269317 5124 19 793605 529412 (by decide) (by decide) (by decide) (by decide) g_1010010 g_1010011

theorem g_10100 : Tree.Good D 269313 5120 :=
  Tree.good_node' D 269313 5120 2 269317 5124 (by decide) (by decide) (by decide) (by decide) g_101000 g_101001

theorem g_101011 : Tree.Good D 269317 267268 :=
  Tree.good_node' D 269317 267268 19 793605 791556 (by decide) (by decide) (by decide) (by decide) g_1010110 g_1010111

theorem g_10101 : Tree.Good D 269313 267264 :=
  Tree.good_node' D 269313 267264 2 269317 267268 (by decide) (by decide) (by decide) (by decide) g_101010 g_101011

theorem g_1010 : Tree.Good D 7169 5120 :=
  Tree.good_node' D 7169 5120 18 269313 267264 (by decide) (by decide) (by decide) (by decide) g_10100 g_10101

theorem g_101100 : Tree.Good D 269317 5121 :=
  Tree.good_node' D 269317 5121 19 793605 529409 (by decide) (by decide) (by decide) (by decide) g_1011000 g_1011001

theorem g_101101 : Tree.Good D 269317 5125 :=
  Tree.good_node' D 269317 5125 19 793605 529413 (by decide) (by decide) (by decide) (by decide) g_1011010 g_1011011

theorem g_10110 : Tree.Good D 269313 5121 :=
  Tree.good_node' D 269313 5121 2 269317 5125 (by decide) (by decide) (by decide) (by decide) g_101100 g_101101

theorem g_101110 : Tree.Good D 269317 267265 :=
  Tree.good_node' D 269317 267265 19 793605 791553 (by decide) (by decide) (by decide) (by decide) g_1011100 g_1011101

theorem g_10111 : Tree.Good D 269313 267265 :=
  Tree.good_node' D 269313 267265 2 269317 267269 (by decide) (by decide) (by decide) (by decide) g_101110 g_101111

theorem g_1011 : Tree.Good D 7169 5121 :=
  Tree.good_node' D 7169 5121 18 269313 267265 (by decide) (by decide) (by decide) (by decide) g_10110 g_10111

theorem g_101 : Tree.Good D 7168 5120 :=
  Tree.good_node' D 7168 5120 0 7169 5121 (by decide) (by decide) (by decide) (by decide) g_1010 g_1011

theorem g_10 : Tree.Good D 6144 4096 :=
  Tree.good_node' D 6144 4096 10 7168 5120 (by decide) (by decide) (by decide) (by decide) g_100 g_101

theorem g_111000 : Tree.Good D 269317 7168 :=
  Tree.good_node' D 269317 7168 19 793605 531456 (by decide) (by decide) (by decide) (by decide) g_1110000 g_1110001

theorem g_111001 : Tree.Good D 269317 7172 :=
  Tree.good_node' D 269317 7172 19 793605 531460 (by decide) (by decide) (by decide) (by decide) g_1110010 g_1110011

theorem g_11100 : Tree.Good D 269313 7168 :=
  Tree.good_node' D 269313 7168 2 269317 7172 (by decide) (by decide) (by decide) (by decide) g_111000 g_111001

theorem g_111010 : Tree.Good D 269317 269312 :=
  Tree.good_node' D 269317 269312 19 793605 793600 (by decide) (by decide) (by decide) (by decide) g_1110100 g_1110101

theorem g_111011 : Tree.Good D 269317 269316 :=
  Tree.good_node' D 269317 269316 19 793605 793604 (by decide) (by decide) (by decide) (by decide) g_1110110 g_1110111

theorem g_11101 : Tree.Good D 269313 269312 :=
  Tree.good_node' D 269313 269312 2 269317 269316 (by decide) (by decide) (by decide) (by decide) g_111010 g_111011

theorem g_1110 : Tree.Good D 7169 7168 :=
  Tree.good_node' D 7169 7168 18 269313 269312 (by decide) (by decide) (by decide) (by decide) g_11100 g_11101

theorem g_111100 : Tree.Good D 269317 7169 :=
  Tree.good_node' D 269317 7169 19 793605 531457 (by decide) (by decide) (by decide) (by decide) g_1111000 g_1111001

theorem g_111101 : Tree.Good D 269317 7173 :=
  Tree.good_node' D 269317 7173 19 793605 531461 (by decide) (by decide) (by decide) (by decide) g_1111010 g_1111011

theorem g_11110 : Tree.Good D 269313 7169 :=
  Tree.good_node' D 269313 7169 2 269317 7173 (by decide) (by decide) (by decide) (by decide) g_111100 g_111101

theorem g_111110 : Tree.Good D 269317 269313 :=
  Tree.good_node' D 269317 269313 19 793605 793601 (by decide) (by decide) (by decide) (by decide) g_1111100 g_1111101

theorem g_111111 : Tree.Good D 269317 269317 :=
  Tree.good_node' D 269317 269317 19 793605 793605 (by decide) (by decide) (by decide) (by decide) g_1111110 g_1111111

theorem g_11111 : Tree.Good D 269313 269313 :=
  Tree.good_node' D 269313 269313 2 269317 269317 (by decide) (by decide) (by decide) (by decide) g_111110 g_111111

theorem g_1111 : Tree.Good D 7169 7169 :=
  Tree.good_node' D 7169 7169 18 269313 269313 (by decide) (by decide) (by decide) (by decide) g_11110 g_11111

theorem g_111 : Tree.Good D 7168 7168 :=
  Tree.good_node' D 7168 7168 0 7169 7169 (by decide) (by decide) (by decide) (by decide) g_1110 g_1111

theorem g_11 : Tree.Good D 6144 6144 :=
  Tree.good_node' D 6144 6144 10 7168 7168 (by decide) (by decide) (by decide) (by decide) g_110 g_111

theorem g_1 : Tree.Good D 4096 4096 :=
  Tree.good_node' D 4096 4096 11 6144 6144 (by decide) (by decide) (by decide) (by decide) g_10 g_11

theorem g_root : Tree.Good D 0 0 :=
  Tree.good_node' D 0 0 12 4096 4096 (by decide) (by decide) (by decide) (by decide) g_0 g_1

theorem dist_lt (x y : Fin 21) : G.dist x y < 4 := by
  rw [dist_eq]; exact D_lt x y

theorem not_isMResolving (W : Finset (Fin 21)) (hW : W ≠ Finset.univ) : ¬ IsMResolving G W := by
  obtain ⟨u, v, huv, h⟩ := g_root W (fun w hw => by simp at hw) hW
  exact not_isMResolving_of_counts G W u v huv 4 dist_lt (fun d _ => by simpa only [dist_eq] using h d)

theorem univ_counts : ∀ u v : Fin 21, u ≠ v → ∃ d, d < 4 ∧
    ((Finset.univ : Finset (Fin 21)).filter (fun w => D u w = d)).card ≠
    ((Finset.univ : Finset (Fin 21)).filter (fun w => D v w = d)).card := by
  decide +kernel

theorem isMResolving_univ : IsMResolving G Finset.univ := by
  apply isMResolving_of_counts
  intro u v huv
  obtain ⟨d, -, hd⟩ := univ_counts u v huv
  exact ⟨d, by simpa only [dist_eq] using hd⟩

theorem mdim_eq : mdim G = 21 := by
  apply le_antisymm
  · calc mdim G ≤ ((Finset.univ : Finset (Fin 21)).card : ℕ∞) :=
          iInf₂_le (f := fun (W : Finset (Fin 21)) (_ : IsMResolving G W) => (W.card : ℕ∞))
            Finset.univ isMResolving_univ
      _ = 21 := by simp
  · refine le_iInf₂ (fun W hW => ?_)
    by_cases h : W = Finset.univ
    · subst h; simp
    · exact absurd hW (not_isMResolving W h)

end MultisetDim.Graph21
