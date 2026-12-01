module

public import MultisetDim.Tree15Part0
public import MultisetDim.Counting

@[expose] public section

/-!
# No proper subset of `V(G)` is m-resolving, so `mdim G = 15`

The decision-tree certificate (`MultisetDim.Tree`): the subtrees below depth 7 are checked in
`Tree15Part*`; here they are glued with `Tree.good_node`.
-/

set_option linter.unusedSectionVars false

namespace MultisetDim.Graph15

theorem g_000101 : Tree.Good D 6198 4100 :=
  Tree.good_node' D 6198 4100 14 22582 20484 (by decide) (by decide) (by decide) (by decide) g_0001010 g_0001011

theorem g_00010 : Tree.Good D 2102 4 :=
  Tree.good_node' D 2102 4 12 6198 4100 (by decide) (by decide) (by decide) (by decide) g_000100 g_000101

theorem g_000110 : Tree.Good D 6198 36 :=
  Tree.good_node' D 6198 36 14 22582 16420 (by decide) (by decide) (by decide) (by decide) g_0001100 g_0001101

theorem g_00011 : Tree.Good D 2102 36 :=
  Tree.good_node' D 2102 36 12 6198 4132 (by decide) (by decide) (by decide) (by decide) g_000110 g_000111

theorem g_0001 : Tree.Good D 2070 4 :=
  Tree.good_node' D 2070 4 5 2102 36 (by decide) (by decide) (by decide) (by decide) g_00010 g_00011

theorem g_000 : Tree.Good D 2066 0 :=
  Tree.good_node' D 2066 0 2 2070 4 (by decide) (by decide) (by decide) (by decide) g_0000 g_0001

theorem g_001001 : Tree.Good D 6198 4112 :=
  Tree.good_node' D 6198 4112 14 22582 20496 (by decide) (by decide) (by decide) (by decide) g_0010010 g_0010011

theorem g_00100 : Tree.Good D 2102 16 :=
  Tree.good_node' D 2102 16 12 6198 4112 (by decide) (by decide) (by decide) (by decide) g_001000 g_001001

theorem g_001010 : Tree.Good D 6198 48 :=
  Tree.good_node' D 6198 48 14 22582 16432 (by decide) (by decide) (by decide) (by decide) g_0010100 g_0010101

theorem g_00101 : Tree.Good D 2102 48 :=
  Tree.good_node' D 2102 48 12 6198 4144 (by decide) (by decide) (by decide) (by decide) g_001010 g_001011

theorem g_0010 : Tree.Good D 2070 16 :=
  Tree.good_node' D 2070 16 5 2102 48 (by decide) (by decide) (by decide) (by decide) g_00100 g_00101

theorem g_001101 : Tree.Good D 6198 4116 :=
  Tree.good_node' D 6198 4116 14 22582 20500 (by decide) (by decide) (by decide) (by decide) g_0011010 g_0011011

theorem g_00110 : Tree.Good D 2102 20 :=
  Tree.good_node' D 2102 20 12 6198 4116 (by decide) (by decide) (by decide) (by decide) g_001100 g_001101

theorem g_001110 : Tree.Good D 6198 52 :=
  Tree.good_node' D 6198 52 14 22582 16436 (by decide) (by decide) (by decide) (by decide) g_0011100 g_0011101

theorem g_00111 : Tree.Good D 2102 52 :=
  Tree.good_node' D 2102 52 12 6198 4148 (by decide) (by decide) (by decide) (by decide) g_001110 g_001111

theorem g_0011 : Tree.Good D 2070 20 :=
  Tree.good_node' D 2070 20 5 2102 52 (by decide) (by decide) (by decide) (by decide) g_00110 g_00111

theorem g_001 : Tree.Good D 2066 16 :=
  Tree.good_node' D 2066 16 2 2070 20 (by decide) (by decide) (by decide) (by decide) g_0010 g_0011

theorem g_00 : Tree.Good D 2050 0 :=
  Tree.good_node' D 2050 0 4 2066 16 (by decide) (by decide) (by decide) (by decide) g_000 g_001

theorem g_010000 : Tree.Good D 6198 2048 :=
  Tree.good_node' D 6198 2048 14 22582 18432 (by decide) (by decide) (by decide) (by decide) g_0100000 g_0100001

theorem g_010001 : Tree.Good D 6198 6144 :=
  Tree.good_node' D 6198 6144 14 22582 22528 (by decide) (by decide) (by decide) (by decide) g_0100010 g_0100011

theorem g_01000 : Tree.Good D 2102 2048 :=
  Tree.good_node' D 2102 2048 12 6198 6144 (by decide) (by decide) (by decide) (by decide) g_010000 g_010001

theorem g_010010 : Tree.Good D 6198 2080 :=
  Tree.good_node' D 6198 2080 14 22582 18464 (by decide) (by decide) (by decide) (by decide) g_0100100 g_0100101

theorem g_010011 : Tree.Good D 6198 6176 :=
  Tree.good_node' D 6198 6176 14 22582 22560 (by decide) (by decide) (by decide) (by decide) g_0100110 g_0100111

theorem g_01001 : Tree.Good D 2102 2080 :=
  Tree.good_node' D 2102 2080 12 6198 6176 (by decide) (by decide) (by decide) (by decide) g_010010 g_010011

theorem g_0100 : Tree.Good D 2070 2048 :=
  Tree.good_node' D 2070 2048 5 2102 2080 (by decide) (by decide) (by decide) (by decide) g_01000 g_01001

theorem g_010100 : Tree.Good D 6198 2052 :=
  Tree.good_node' D 6198 2052 14 22582 18436 (by decide) (by decide) (by decide) (by decide) g_0101000 g_0101001

theorem g_010101 : Tree.Good D 6198 6148 :=
  Tree.good_node' D 6198 6148 14 22582 22532 (by decide) (by decide) (by decide) (by decide) g_0101010 g_0101011

theorem g_01010 : Tree.Good D 2102 2052 :=
  Tree.good_node' D 2102 2052 12 6198 6148 (by decide) (by decide) (by decide) (by decide) g_010100 g_010101

theorem g_010110 : Tree.Good D 6198 2084 :=
  Tree.good_node' D 6198 2084 14 22582 18468 (by decide) (by decide) (by decide) (by decide) g_0101100 g_0101101

theorem g_010111 : Tree.Good D 6198 6180 :=
  Tree.good_node' D 6198 6180 14 22582 22564 (by decide) (by decide) (by decide) (by decide) g_0101110 g_0101111

theorem g_01011 : Tree.Good D 2102 2084 :=
  Tree.good_node' D 2102 2084 12 6198 6180 (by decide) (by decide) (by decide) (by decide) g_010110 g_010111

theorem g_0101 : Tree.Good D 2070 2052 :=
  Tree.good_node' D 2070 2052 5 2102 2084 (by decide) (by decide) (by decide) (by decide) g_01010 g_01011

theorem g_010 : Tree.Good D 2066 2048 :=
  Tree.good_node' D 2066 2048 2 2070 2052 (by decide) (by decide) (by decide) (by decide) g_0100 g_0101

theorem g_011000 : Tree.Good D 6198 2064 :=
  Tree.good_node' D 6198 2064 14 22582 18448 (by decide) (by decide) (by decide) (by decide) g_0110000 g_0110001

theorem g_011001 : Tree.Good D 6198 6160 :=
  Tree.good_node' D 6198 6160 14 22582 22544 (by decide) (by decide) (by decide) (by decide) g_0110010 g_0110011

theorem g_01100 : Tree.Good D 2102 2064 :=
  Tree.good_node' D 2102 2064 12 6198 6160 (by decide) (by decide) (by decide) (by decide) g_011000 g_011001

theorem g_011010 : Tree.Good D 6198 2096 :=
  Tree.good_node' D 6198 2096 14 22582 18480 (by decide) (by decide) (by decide) (by decide) g_0110100 g_0110101

theorem g_011011 : Tree.Good D 6198 6192 :=
  Tree.good_node' D 6198 6192 14 22582 22576 (by decide) (by decide) (by decide) (by decide) g_0110110 g_0110111

theorem g_01101 : Tree.Good D 2102 2096 :=
  Tree.good_node' D 2102 2096 12 6198 6192 (by decide) (by decide) (by decide) (by decide) g_011010 g_011011

theorem g_0110 : Tree.Good D 2070 2064 :=
  Tree.good_node' D 2070 2064 5 2102 2096 (by decide) (by decide) (by decide) (by decide) g_01100 g_01101

theorem g_011100 : Tree.Good D 6198 2068 :=
  Tree.good_node' D 6198 2068 14 22582 18452 (by decide) (by decide) (by decide) (by decide) g_0111000 g_0111001

theorem g_011101 : Tree.Good D 6198 6164 :=
  Tree.good_node' D 6198 6164 14 22582 22548 (by decide) (by decide) (by decide) (by decide) g_0111010 g_0111011

theorem g_01110 : Tree.Good D 2102 2068 :=
  Tree.good_node' D 2102 2068 12 6198 6164 (by decide) (by decide) (by decide) (by decide) g_011100 g_011101

theorem g_011110 : Tree.Good D 6198 2100 :=
  Tree.good_node' D 6198 2100 14 22582 18484 (by decide) (by decide) (by decide) (by decide) g_0111100 g_0111101

theorem g_011111 : Tree.Good D 6198 6196 :=
  Tree.good_node' D 6198 6196 14 22582 22580 (by decide) (by decide) (by decide) (by decide) g_0111110 g_0111111

theorem g_01111 : Tree.Good D 2102 2100 :=
  Tree.good_node' D 2102 2100 12 6198 6196 (by decide) (by decide) (by decide) (by decide) g_011110 g_011111

theorem g_0111 : Tree.Good D 2070 2068 :=
  Tree.good_node' D 2070 2068 5 2102 2100 (by decide) (by decide) (by decide) (by decide) g_01110 g_01111

theorem g_011 : Tree.Good D 2066 2064 :=
  Tree.good_node' D 2066 2064 2 2070 2068 (by decide) (by decide) (by decide) (by decide) g_0110 g_0111

theorem g_01 : Tree.Good D 2050 2048 :=
  Tree.good_node' D 2050 2048 4 2066 2064 (by decide) (by decide) (by decide) (by decide) g_010 g_011

theorem g_0 : Tree.Good D 2 0 :=
  Tree.good_node' D 2 0 11 2050 2048 (by decide) (by decide) (by decide) (by decide) g_00 g_01

theorem g_100000 : Tree.Good D 6198 2 :=
  Tree.good_node' D 6198 2 14 22582 16386 (by decide) (by decide) (by decide) (by decide) g_1000000 g_1000001

theorem g_100001 : Tree.Good D 6198 4098 :=
  Tree.good_node' D 6198 4098 14 22582 20482 (by decide) (by decide) (by decide) (by decide) g_1000010 g_1000011

theorem g_10000 : Tree.Good D 2102 2 :=
  Tree.good_node' D 2102 2 12 6198 4098 (by decide) (by decide) (by decide) (by decide) g_100000 g_100001

theorem g_100010 : Tree.Good D 6198 34 :=
  Tree.good_node' D 6198 34 14 22582 16418 (by decide) (by decide) (by decide) (by decide) g_1000100 g_1000101

theorem g_100011 : Tree.Good D 6198 4130 :=
  Tree.good_node' D 6198 4130 14 22582 20514 (by decide) (by decide) (by decide) (by decide) g_1000110 g_1000111

theorem g_10001 : Tree.Good D 2102 34 :=
  Tree.good_node' D 2102 34 12 6198 4130 (by decide) (by decide) (by decide) (by decide) g_100010 g_100011

theorem g_1000 : Tree.Good D 2070 2 :=
  Tree.good_node' D 2070 2 5 2102 34 (by decide) (by decide) (by decide) (by decide) g_10000 g_10001

theorem g_100100 : Tree.Good D 6198 6 :=
  Tree.good_node' D 6198 6 14 22582 16390 (by decide) (by decide) (by decide) (by decide) g_1001000 g_1001001

theorem g_100101 : Tree.Good D 6198 4102 :=
  Tree.good_node' D 6198 4102 14 22582 20486 (by decide) (by decide) (by decide) (by decide) g_1001010 g_1001011

theorem g_10010 : Tree.Good D 2102 6 :=
  Tree.good_node' D 2102 6 12 6198 4102 (by decide) (by decide) (by decide) (by decide) g_100100 g_100101

theorem g_100110 : Tree.Good D 6198 38 :=
  Tree.good_node' D 6198 38 14 22582 16422 (by decide) (by decide) (by decide) (by decide) g_1001100 g_1001101

theorem g_100111 : Tree.Good D 6198 4134 :=
  Tree.good_node' D 6198 4134 14 22582 20518 (by decide) (by decide) (by decide) (by decide) g_1001110 g_1001111

theorem g_10011 : Tree.Good D 2102 38 :=
  Tree.good_node' D 2102 38 12 6198 4134 (by decide) (by decide) (by decide) (by decide) g_100110 g_100111

theorem g_1001 : Tree.Good D 2070 6 :=
  Tree.good_node' D 2070 6 5 2102 38 (by decide) (by decide) (by decide) (by decide) g_10010 g_10011

theorem g_100 : Tree.Good D 2066 2 :=
  Tree.good_node' D 2066 2 2 2070 6 (by decide) (by decide) (by decide) (by decide) g_1000 g_1001

theorem g_101000 : Tree.Good D 6198 18 :=
  Tree.good_node' D 6198 18 14 22582 16402 (by decide) (by decide) (by decide) (by decide) g_1010000 g_1010001

theorem g_101001 : Tree.Good D 6198 4114 :=
  Tree.good_node' D 6198 4114 14 22582 20498 (by decide) (by decide) (by decide) (by decide) g_1010010 g_1010011

theorem g_10100 : Tree.Good D 2102 18 :=
  Tree.good_node' D 2102 18 12 6198 4114 (by decide) (by decide) (by decide) (by decide) g_101000 g_101001

theorem g_101010 : Tree.Good D 6198 50 :=
  Tree.good_node' D 6198 50 14 22582 16434 (by decide) (by decide) (by decide) (by decide) g_1010100 g_1010101

theorem g_101011 : Tree.Good D 6198 4146 :=
  Tree.good_node' D 6198 4146 14 22582 20530 (by decide) (by decide) (by decide) (by decide) g_1010110 g_1010111

theorem g_10101 : Tree.Good D 2102 50 :=
  Tree.good_node' D 2102 50 12 6198 4146 (by decide) (by decide) (by decide) (by decide) g_101010 g_101011

theorem g_1010 : Tree.Good D 2070 18 :=
  Tree.good_node' D 2070 18 5 2102 50 (by decide) (by decide) (by decide) (by decide) g_10100 g_10101

theorem g_101100 : Tree.Good D 6198 22 :=
  Tree.good_node' D 6198 22 14 22582 16406 (by decide) (by decide) (by decide) (by decide) g_1011000 g_1011001

theorem g_101101 : Tree.Good D 6198 4118 :=
  Tree.good_node' D 6198 4118 14 22582 20502 (by decide) (by decide) (by decide) (by decide) g_1011010 g_1011011

theorem g_10110 : Tree.Good D 2102 22 :=
  Tree.good_node' D 2102 22 12 6198 4118 (by decide) (by decide) (by decide) (by decide) g_101100 g_101101

theorem g_101110 : Tree.Good D 6198 54 :=
  Tree.good_node' D 6198 54 14 22582 16438 (by decide) (by decide) (by decide) (by decide) g_1011100 g_1011101

theorem g_101111 : Tree.Good D 6198 4150 :=
  Tree.good_node' D 6198 4150 14 22582 20534 (by decide) (by decide) (by decide) (by decide) g_1011110 g_1011111

theorem g_10111 : Tree.Good D 2102 54 :=
  Tree.good_node' D 2102 54 12 6198 4150 (by decide) (by decide) (by decide) (by decide) g_101110 g_101111

theorem g_1011 : Tree.Good D 2070 22 :=
  Tree.good_node' D 2070 22 5 2102 54 (by decide) (by decide) (by decide) (by decide) g_10110 g_10111

theorem g_101 : Tree.Good D 2066 18 :=
  Tree.good_node' D 2066 18 2 2070 22 (by decide) (by decide) (by decide) (by decide) g_1010 g_1011

theorem g_10 : Tree.Good D 2050 2 :=
  Tree.good_node' D 2050 2 4 2066 18 (by decide) (by decide) (by decide) (by decide) g_100 g_101

theorem g_110100 : Tree.Good D 6198 2054 :=
  Tree.good_node' D 6198 2054 14 22582 18438 (by decide) (by decide) (by decide) (by decide) g_1101000 g_1101001

theorem g_110101 : Tree.Good D 6198 6150 :=
  Tree.good_node' D 6198 6150 14 22582 22534 (by decide) (by decide) (by decide) (by decide) g_1101010 g_1101011

theorem g_11010 : Tree.Good D 2102 2054 :=
  Tree.good_node' D 2102 2054 12 6198 6150 (by decide) (by decide) (by decide) (by decide) g_110100 g_110101

theorem g_110110 : Tree.Good D 6198 2086 :=
  Tree.good_node' D 6198 2086 14 22582 18470 (by decide) (by decide) (by decide) (by decide) g_1101100 g_1101101

theorem g_110111 : Tree.Good D 6198 6182 :=
  Tree.good_node' D 6198 6182 14 22582 22566 (by decide) (by decide) (by decide) (by decide) g_1101110 g_1101111

theorem g_11011 : Tree.Good D 2102 2086 :=
  Tree.good_node' D 2102 2086 12 6198 6182 (by decide) (by decide) (by decide) (by decide) g_110110 g_110111

theorem g_1101 : Tree.Good D 2070 2054 :=
  Tree.good_node' D 2070 2054 5 2102 2086 (by decide) (by decide) (by decide) (by decide) g_11010 g_11011

theorem g_110 : Tree.Good D 2066 2050 :=
  Tree.good_node' D 2066 2050 2 2070 2054 (by decide) (by decide) (by decide) (by decide) g_1100 g_1101

theorem g_111000 : Tree.Good D 6198 2066 :=
  Tree.good_node' D 6198 2066 14 22582 18450 (by decide) (by decide) (by decide) (by decide) g_1110000 g_1110001

theorem g_111001 : Tree.Good D 6198 6162 :=
  Tree.good_node' D 6198 6162 14 22582 22546 (by decide) (by decide) (by decide) (by decide) g_1110010 g_1110011

theorem g_11100 : Tree.Good D 2102 2066 :=
  Tree.good_node' D 2102 2066 12 6198 6162 (by decide) (by decide) (by decide) (by decide) g_111000 g_111001

theorem g_111010 : Tree.Good D 6198 2098 :=
  Tree.good_node' D 6198 2098 14 22582 18482 (by decide) (by decide) (by decide) (by decide) g_1110100 g_1110101

theorem g_111011 : Tree.Good D 6198 6194 :=
  Tree.good_node' D 6198 6194 14 22582 22578 (by decide) (by decide) (by decide) (by decide) g_1110110 g_1110111

theorem g_11101 : Tree.Good D 2102 2098 :=
  Tree.good_node' D 2102 2098 12 6198 6194 (by decide) (by decide) (by decide) (by decide) g_111010 g_111011

theorem g_1110 : Tree.Good D 2070 2066 :=
  Tree.good_node' D 2070 2066 5 2102 2098 (by decide) (by decide) (by decide) (by decide) g_11100 g_11101

theorem g_111100 : Tree.Good D 6198 2070 :=
  Tree.good_node' D 6198 2070 14 22582 18454 (by decide) (by decide) (by decide) (by decide) g_1111000 g_1111001

theorem g_111101 : Tree.Good D 6198 6166 :=
  Tree.good_node' D 6198 6166 14 22582 22550 (by decide) (by decide) (by decide) (by decide) g_1111010 g_1111011

theorem g_11110 : Tree.Good D 2102 2070 :=
  Tree.good_node' D 2102 2070 12 6198 6166 (by decide) (by decide) (by decide) (by decide) g_111100 g_111101

theorem g_111110 : Tree.Good D 6198 2102 :=
  Tree.good_node' D 6198 2102 14 22582 18486 (by decide) (by decide) (by decide) (by decide) g_1111100 g_1111101

theorem g_111111 : Tree.Good D 6198 6198 :=
  Tree.good_node' D 6198 6198 14 22582 22582 (by decide) (by decide) (by decide) (by decide) g_1111110 g_1111111

theorem g_11111 : Tree.Good D 2102 2102 :=
  Tree.good_node' D 2102 2102 12 6198 6198 (by decide) (by decide) (by decide) (by decide) g_111110 g_111111

theorem g_1111 : Tree.Good D 2070 2070 :=
  Tree.good_node' D 2070 2070 5 2102 2102 (by decide) (by decide) (by decide) (by decide) g_11110 g_11111

theorem g_111 : Tree.Good D 2066 2066 :=
  Tree.good_node' D 2066 2066 2 2070 2070 (by decide) (by decide) (by decide) (by decide) g_1110 g_1111

theorem g_11 : Tree.Good D 2050 2050 :=
  Tree.good_node' D 2050 2050 4 2066 2066 (by decide) (by decide) (by decide) (by decide) g_110 g_111

theorem g_1 : Tree.Good D 2 2 :=
  Tree.good_node' D 2 2 11 2050 2050 (by decide) (by decide) (by decide) (by decide) g_10 g_11

theorem g_root : Tree.Good D 0 0 :=
  Tree.good_node' D 0 0 1 2 2 (by decide) (by decide) (by decide) (by decide) g_0 g_1

theorem dist_lt (x y : Fin 15) : G.dist x y < 4 := by
  rw [dist_eq]; exact D_lt x y

theorem not_isMResolving (W : Finset (Fin 15)) (hW : W ≠ Finset.univ) : ¬ IsMResolving G W := by
  obtain ⟨u, v, huv, h⟩ := g_root W (fun w hw => by simp at hw) hW
  exact not_isMResolving_of_counts G W u v huv 4 dist_lt (fun d _ => by simpa only [dist_eq] using h d)

theorem univ_counts : ∀ u v : Fin 15, u ≠ v → ∃ d, d < 4 ∧
    ((Finset.univ : Finset (Fin 15)).filter (fun w => D u w = d)).card ≠
    ((Finset.univ : Finset (Fin 15)).filter (fun w => D v w = d)).card := by
  decide +kernel

theorem isMResolving_univ : IsMResolving G Finset.univ := by
  apply isMResolving_of_counts
  intro u v huv
  obtain ⟨d, -, hd⟩ := univ_counts u v huv
  exact ⟨d, by simpa only [dist_eq] using hd⟩

theorem mdim_eq : mdim G = 15 := by
  apply le_antisymm
  · calc mdim G ≤ ((Finset.univ : Finset (Fin 15)).card : ℕ∞) :=
          iInf₂_le (f := fun (W : Finset (Fin 15)) (_ : IsMResolving G W) => (W.card : ℕ∞))
            Finset.univ isMResolving_univ
      _ = 15 := by simp
  · refine le_iInf₂ (fun W hW => ?_)
    by_cases h : W = Finset.univ
    · subst h; simp
    · exact absurd hW (not_isMResolving W h)

end MultisetDim.Graph15
