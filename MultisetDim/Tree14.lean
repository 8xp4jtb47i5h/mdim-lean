module

public import MultisetDim.Tree14Part0
public import MultisetDim.Counting

@[expose] public section

/-!
# No proper subset of `V(G)` is m-resolving, so `mdim G = 14`

The decision-tree certificate (`MultisetDim.Tree`): the subtrees below depth 7 are checked in
`Tree14Part*`; here they are glued with `Tree.good_node`.
-/

set_option linter.unusedSectionVars false

namespace MultisetDim.Graph14

theorem g_001001 : Tree.Good D 1678 640 :=
  Tree.good_node' D 1678 640 11 3726 2688 (by decide) (by decide) (by decide) (by decide) g_0010010 g_0010011

theorem g_00100 : Tree.Good D 1166 128 :=
  Tree.good_node' D 1166 128 9 1678 640 (by decide) (by decide) (by decide) (by decide) g_001000 g_001001

theorem g_001011 : Tree.Good D 1678 644 :=
  Tree.good_node' D 1678 644 11 3726 2692 (by decide) (by decide) (by decide) (by decide) g_0010110 g_0010111

theorem g_00101 : Tree.Good D 1166 132 :=
  Tree.good_node' D 1166 132 9 1678 644 (by decide) (by decide) (by decide) (by decide) g_001010 g_001011

theorem g_0010 : Tree.Good D 1162 128 :=
  Tree.good_node' D 1162 128 2 1166 132 (by decide) (by decide) (by decide) (by decide) g_00100 g_00101

theorem g_001100 : Tree.Good D 1678 130 :=
  Tree.good_node' D 1678 130 11 3726 2178 (by decide) (by decide) (by decide) (by decide) g_0011000 g_0011001

theorem g_001101 : Tree.Good D 1678 642 :=
  Tree.good_node' D 1678 642 11 3726 2690 (by decide) (by decide) (by decide) (by decide) g_0011010 g_0011011

theorem g_00110 : Tree.Good D 1166 130 :=
  Tree.good_node' D 1166 130 9 1678 642 (by decide) (by decide) (by decide) (by decide) g_001100 g_001101

theorem g_001110 : Tree.Good D 1678 134 :=
  Tree.good_node' D 1678 134 11 3726 2182 (by decide) (by decide) (by decide) (by decide) g_0011100 g_0011101

theorem g_001111 : Tree.Good D 1678 646 :=
  Tree.good_node' D 1678 646 11 3726 2694 (by decide) (by decide) (by decide) (by decide) g_0011110 g_0011111

theorem g_00111 : Tree.Good D 1166 134 :=
  Tree.good_node' D 1166 134 9 1678 646 (by decide) (by decide) (by decide) (by decide) g_001110 g_001111

theorem g_0011 : Tree.Good D 1162 130 :=
  Tree.good_node' D 1162 130 2 1166 134 (by decide) (by decide) (by decide) (by decide) g_00110 g_00111

theorem g_001 : Tree.Good D 1160 128 :=
  Tree.good_node' D 1160 128 1 1162 130 (by decide) (by decide) (by decide) (by decide) g_0010 g_0011

theorem g_00 : Tree.Good D 1032 0 :=
  Tree.good_node' D 1032 0 7 1160 128 (by decide) (by decide) (by decide) (by decide) g_000 g_001

theorem g_010001 : Tree.Good D 1678 1536 :=
  Tree.good_node' D 1678 1536 11 3726 3584 (by decide) (by decide) (by decide) (by decide) g_0100010 g_0100011

theorem g_01000 : Tree.Good D 1166 1024 :=
  Tree.good_node' D 1166 1024 9 1678 1536 (by decide) (by decide) (by decide) (by decide) g_010000 g_010001

theorem g_010011 : Tree.Good D 1678 1540 :=
  Tree.good_node' D 1678 1540 11 3726 3588 (by decide) (by decide) (by decide) (by decide) g_0100110 g_0100111

theorem g_01001 : Tree.Good D 1166 1028 :=
  Tree.good_node' D 1166 1028 9 1678 1540 (by decide) (by decide) (by decide) (by decide) g_010010 g_010011

theorem g_0100 : Tree.Good D 1162 1024 :=
  Tree.good_node' D 1162 1024 2 1166 1028 (by decide) (by decide) (by decide) (by decide) g_01000 g_01001

theorem g_010100 : Tree.Good D 1678 1026 :=
  Tree.good_node' D 1678 1026 11 3726 3074 (by decide) (by decide) (by decide) (by decide) g_0101000 g_0101001

theorem g_010101 : Tree.Good D 1678 1538 :=
  Tree.good_node' D 1678 1538 11 3726 3586 (by decide) (by decide) (by decide) (by decide) g_0101010 g_0101011

theorem g_01010 : Tree.Good D 1166 1026 :=
  Tree.good_node' D 1166 1026 9 1678 1538 (by decide) (by decide) (by decide) (by decide) g_010100 g_010101

theorem g_010110 : Tree.Good D 1678 1030 :=
  Tree.good_node' D 1678 1030 11 3726 3078 (by decide) (by decide) (by decide) (by decide) g_0101100 g_0101101

theorem g_010111 : Tree.Good D 1678 1542 :=
  Tree.good_node' D 1678 1542 11 3726 3590 (by decide) (by decide) (by decide) (by decide) g_0101110 g_0101111

theorem g_01011 : Tree.Good D 1166 1030 :=
  Tree.good_node' D 1166 1030 9 1678 1542 (by decide) (by decide) (by decide) (by decide) g_010110 g_010111

theorem g_0101 : Tree.Good D 1162 1026 :=
  Tree.good_node' D 1162 1026 2 1166 1030 (by decide) (by decide) (by decide) (by decide) g_01010 g_01011

theorem g_010 : Tree.Good D 1160 1024 :=
  Tree.good_node' D 1160 1024 1 1162 1026 (by decide) (by decide) (by decide) (by decide) g_0100 g_0101

theorem g_01 : Tree.Good D 1032 1024 :=
  Tree.good_node' D 1032 1024 7 1160 1152 (by decide) (by decide) (by decide) (by decide) g_010 g_011

theorem g_0 : Tree.Good D 8 0 :=
  Tree.good_node' D 8 0 10 1032 1024 (by decide) (by decide) (by decide) (by decide) g_00 g_01

theorem g_10000 : Tree.Good D 1166 8 :=
  Tree.good_node' D 1166 8 9 1678 520 (by decide) (by decide) (by decide) (by decide) g_100000 g_100001

theorem g_100010 : Tree.Good D 1678 12 :=
  Tree.good_node' D 1678 12 11 3726 2060 (by decide) (by decide) (by decide) (by decide) g_1000100 g_1000101

theorem g_100011 : Tree.Good D 1678 524 :=
  Tree.good_node' D 1678 524 11 3726 2572 (by decide) (by decide) (by decide) (by decide) g_1000110 g_1000111

theorem g_10001 : Tree.Good D 1166 12 :=
  Tree.good_node' D 1166 12 9 1678 524 (by decide) (by decide) (by decide) (by decide) g_100010 g_100011

theorem g_1000 : Tree.Good D 1162 8 :=
  Tree.good_node' D 1162 8 2 1166 12 (by decide) (by decide) (by decide) (by decide) g_10000 g_10001

theorem g_100101 : Tree.Good D 1678 522 :=
  Tree.good_node' D 1678 522 11 3726 2570 (by decide) (by decide) (by decide) (by decide) g_1001010 g_1001011

theorem g_10010 : Tree.Good D 1166 10 :=
  Tree.good_node' D 1166 10 9 1678 522 (by decide) (by decide) (by decide) (by decide) g_100100 g_100101

theorem g_100110 : Tree.Good D 1678 14 :=
  Tree.good_node' D 1678 14 11 3726 2062 (by decide) (by decide) (by decide) (by decide) g_1001100 g_1001101

theorem g_100111 : Tree.Good D 1678 526 :=
  Tree.good_node' D 1678 526 11 3726 2574 (by decide) (by decide) (by decide) (by decide) g_1001110 g_1001111

theorem g_10011 : Tree.Good D 1166 14 :=
  Tree.good_node' D 1166 14 9 1678 526 (by decide) (by decide) (by decide) (by decide) g_100110 g_100111

theorem g_1001 : Tree.Good D 1162 10 :=
  Tree.good_node' D 1162 10 2 1166 14 (by decide) (by decide) (by decide) (by decide) g_10010 g_10011

theorem g_100 : Tree.Good D 1160 8 :=
  Tree.good_node' D 1160 8 1 1162 10 (by decide) (by decide) (by decide) (by decide) g_1000 g_1001

theorem g_101000 : Tree.Good D 1678 136 :=
  Tree.good_node' D 1678 136 11 3726 2184 (by decide) (by decide) (by decide) (by decide) g_1010000 g_1010001

theorem g_10100 : Tree.Good D 1166 136 :=
  Tree.good_node' D 1166 136 9 1678 648 (by decide) (by decide) (by decide) (by decide) g_101000 g_101001

theorem g_101011 : Tree.Good D 1678 652 :=
  Tree.good_node' D 1678 652 11 3726 2700 (by decide) (by decide) (by decide) (by decide) g_1010110 g_1010111

theorem g_10101 : Tree.Good D 1166 140 :=
  Tree.good_node' D 1166 140 9 1678 652 (by decide) (by decide) (by decide) (by decide) g_101010 g_101011

theorem g_1010 : Tree.Good D 1162 136 :=
  Tree.good_node' D 1162 136 2 1166 140 (by decide) (by decide) (by decide) (by decide) g_10100 g_10101

theorem g_101101 : Tree.Good D 1678 650 :=
  Tree.good_node' D 1678 650 11 3726 2698 (by decide) (by decide) (by decide) (by decide) g_1011010 g_1011011

theorem g_10110 : Tree.Good D 1166 138 :=
  Tree.good_node' D 1166 138 9 1678 650 (by decide) (by decide) (by decide) (by decide) g_101100 g_101101

theorem g_101110 : Tree.Good D 1678 142 :=
  Tree.good_node' D 1678 142 11 3726 2190 (by decide) (by decide) (by decide) (by decide) g_1011100 g_1011101

theorem g_101111 : Tree.Good D 1678 654 :=
  Tree.good_node' D 1678 654 11 3726 2702 (by decide) (by decide) (by decide) (by decide) g_1011110 g_1011111

theorem g_10111 : Tree.Good D 1166 142 :=
  Tree.good_node' D 1166 142 9 1678 654 (by decide) (by decide) (by decide) (by decide) g_101110 g_101111

theorem g_1011 : Tree.Good D 1162 138 :=
  Tree.good_node' D 1162 138 2 1166 142 (by decide) (by decide) (by decide) (by decide) g_10110 g_10111

theorem g_101 : Tree.Good D 1160 136 :=
  Tree.good_node' D 1160 136 1 1162 138 (by decide) (by decide) (by decide) (by decide) g_1010 g_1011

theorem g_10 : Tree.Good D 1032 8 :=
  Tree.good_node' D 1032 8 7 1160 136 (by decide) (by decide) (by decide) (by decide) g_100 g_101

theorem g_110001 : Tree.Good D 1678 1544 :=
  Tree.good_node' D 1678 1544 11 3726 3592 (by decide) (by decide) (by decide) (by decide) g_1100010 g_1100011

theorem g_11000 : Tree.Good D 1166 1032 :=
  Tree.good_node' D 1166 1032 9 1678 1544 (by decide) (by decide) (by decide) (by decide) g_110000 g_110001

theorem g_110010 : Tree.Good D 1678 1036 :=
  Tree.good_node' D 1678 1036 11 3726 3084 (by decide) (by decide) (by decide) (by decide) g_1100100 g_1100101

theorem g_11001 : Tree.Good D 1166 1036 :=
  Tree.good_node' D 1166 1036 9 1678 1548 (by decide) (by decide) (by decide) (by decide) g_110010 g_110011

theorem g_1100 : Tree.Good D 1162 1032 :=
  Tree.good_node' D 1162 1032 2 1166 1036 (by decide) (by decide) (by decide) (by decide) g_11000 g_11001

theorem g_110100 : Tree.Good D 1678 1034 :=
  Tree.good_node' D 1678 1034 11 3726 3082 (by decide) (by decide) (by decide) (by decide) g_1101000 g_1101001

theorem g_110101 : Tree.Good D 1678 1546 :=
  Tree.good_node' D 1678 1546 11 3726 3594 (by decide) (by decide) (by decide) (by decide) g_1101010 g_1101011

theorem g_11010 : Tree.Good D 1166 1034 :=
  Tree.good_node' D 1166 1034 9 1678 1546 (by decide) (by decide) (by decide) (by decide) g_110100 g_110101

theorem g_110111 : Tree.Good D 1678 1550 :=
  Tree.good_node' D 1678 1550 11 3726 3598 (by decide) (by decide) (by decide) (by decide) g_1101110 g_1101111

theorem g_11011 : Tree.Good D 1166 1038 :=
  Tree.good_node' D 1166 1038 9 1678 1550 (by decide) (by decide) (by decide) (by decide) g_110110 g_110111

theorem g_1101 : Tree.Good D 1162 1034 :=
  Tree.good_node' D 1162 1034 2 1166 1038 (by decide) (by decide) (by decide) (by decide) g_11010 g_11011

theorem g_110 : Tree.Good D 1160 1032 :=
  Tree.good_node' D 1160 1032 1 1162 1034 (by decide) (by decide) (by decide) (by decide) g_1100 g_1101

theorem g_111000 : Tree.Good D 1678 1160 :=
  Tree.good_node' D 1678 1160 11 3726 3208 (by decide) (by decide) (by decide) (by decide) g_1110000 g_1110001

theorem g_111001 : Tree.Good D 1678 1672 :=
  Tree.good_node' D 1678 1672 11 3726 3720 (by decide) (by decide) (by decide) (by decide) g_1110010 g_1110011

theorem g_11100 : Tree.Good D 1166 1160 :=
  Tree.good_node' D 1166 1160 9 1678 1672 (by decide) (by decide) (by decide) (by decide) g_111000 g_111001

theorem g_11101 : Tree.Good D 1166 1164 :=
  Tree.good_node' D 1166 1164 9 1678 1676 (by decide) (by decide) (by decide) (by decide) g_111010 g_111011

theorem g_1110 : Tree.Good D 1162 1160 :=
  Tree.good_node' D 1162 1160 2 1166 1164 (by decide) (by decide) (by decide) (by decide) g_11100 g_11101

theorem g_111100 : Tree.Good D 1678 1162 :=
  Tree.good_node' D 1678 1162 11 3726 3210 (by decide) (by decide) (by decide) (by decide) g_1111000 g_1111001

theorem g_111101 : Tree.Good D 1678 1674 :=
  Tree.good_node' D 1678 1674 11 3726 3722 (by decide) (by decide) (by decide) (by decide) g_1111010 g_1111011

theorem g_11110 : Tree.Good D 1166 1162 :=
  Tree.good_node' D 1166 1162 9 1678 1674 (by decide) (by decide) (by decide) (by decide) g_111100 g_111101

theorem g_111111 : Tree.Good D 1678 1678 :=
  Tree.good_node' D 1678 1678 11 3726 3726 (by decide) (by decide) (by decide) (by decide) g_1111110 g_1111111

theorem g_11111 : Tree.Good D 1166 1166 :=
  Tree.good_node' D 1166 1166 9 1678 1678 (by decide) (by decide) (by decide) (by decide) g_111110 g_111111

theorem g_1111 : Tree.Good D 1162 1162 :=
  Tree.good_node' D 1162 1162 2 1166 1166 (by decide) (by decide) (by decide) (by decide) g_11110 g_11111

theorem g_111 : Tree.Good D 1160 1160 :=
  Tree.good_node' D 1160 1160 1 1162 1162 (by decide) (by decide) (by decide) (by decide) g_1110 g_1111

theorem g_11 : Tree.Good D 1032 1032 :=
  Tree.good_node' D 1032 1032 7 1160 1160 (by decide) (by decide) (by decide) (by decide) g_110 g_111

theorem g_1 : Tree.Good D 8 8 :=
  Tree.good_node' D 8 8 10 1032 1032 (by decide) (by decide) (by decide) (by decide) g_10 g_11

theorem g_root : Tree.Good D 0 0 :=
  Tree.good_node' D 0 0 3 8 8 (by decide) (by decide) (by decide) (by decide) g_0 g_1

theorem dist_lt (x y : Fin 14) : G.dist x y < 4 := by
  rw [dist_eq]; exact D_lt x y

theorem not_isMResolving (W : Finset (Fin 14)) (hW : W ≠ Finset.univ) : ¬ IsMResolving G W := by
  obtain ⟨u, v, huv, h⟩ := g_root W (fun w hw => by simp at hw) hW
  exact not_isMResolving_of_counts G W u v huv 4 dist_lt (fun d _ => by simpa only [dist_eq] using h d)

theorem univ_counts : ∀ u v : Fin 14, u ≠ v → ∃ d, d < 4 ∧
    ((Finset.univ : Finset (Fin 14)).filter (fun w => D u w = d)).card ≠
    ((Finset.univ : Finset (Fin 14)).filter (fun w => D v w = d)).card := by
  decide +kernel

theorem isMResolving_univ : IsMResolving G Finset.univ := by
  apply isMResolving_of_counts
  intro u v huv
  obtain ⟨d, -, hd⟩ := univ_counts u v huv
  exact ⟨d, by simpa only [dist_eq] using hd⟩

theorem mdim_eq : mdim G = 14 := by
  apply le_antisymm
  · calc mdim G ≤ ((Finset.univ : Finset (Fin 14)).card : ℕ∞) :=
          iInf₂_le (f := fun (W : Finset (Fin 14)) (_ : IsMResolving G W) => (W.card : ℕ∞))
            Finset.univ isMResolving_univ
      _ = 14 := by simp
  · refine le_iInf₂ (fun W hW => ?_)
    by_cases h : W = Finset.univ
    · subst h; simp
    · exact absurd hW (not_isMResolving W h)

end MultisetDim.Graph14
