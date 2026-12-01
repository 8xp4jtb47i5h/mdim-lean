module

public import MultisetDim.Tree12Part0
public import MultisetDim.Counting

@[expose] public section

/-!
# No proper subset of `V(G)` is m-resolving, so `mdim G = 12`

The decision-tree certificate (`MultisetDim.Tree`): the subtrees below depth 7 are checked in
`Tree12Part*`; here they are glued with `Tree.good_node`.
-/

set_option linter.unusedSectionVars false

namespace MultisetDim.Graph12

theorem g_0010 : Tree.Good D 2626 2 :=
  Tree.good_node' D 2626 2 4 2642 18 (by decide) (by decide) (by decide) (by decide) g_00100 g_00101

theorem g_001100 : Tree.Good D 2674 66 :=
  Tree.good_node' D 2674 66 0 2675 67 (by decide) (by decide) (by decide) (by decide) g_0011000 g_0011001

theorem g_001101 : Tree.Good D 2674 98 :=
  Tree.good_node' D 2674 98 0 2675 99 (by decide) (by decide) (by decide) (by decide) g_0011010 g_0011011

theorem g_00110 : Tree.Good D 2642 66 :=
  Tree.good_node' D 2642 66 5 2674 98 (by decide) (by decide) (by decide) (by decide) g_001100 g_001101

theorem g_001110 : Tree.Good D 2674 82 :=
  Tree.good_node' D 2674 82 0 2675 83 (by decide) (by decide) (by decide) (by decide) g_0011100 g_0011101

theorem g_001111 : Tree.Good D 2674 114 :=
  Tree.good_node' D 2674 114 0 2675 115 (by decide) (by decide) (by decide) (by decide) g_0011110 g_0011111

theorem g_00111 : Tree.Good D 2642 82 :=
  Tree.good_node' D 2642 82 5 2674 114 (by decide) (by decide) (by decide) (by decide) g_001110 g_001111

theorem g_0011 : Tree.Good D 2626 66 :=
  Tree.good_node' D 2626 66 4 2642 82 (by decide) (by decide) (by decide) (by decide) g_00110 g_00111

theorem g_001 : Tree.Good D 2562 2 :=
  Tree.good_node' D 2562 2 6 2626 66 (by decide) (by decide) (by decide) (by decide) g_0010 g_0011

theorem g_00 : Tree.Good D 2560 0 :=
  Tree.good_node' D 2560 0 1 2562 2 (by decide) (by decide) (by decide) (by decide) g_000 g_001

theorem g_0100 : Tree.Good D 2626 2048 :=
  Tree.good_node' D 2626 2048 4 2642 2064 (by decide) (by decide) (by decide) (by decide) g_01000 g_01001

theorem g_010100 : Tree.Good D 2674 2112 :=
  Tree.good_node' D 2674 2112 0 2675 2113 (by decide) (by decide) (by decide) (by decide) g_0101000 g_0101001

theorem g_010101 : Tree.Good D 2674 2144 :=
  Tree.good_node' D 2674 2144 0 2675 2145 (by decide) (by decide) (by decide) (by decide) g_0101010 g_0101011

theorem g_01010 : Tree.Good D 2642 2112 :=
  Tree.good_node' D 2642 2112 5 2674 2144 (by decide) (by decide) (by decide) (by decide) g_010100 g_010101

theorem g_010110 : Tree.Good D 2674 2128 :=
  Tree.good_node' D 2674 2128 0 2675 2129 (by decide) (by decide) (by decide) (by decide) g_0101100 g_0101101

theorem g_010111 : Tree.Good D 2674 2160 :=
  Tree.good_node' D 2674 2160 0 2675 2161 (by decide) (by decide) (by decide) (by decide) g_0101110 g_0101111

theorem g_01011 : Tree.Good D 2642 2128 :=
  Tree.good_node' D 2642 2128 5 2674 2160 (by decide) (by decide) (by decide) (by decide) g_010110 g_010111

theorem g_0101 : Tree.Good D 2626 2112 :=
  Tree.good_node' D 2626 2112 4 2642 2128 (by decide) (by decide) (by decide) (by decide) g_01010 g_01011

theorem g_010 : Tree.Good D 2562 2048 :=
  Tree.good_node' D 2562 2048 6 2626 2112 (by decide) (by decide) (by decide) (by decide) g_0100 g_0101

theorem g_01 : Tree.Good D 2560 2048 :=
  Tree.good_node' D 2560 2048 1 2562 2050 (by decide) (by decide) (by decide) (by decide) g_010 g_011

theorem g_0 : Tree.Good D 512 0 :=
  Tree.good_node' D 512 0 11 2560 2048 (by decide) (by decide) (by decide) (by decide) g_00 g_01

theorem g_100010 : Tree.Good D 2674 528 :=
  Tree.good_node' D 2674 528 0 2675 529 (by decide) (by decide) (by decide) (by decide) g_1000100 g_1000101

theorem g_100011 : Tree.Good D 2674 560 :=
  Tree.good_node' D 2674 560 0 2675 561 (by decide) (by decide) (by decide) (by decide) g_1000110 g_1000111

theorem g_10001 : Tree.Good D 2642 528 :=
  Tree.good_node' D 2642 528 5 2674 560 (by decide) (by decide) (by decide) (by decide) g_100010 g_100011

theorem g_1000 : Tree.Good D 2626 512 :=
  Tree.good_node' D 2626 512 4 2642 528 (by decide) (by decide) (by decide) (by decide) g_10000 g_10001

theorem g_100100 : Tree.Good D 2674 576 :=
  Tree.good_node' D 2674 576 0 2675 577 (by decide) (by decide) (by decide) (by decide) g_1001000 g_1001001

theorem g_100101 : Tree.Good D 2674 608 :=
  Tree.good_node' D 2674 608 0 2675 609 (by decide) (by decide) (by decide) (by decide) g_1001010 g_1001011

theorem g_10010 : Tree.Good D 2642 576 :=
  Tree.good_node' D 2642 576 5 2674 608 (by decide) (by decide) (by decide) (by decide) g_100100 g_100101

theorem g_100110 : Tree.Good D 2674 592 :=
  Tree.good_node' D 2674 592 0 2675 593 (by decide) (by decide) (by decide) (by decide) g_1001100 g_1001101

theorem g_100111 : Tree.Good D 2674 624 :=
  Tree.good_node' D 2674 624 0 2675 625 (by decide) (by decide) (by decide) (by decide) g_1001110 g_1001111

theorem g_10011 : Tree.Good D 2642 592 :=
  Tree.good_node' D 2642 592 5 2674 624 (by decide) (by decide) (by decide) (by decide) g_100110 g_100111

theorem g_1001 : Tree.Good D 2626 576 :=
  Tree.good_node' D 2626 576 4 2642 592 (by decide) (by decide) (by decide) (by decide) g_10010 g_10011

theorem g_100 : Tree.Good D 2562 512 :=
  Tree.good_node' D 2562 512 6 2626 576 (by decide) (by decide) (by decide) (by decide) g_1000 g_1001

theorem g_101000 : Tree.Good D 2674 514 :=
  Tree.good_node' D 2674 514 0 2675 515 (by decide) (by decide) (by decide) (by decide) g_1010000 g_1010001

theorem g_101001 : Tree.Good D 2674 546 :=
  Tree.good_node' D 2674 546 0 2675 547 (by decide) (by decide) (by decide) (by decide) g_1010010 g_1010011

theorem g_10100 : Tree.Good D 2642 514 :=
  Tree.good_node' D 2642 514 5 2674 546 (by decide) (by decide) (by decide) (by decide) g_101000 g_101001

theorem g_1010 : Tree.Good D 2626 514 :=
  Tree.good_node' D 2626 514 4 2642 530 (by decide) (by decide) (by decide) (by decide) g_10100 g_10101

theorem g_101100 : Tree.Good D 2674 578 :=
  Tree.good_node' D 2674 578 0 2675 579 (by decide) (by decide) (by decide) (by decide) g_1011000 g_1011001

theorem g_101101 : Tree.Good D 2674 610 :=
  Tree.good_node' D 2674 610 0 2675 611 (by decide) (by decide) (by decide) (by decide) g_1011010 g_1011011

theorem g_10110 : Tree.Good D 2642 578 :=
  Tree.good_node' D 2642 578 5 2674 610 (by decide) (by decide) (by decide) (by decide) g_101100 g_101101

theorem g_101110 : Tree.Good D 2674 594 :=
  Tree.good_node' D 2674 594 0 2675 595 (by decide) (by decide) (by decide) (by decide) g_1011100 g_1011101

theorem g_101111 : Tree.Good D 2674 626 :=
  Tree.good_node' D 2674 626 0 2675 627 (by decide) (by decide) (by decide) (by decide) g_1011110 g_1011111

theorem g_10111 : Tree.Good D 2642 594 :=
  Tree.good_node' D 2642 594 5 2674 626 (by decide) (by decide) (by decide) (by decide) g_101110 g_101111

theorem g_1011 : Tree.Good D 2626 578 :=
  Tree.good_node' D 2626 578 4 2642 594 (by decide) (by decide) (by decide) (by decide) g_10110 g_10111

theorem g_101 : Tree.Good D 2562 514 :=
  Tree.good_node' D 2562 514 6 2626 578 (by decide) (by decide) (by decide) (by decide) g_1010 g_1011

theorem g_10 : Tree.Good D 2560 512 :=
  Tree.good_node' D 2560 512 1 2562 514 (by decide) (by decide) (by decide) (by decide) g_100 g_101

theorem g_110010 : Tree.Good D 2674 2576 :=
  Tree.good_node' D 2674 2576 0 2675 2577 (by decide) (by decide) (by decide) (by decide) g_1100100 g_1100101

theorem g_110011 : Tree.Good D 2674 2608 :=
  Tree.good_node' D 2674 2608 0 2675 2609 (by decide) (by decide) (by decide) (by decide) g_1100110 g_1100111

theorem g_11001 : Tree.Good D 2642 2576 :=
  Tree.good_node' D 2642 2576 5 2674 2608 (by decide) (by decide) (by decide) (by decide) g_110010 g_110011

theorem g_1100 : Tree.Good D 2626 2560 :=
  Tree.good_node' D 2626 2560 4 2642 2576 (by decide) (by decide) (by decide) (by decide) g_11000 g_11001

theorem g_110100 : Tree.Good D 2674 2624 :=
  Tree.good_node' D 2674 2624 0 2675 2625 (by decide) (by decide) (by decide) (by decide) g_1101000 g_1101001

theorem g_110101 : Tree.Good D 2674 2656 :=
  Tree.good_node' D 2674 2656 0 2675 2657 (by decide) (by decide) (by decide) (by decide) g_1101010 g_1101011

theorem g_11010 : Tree.Good D 2642 2624 :=
  Tree.good_node' D 2642 2624 5 2674 2656 (by decide) (by decide) (by decide) (by decide) g_110100 g_110101

theorem g_110110 : Tree.Good D 2674 2640 :=
  Tree.good_node' D 2674 2640 0 2675 2641 (by decide) (by decide) (by decide) (by decide) g_1101100 g_1101101

theorem g_110111 : Tree.Good D 2674 2672 :=
  Tree.good_node' D 2674 2672 0 2675 2673 (by decide) (by decide) (by decide) (by decide) g_1101110 g_1101111

theorem g_11011 : Tree.Good D 2642 2640 :=
  Tree.good_node' D 2642 2640 5 2674 2672 (by decide) (by decide) (by decide) (by decide) g_110110 g_110111

theorem g_1101 : Tree.Good D 2626 2624 :=
  Tree.good_node' D 2626 2624 4 2642 2640 (by decide) (by decide) (by decide) (by decide) g_11010 g_11011

theorem g_110 : Tree.Good D 2562 2560 :=
  Tree.good_node' D 2562 2560 6 2626 2624 (by decide) (by decide) (by decide) (by decide) g_1100 g_1101

theorem g_111000 : Tree.Good D 2674 2562 :=
  Tree.good_node' D 2674 2562 0 2675 2563 (by decide) (by decide) (by decide) (by decide) g_1110000 g_1110001

theorem g_111001 : Tree.Good D 2674 2594 :=
  Tree.good_node' D 2674 2594 0 2675 2595 (by decide) (by decide) (by decide) (by decide) g_1110010 g_1110011

theorem g_11100 : Tree.Good D 2642 2562 :=
  Tree.good_node' D 2642 2562 5 2674 2594 (by decide) (by decide) (by decide) (by decide) g_111000 g_111001

theorem g_1110 : Tree.Good D 2626 2562 :=
  Tree.good_node' D 2626 2562 4 2642 2578 (by decide) (by decide) (by decide) (by decide) g_11100 g_11101

theorem g_111100 : Tree.Good D 2674 2626 :=
  Tree.good_node' D 2674 2626 0 2675 2627 (by decide) (by decide) (by decide) (by decide) g_1111000 g_1111001

theorem g_111101 : Tree.Good D 2674 2658 :=
  Tree.good_node' D 2674 2658 0 2675 2659 (by decide) (by decide) (by decide) (by decide) g_1111010 g_1111011

theorem g_11110 : Tree.Good D 2642 2626 :=
  Tree.good_node' D 2642 2626 5 2674 2658 (by decide) (by decide) (by decide) (by decide) g_111100 g_111101

theorem g_111110 : Tree.Good D 2674 2642 :=
  Tree.good_node' D 2674 2642 0 2675 2643 (by decide) (by decide) (by decide) (by decide) g_1111100 g_1111101

theorem g_111111 : Tree.Good D 2674 2674 :=
  Tree.good_node' D 2674 2674 0 2675 2675 (by decide) (by decide) (by decide) (by decide) g_1111110 g_1111111

theorem g_11111 : Tree.Good D 2642 2642 :=
  Tree.good_node' D 2642 2642 5 2674 2674 (by decide) (by decide) (by decide) (by decide) g_111110 g_111111

theorem g_1111 : Tree.Good D 2626 2626 :=
  Tree.good_node' D 2626 2626 4 2642 2642 (by decide) (by decide) (by decide) (by decide) g_11110 g_11111

theorem g_111 : Tree.Good D 2562 2562 :=
  Tree.good_node' D 2562 2562 6 2626 2626 (by decide) (by decide) (by decide) (by decide) g_1110 g_1111

theorem g_11 : Tree.Good D 2560 2560 :=
  Tree.good_node' D 2560 2560 1 2562 2562 (by decide) (by decide) (by decide) (by decide) g_110 g_111

theorem g_1 : Tree.Good D 512 512 :=
  Tree.good_node' D 512 512 11 2560 2560 (by decide) (by decide) (by decide) (by decide) g_10 g_11

theorem g_root : Tree.Good D 0 0 :=
  Tree.good_node' D 0 0 9 512 512 (by decide) (by decide) (by decide) (by decide) g_0 g_1

theorem dist_lt (x y : Fin 12) : G.dist x y < 4 := by
  rw [dist_eq]; exact D_lt x y

theorem not_isMResolving (W : Finset (Fin 12)) (hW : W ≠ Finset.univ) : ¬ IsMResolving G W := by
  obtain ⟨u, v, huv, h⟩ := g_root W (fun w hw => by simp at hw) hW
  exact not_isMResolving_of_counts G W u v huv 4 dist_lt (fun d _ => by simpa only [dist_eq] using h d)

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
