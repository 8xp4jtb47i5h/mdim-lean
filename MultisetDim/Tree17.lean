module

public import MultisetDim.Tree17Part0
public import MultisetDim.Tree17Part1
public import MultisetDim.Counting

@[expose] public section

/-!
# No proper subset of `V(G)` is m-resolving, so `mdim G = 17`

The decision-tree certificate (`MultisetDim.Tree`): the subtrees below depth 7 are checked in
`Tree17Part*`; here they are glued with `Tree.good_node`.
-/

set_option linter.unusedSectionVars false

namespace MultisetDim.Graph17

theorem g_000010 : Tree.Good D 51808 32 :=
  Tree.good_node' D 51808 32 3 51816 40 (by decide) (by decide) (by decide) (by decide) g_0000100 g_0000101

theorem g_000011 : Tree.Good D 51808 544 :=
  Tree.good_node' D 51808 544 3 51816 552 (by decide) (by decide) (by decide) (by decide) g_0000110 g_0000111

theorem g_00001 : Tree.Good D 51296 32 :=
  Tree.good_node' D 51296 32 9 51808 544 (by decide) (by decide) (by decide) (by decide) g_000010 g_000011

theorem g_0000 : Tree.Good D 51264 0 :=
  Tree.good_node' D 51264 0 5 51296 32 (by decide) (by decide) (by decide) (by decide) g_00000 g_00001

theorem g_000100 : Tree.Good D 51808 64 :=
  Tree.good_node' D 51808 64 3 51816 72 (by decide) (by decide) (by decide) (by decide) g_0001000 g_0001001

theorem g_000101 : Tree.Good D 51808 576 :=
  Tree.good_node' D 51808 576 3 51816 584 (by decide) (by decide) (by decide) (by decide) g_0001010 g_0001011

theorem g_00010 : Tree.Good D 51296 64 :=
  Tree.good_node' D 51296 64 9 51808 576 (by decide) (by decide) (by decide) (by decide) g_000100 g_000101

theorem g_000110 : Tree.Good D 51808 96 :=
  Tree.good_node' D 51808 96 3 51816 104 (by decide) (by decide) (by decide) (by decide) g_0001100 g_0001101

theorem g_000111 : Tree.Good D 51808 608 :=
  Tree.good_node' D 51808 608 3 51816 616 (by decide) (by decide) (by decide) (by decide) g_0001110 g_0001111

theorem g_00011 : Tree.Good D 51296 96 :=
  Tree.good_node' D 51296 96 9 51808 608 (by decide) (by decide) (by decide) (by decide) g_000110 g_000111

theorem g_0001 : Tree.Good D 51264 64 :=
  Tree.good_node' D 51264 64 5 51296 96 (by decide) (by decide) (by decide) (by decide) g_00010 g_00011

theorem g_000 : Tree.Good D 51200 0 :=
  Tree.good_node' D 51200 0 6 51264 64 (by decide) (by decide) (by decide) (by decide) g_0000 g_0001

theorem g_001000 : Tree.Good D 51808 16384 :=
  Tree.good_node' D 51808 16384 3 51816 16392 (by decide) (by decide) (by decide) (by decide) g_0010000 g_0010001

theorem g_001001 : Tree.Good D 51808 16896 :=
  Tree.good_node' D 51808 16896 3 51816 16904 (by decide) (by decide) (by decide) (by decide) g_0010010 g_0010011

theorem g_00100 : Tree.Good D 51296 16384 :=
  Tree.good_node' D 51296 16384 9 51808 16896 (by decide) (by decide) (by decide) (by decide) g_001000 g_001001

theorem g_001010 : Tree.Good D 51808 16416 :=
  Tree.good_node' D 51808 16416 3 51816 16424 (by decide) (by decide) (by decide) (by decide) g_0010100 g_0010101

theorem g_001011 : Tree.Good D 51808 16928 :=
  Tree.good_node' D 51808 16928 3 51816 16936 (by decide) (by decide) (by decide) (by decide) g_0010110 g_0010111

theorem g_00101 : Tree.Good D 51296 16416 :=
  Tree.good_node' D 51296 16416 9 51808 16928 (by decide) (by decide) (by decide) (by decide) g_001010 g_001011

theorem g_0010 : Tree.Good D 51264 16384 :=
  Tree.good_node' D 51264 16384 5 51296 16416 (by decide) (by decide) (by decide) (by decide) g_00100 g_00101

theorem g_001100 : Tree.Good D 51808 16448 :=
  Tree.good_node' D 51808 16448 3 51816 16456 (by decide) (by decide) (by decide) (by decide) g_0011000 g_0011001

theorem g_001101 : Tree.Good D 51808 16960 :=
  Tree.good_node' D 51808 16960 3 51816 16968 (by decide) (by decide) (by decide) (by decide) g_0011010 g_0011011

theorem g_00110 : Tree.Good D 51296 16448 :=
  Tree.good_node' D 51296 16448 9 51808 16960 (by decide) (by decide) (by decide) (by decide) g_001100 g_001101

theorem g_001110 : Tree.Good D 51808 16480 :=
  Tree.good_node' D 51808 16480 3 51816 16488 (by decide) (by decide) (by decide) (by decide) g_0011100 g_0011101

theorem g_001111 : Tree.Good D 51808 16992 :=
  Tree.good_node' D 51808 16992 3 51816 17000 (by decide) (by decide) (by decide) (by decide) g_0011110 g_0011111

theorem g_00111 : Tree.Good D 51296 16480 :=
  Tree.good_node' D 51296 16480 9 51808 16992 (by decide) (by decide) (by decide) (by decide) g_001110 g_001111

theorem g_0011 : Tree.Good D 51264 16448 :=
  Tree.good_node' D 51264 16448 5 51296 16480 (by decide) (by decide) (by decide) (by decide) g_00110 g_00111

theorem g_001 : Tree.Good D 51200 16384 :=
  Tree.good_node' D 51200 16384 6 51264 16448 (by decide) (by decide) (by decide) (by decide) g_0010 g_0011

theorem g_00 : Tree.Good D 34816 0 :=
  Tree.good_node' D 34816 0 14 51200 16384 (by decide) (by decide) (by decide) (by decide) g_000 g_001

theorem g_010000 : Tree.Good D 51808 2048 :=
  Tree.good_node' D 51808 2048 3 51816 2056 (by decide) (by decide) (by decide) (by decide) g_0100000 g_0100001

theorem g_010001 : Tree.Good D 51808 2560 :=
  Tree.good_node' D 51808 2560 3 51816 2568 (by decide) (by decide) (by decide) (by decide) g_0100010 g_0100011

theorem g_01000 : Tree.Good D 51296 2048 :=
  Tree.good_node' D 51296 2048 9 51808 2560 (by decide) (by decide) (by decide) (by decide) g_010000 g_010001

theorem g_010010 : Tree.Good D 51808 2080 :=
  Tree.good_node' D 51808 2080 3 51816 2088 (by decide) (by decide) (by decide) (by decide) g_0100100 g_0100101

theorem g_010011 : Tree.Good D 51808 2592 :=
  Tree.good_node' D 51808 2592 3 51816 2600 (by decide) (by decide) (by decide) (by decide) g_0100110 g_0100111

theorem g_01001 : Tree.Good D 51296 2080 :=
  Tree.good_node' D 51296 2080 9 51808 2592 (by decide) (by decide) (by decide) (by decide) g_010010 g_010011

theorem g_0100 : Tree.Good D 51264 2048 :=
  Tree.good_node' D 51264 2048 5 51296 2080 (by decide) (by decide) (by decide) (by decide) g_01000 g_01001

theorem g_010110 : Tree.Good D 51808 2144 :=
  Tree.good_node' D 51808 2144 3 51816 2152 (by decide) (by decide) (by decide) (by decide) g_0101100 g_0101101

theorem g_010111 : Tree.Good D 51808 2656 :=
  Tree.good_node' D 51808 2656 3 51816 2664 (by decide) (by decide) (by decide) (by decide) g_0101110 g_0101111

theorem g_01011 : Tree.Good D 51296 2144 :=
  Tree.good_node' D 51296 2144 9 51808 2656 (by decide) (by decide) (by decide) (by decide) g_010110 g_010111

theorem g_0101 : Tree.Good D 51264 2112 :=
  Tree.good_node' D 51264 2112 5 51296 2144 (by decide) (by decide) (by decide) (by decide) g_01010 g_01011

theorem g_010 : Tree.Good D 51200 2048 :=
  Tree.good_node' D 51200 2048 6 51264 2112 (by decide) (by decide) (by decide) (by decide) g_0100 g_0101

theorem g_011000 : Tree.Good D 51808 18432 :=
  Tree.good_node' D 51808 18432 3 51816 18440 (by decide) (by decide) (by decide) (by decide) g_0110000 g_0110001

theorem g_011001 : Tree.Good D 51808 18944 :=
  Tree.good_node' D 51808 18944 3 51816 18952 (by decide) (by decide) (by decide) (by decide) g_0110010 g_0110011

theorem g_01100 : Tree.Good D 51296 18432 :=
  Tree.good_node' D 51296 18432 9 51808 18944 (by decide) (by decide) (by decide) (by decide) g_011000 g_011001

theorem g_011010 : Tree.Good D 51808 18464 :=
  Tree.good_node' D 51808 18464 3 51816 18472 (by decide) (by decide) (by decide) (by decide) g_0110100 g_0110101

theorem g_011011 : Tree.Good D 51808 18976 :=
  Tree.good_node' D 51808 18976 3 51816 18984 (by decide) (by decide) (by decide) (by decide) g_0110110 g_0110111

theorem g_01101 : Tree.Good D 51296 18464 :=
  Tree.good_node' D 51296 18464 9 51808 18976 (by decide) (by decide) (by decide) (by decide) g_011010 g_011011

theorem g_0110 : Tree.Good D 51264 18432 :=
  Tree.good_node' D 51264 18432 5 51296 18464 (by decide) (by decide) (by decide) (by decide) g_01100 g_01101

theorem g_011100 : Tree.Good D 51808 18496 :=
  Tree.good_node' D 51808 18496 3 51816 18504 (by decide) (by decide) (by decide) (by decide) g_0111000 g_0111001

theorem g_011101 : Tree.Good D 51808 19008 :=
  Tree.good_node' D 51808 19008 3 51816 19016 (by decide) (by decide) (by decide) (by decide) g_0111010 g_0111011

theorem g_01110 : Tree.Good D 51296 18496 :=
  Tree.good_node' D 51296 18496 9 51808 19008 (by decide) (by decide) (by decide) (by decide) g_011100 g_011101

theorem g_011110 : Tree.Good D 51808 18528 :=
  Tree.good_node' D 51808 18528 3 51816 18536 (by decide) (by decide) (by decide) (by decide) g_0111100 g_0111101

theorem g_011111 : Tree.Good D 51808 19040 :=
  Tree.good_node' D 51808 19040 3 51816 19048 (by decide) (by decide) (by decide) (by decide) g_0111110 g_0111111

theorem g_01111 : Tree.Good D 51296 18528 :=
  Tree.good_node' D 51296 18528 9 51808 19040 (by decide) (by decide) (by decide) (by decide) g_011110 g_011111

theorem g_0111 : Tree.Good D 51264 18496 :=
  Tree.good_node' D 51264 18496 5 51296 18528 (by decide) (by decide) (by decide) (by decide) g_01110 g_01111

theorem g_011 : Tree.Good D 51200 18432 :=
  Tree.good_node' D 51200 18432 6 51264 18496 (by decide) (by decide) (by decide) (by decide) g_0110 g_0111

theorem g_01 : Tree.Good D 34816 2048 :=
  Tree.good_node' D 34816 2048 14 51200 18432 (by decide) (by decide) (by decide) (by decide) g_010 g_011

theorem g_0 : Tree.Good D 32768 0 :=
  Tree.good_node' D 32768 0 11 34816 2048 (by decide) (by decide) (by decide) (by decide) g_00 g_01

theorem g_100000 : Tree.Good D 51808 32768 :=
  Tree.good_node' D 51808 32768 3 51816 32776 (by decide) (by decide) (by decide) (by decide) g_1000000 g_1000001

theorem g_100001 : Tree.Good D 51808 33280 :=
  Tree.good_node' D 51808 33280 3 51816 33288 (by decide) (by decide) (by decide) (by decide) g_1000010 g_1000011

theorem g_10000 : Tree.Good D 51296 32768 :=
  Tree.good_node' D 51296 32768 9 51808 33280 (by decide) (by decide) (by decide) (by decide) g_100000 g_100001

theorem g_1000 : Tree.Good D 51264 32768 :=
  Tree.good_node' D 51264 32768 5 51296 32800 (by decide) (by decide) (by decide) (by decide) g_10000 g_10001

theorem g_100100 : Tree.Good D 51808 32832 :=
  Tree.good_node' D 51808 32832 3 51816 32840 (by decide) (by decide) (by decide) (by decide) g_1001000 g_1001001

theorem g_100101 : Tree.Good D 51808 33344 :=
  Tree.good_node' D 51808 33344 3 51816 33352 (by decide) (by decide) (by decide) (by decide) g_1001010 g_1001011

theorem g_10010 : Tree.Good D 51296 32832 :=
  Tree.good_node' D 51296 32832 9 51808 33344 (by decide) (by decide) (by decide) (by decide) g_100100 g_100101

theorem g_100110 : Tree.Good D 51808 32864 :=
  Tree.good_node' D 51808 32864 3 51816 32872 (by decide) (by decide) (by decide) (by decide) g_1001100 g_1001101

theorem g_100111 : Tree.Good D 51808 33376 :=
  Tree.good_node' D 51808 33376 3 51816 33384 (by decide) (by decide) (by decide) (by decide) g_1001110 g_1001111

theorem g_10011 : Tree.Good D 51296 32864 :=
  Tree.good_node' D 51296 32864 9 51808 33376 (by decide) (by decide) (by decide) (by decide) g_100110 g_100111

theorem g_1001 : Tree.Good D 51264 32832 :=
  Tree.good_node' D 51264 32832 5 51296 32864 (by decide) (by decide) (by decide) (by decide) g_10010 g_10011

theorem g_100 : Tree.Good D 51200 32768 :=
  Tree.good_node' D 51200 32768 6 51264 32832 (by decide) (by decide) (by decide) (by decide) g_1000 g_1001

theorem g_101010 : Tree.Good D 51808 49184 :=
  Tree.good_node' D 51808 49184 3 51816 49192 (by decide) (by decide) (by decide) (by decide) g_1010100 g_1010101

theorem g_101011 : Tree.Good D 51808 49696 :=
  Tree.good_node' D 51808 49696 3 51816 49704 (by decide) (by decide) (by decide) (by decide) g_1010110 g_1010111

theorem g_10101 : Tree.Good D 51296 49184 :=
  Tree.good_node' D 51296 49184 9 51808 49696 (by decide) (by decide) (by decide) (by decide) g_101010 g_101011

theorem g_1010 : Tree.Good D 51264 49152 :=
  Tree.good_node' D 51264 49152 5 51296 49184 (by decide) (by decide) (by decide) (by decide) g_10100 g_10101

theorem g_101100 : Tree.Good D 51808 49216 :=
  Tree.good_node' D 51808 49216 3 51816 49224 (by decide) (by decide) (by decide) (by decide) g_1011000 g_1011001

theorem g_101101 : Tree.Good D 51808 49728 :=
  Tree.good_node' D 51808 49728 3 51816 49736 (by decide) (by decide) (by decide) (by decide) g_1011010 g_1011011

theorem g_10110 : Tree.Good D 51296 49216 :=
  Tree.good_node' D 51296 49216 9 51808 49728 (by decide) (by decide) (by decide) (by decide) g_101100 g_101101

theorem g_101110 : Tree.Good D 51808 49248 :=
  Tree.good_node' D 51808 49248 3 51816 49256 (by decide) (by decide) (by decide) (by decide) g_1011100 g_1011101

theorem g_101111 : Tree.Good D 51808 49760 :=
  Tree.good_node' D 51808 49760 3 51816 49768 (by decide) (by decide) (by decide) (by decide) g_1011110 g_1011111

theorem g_10111 : Tree.Good D 51296 49248 :=
  Tree.good_node' D 51296 49248 9 51808 49760 (by decide) (by decide) (by decide) (by decide) g_101110 g_101111

theorem g_1011 : Tree.Good D 51264 49216 :=
  Tree.good_node' D 51264 49216 5 51296 49248 (by decide) (by decide) (by decide) (by decide) g_10110 g_10111

theorem g_101 : Tree.Good D 51200 49152 :=
  Tree.good_node' D 51200 49152 6 51264 49216 (by decide) (by decide) (by decide) (by decide) g_1010 g_1011

theorem g_10 : Tree.Good D 34816 32768 :=
  Tree.good_node' D 34816 32768 14 51200 49152 (by decide) (by decide) (by decide) (by decide) g_100 g_101

theorem g_110000 : Tree.Good D 51808 34816 :=
  Tree.good_node' D 51808 34816 3 51816 34824 (by decide) (by decide) (by decide) (by decide) g_1100000 g_1100001

theorem g_110001 : Tree.Good D 51808 35328 :=
  Tree.good_node' D 51808 35328 3 51816 35336 (by decide) (by decide) (by decide) (by decide) g_1100010 g_1100011

theorem g_11000 : Tree.Good D 51296 34816 :=
  Tree.good_node' D 51296 34816 9 51808 35328 (by decide) (by decide) (by decide) (by decide) g_110000 g_110001

theorem g_110010 : Tree.Good D 51808 34848 :=
  Tree.good_node' D 51808 34848 3 51816 34856 (by decide) (by decide) (by decide) (by decide) g_1100100 g_1100101

theorem g_110011 : Tree.Good D 51808 35360 :=
  Tree.good_node' D 51808 35360 3 51816 35368 (by decide) (by decide) (by decide) (by decide) g_1100110 g_1100111

theorem g_11001 : Tree.Good D 51296 34848 :=
  Tree.good_node' D 51296 34848 9 51808 35360 (by decide) (by decide) (by decide) (by decide) g_110010 g_110011

theorem g_1100 : Tree.Good D 51264 34816 :=
  Tree.good_node' D 51264 34816 5 51296 34848 (by decide) (by decide) (by decide) (by decide) g_11000 g_11001

theorem g_110100 : Tree.Good D 51808 34880 :=
  Tree.good_node' D 51808 34880 3 51816 34888 (by decide) (by decide) (by decide) (by decide) g_1101000 g_1101001

theorem g_110101 : Tree.Good D 51808 35392 :=
  Tree.good_node' D 51808 35392 3 51816 35400 (by decide) (by decide) (by decide) (by decide) g_1101010 g_1101011

theorem g_11010 : Tree.Good D 51296 34880 :=
  Tree.good_node' D 51296 34880 9 51808 35392 (by decide) (by decide) (by decide) (by decide) g_110100 g_110101

theorem g_1101 : Tree.Good D 51264 34880 :=
  Tree.good_node' D 51264 34880 5 51296 34912 (by decide) (by decide) (by decide) (by decide) g_11010 g_11011

theorem g_110 : Tree.Good D 51200 34816 :=
  Tree.good_node' D 51200 34816 6 51264 34880 (by decide) (by decide) (by decide) (by decide) g_1100 g_1101

theorem g_111000 : Tree.Good D 51808 51200 :=
  Tree.good_node' D 51808 51200 3 51816 51208 (by decide) (by decide) (by decide) (by decide) g_1110000 g_1110001

theorem g_111001 : Tree.Good D 51808 51712 :=
  Tree.good_node' D 51808 51712 3 51816 51720 (by decide) (by decide) (by decide) (by decide) g_1110010 g_1110011

theorem g_11100 : Tree.Good D 51296 51200 :=
  Tree.good_node' D 51296 51200 9 51808 51712 (by decide) (by decide) (by decide) (by decide) g_111000 g_111001

theorem g_111010 : Tree.Good D 51808 51232 :=
  Tree.good_node' D 51808 51232 3 51816 51240 (by decide) (by decide) (by decide) (by decide) g_1110100 g_1110101

theorem g_111011 : Tree.Good D 51808 51744 :=
  Tree.good_node' D 51808 51744 3 51816 51752 (by decide) (by decide) (by decide) (by decide) g_1110110 g_1110111

theorem g_11101 : Tree.Good D 51296 51232 :=
  Tree.good_node' D 51296 51232 9 51808 51744 (by decide) (by decide) (by decide) (by decide) g_111010 g_111011

theorem g_1110 : Tree.Good D 51264 51200 :=
  Tree.good_node' D 51264 51200 5 51296 51232 (by decide) (by decide) (by decide) (by decide) g_11100 g_11101

theorem g_111110 : Tree.Good D 51808 51296 :=
  Tree.good_node' D 51808 51296 3 51816 51304 (by decide) (by decide) (by decide) (by decide) g_1111100 g_1111101

theorem g_111111 : Tree.Good D 51808 51808 :=
  Tree.good_node' D 51808 51808 3 51816 51816 (by decide) (by decide) (by decide) (by decide) g_1111110 g_1111111

theorem g_11111 : Tree.Good D 51296 51296 :=
  Tree.good_node' D 51296 51296 9 51808 51808 (by decide) (by decide) (by decide) (by decide) g_111110 g_111111

theorem g_1111 : Tree.Good D 51264 51264 :=
  Tree.good_node' D 51264 51264 5 51296 51296 (by decide) (by decide) (by decide) (by decide) g_11110 g_11111

theorem g_111 : Tree.Good D 51200 51200 :=
  Tree.good_node' D 51200 51200 6 51264 51264 (by decide) (by decide) (by decide) (by decide) g_1110 g_1111

theorem g_11 : Tree.Good D 34816 34816 :=
  Tree.good_node' D 34816 34816 14 51200 51200 (by decide) (by decide) (by decide) (by decide) g_110 g_111

theorem g_1 : Tree.Good D 32768 32768 :=
  Tree.good_node' D 32768 32768 11 34816 34816 (by decide) (by decide) (by decide) (by decide) g_10 g_11

theorem g_root : Tree.Good D 0 0 :=
  Tree.good_node' D 0 0 15 32768 32768 (by decide) (by decide) (by decide) (by decide) g_0 g_1

theorem dist_lt (x y : Fin 17) : G.dist x y < 4 := by
  rw [dist_eq]; exact D_lt x y

theorem not_isMResolving (W : Finset (Fin 17)) (hW : W ≠ Finset.univ) : ¬ IsMResolving G W := by
  obtain ⟨u, v, huv, h⟩ := g_root W (fun w hw => by simp at hw) hW
  exact not_isMResolving_of_counts G W u v huv 4 dist_lt (fun d _ => by simpa only [dist_eq] using h d)

theorem univ_counts : ∀ u v : Fin 17, u ≠ v → ∃ d, d < 4 ∧
    ((Finset.univ : Finset (Fin 17)).filter (fun w => D u w = d)).card ≠
    ((Finset.univ : Finset (Fin 17)).filter (fun w => D v w = d)).card := by
  decide +kernel

theorem isMResolving_univ : IsMResolving G Finset.univ := by
  apply isMResolving_of_counts
  intro u v huv
  obtain ⟨d, -, hd⟩ := univ_counts u v huv
  exact ⟨d, by simpa only [dist_eq] using hd⟩

theorem mdim_eq : mdim G = 17 := by
  apply le_antisymm
  · calc mdim G ≤ ((Finset.univ : Finset (Fin 17)).card : ℕ∞) :=
          iInf₂_le (f := fun (W : Finset (Fin 17)) (_ : IsMResolving G W) => (W.card : ℕ∞))
            Finset.univ isMResolving_univ
      _ = 17 := by simp
  · refine le_iInf₂ (fun W hW => ?_)
    by_cases h : W = Finset.univ
    · subst h; simp
    · exact absurd hW (not_isMResolving W h)

end MultisetDim.Graph17
