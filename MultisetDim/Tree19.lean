module

public import MultisetDim.Tree19Part0
public import MultisetDim.Tree19Part1
public import MultisetDim.Tree19Part2
public import MultisetDim.Tree19Part3
public import MultisetDim.Counting

@[expose] public section

/-!
# No proper subset of `V(G)` is m-resolving, so `mdim G = 19`

The decision-tree certificate (`MultisetDim.Tree`): the subtrees below depth 7 are checked in
`Tree19Part*`; here they are glued with `Tree.good_node`.
-/

set_option linter.unusedSectionVars false

namespace MultisetDim.Graph19

theorem g_000010 : Tree.Good D 102665 32768 :=
  Tree.good_node' D 102665 32768 17 233737 163840 (by decide) (by decide) (by decide) (by decide) g_0000100 g_0000101

theorem g_000011 : Tree.Good D 102665 32776 :=
  Tree.good_node' D 102665 32776 17 233737 163848 (by decide) (by decide) (by decide) (by decide) g_0000110 g_0000111

theorem g_00001 : Tree.Good D 102657 32768 :=
  Tree.good_node' D 102657 32768 3 102665 32776 (by decide) (by decide) (by decide) (by decide) g_000010 g_000011

theorem g_0000 : Tree.Good D 69889 0 :=
  Tree.good_node' D 69889 0 15 102657 32768 (by decide) (by decide) (by decide) (by decide) g_00000 g_00001

theorem g_000100 : Tree.Good D 102665 256 :=
  Tree.good_node' D 102665 256 17 233737 131328 (by decide) (by decide) (by decide) (by decide) g_0001000 g_0001001

theorem g_000101 : Tree.Good D 102665 264 :=
  Tree.good_node' D 102665 264 17 233737 131336 (by decide) (by decide) (by decide) (by decide) g_0001010 g_0001011

theorem g_00010 : Tree.Good D 102657 256 :=
  Tree.good_node' D 102657 256 3 102665 264 (by decide) (by decide) (by decide) (by decide) g_000100 g_000101

theorem g_0001 : Tree.Good D 69889 256 :=
  Tree.good_node' D 69889 256 15 102657 33024 (by decide) (by decide) (by decide) (by decide) g_00010 g_00011

theorem g_000 : Tree.Good D 69633 0 :=
  Tree.good_node' D 69633 0 8 69889 256 (by decide) (by decide) (by decide) (by decide) g_0000 g_0001

theorem g_001000 : Tree.Good D 102665 65536 :=
  Tree.good_node' D 102665 65536 17 233737 196608 (by decide) (by decide) (by decide) (by decide) g_0010000 g_0010001

theorem g_001001 : Tree.Good D 102665 65544 :=
  Tree.good_node' D 102665 65544 17 233737 196616 (by decide) (by decide) (by decide) (by decide) g_0010010 g_0010011

theorem g_00100 : Tree.Good D 102657 65536 :=
  Tree.good_node' D 102657 65536 3 102665 65544 (by decide) (by decide) (by decide) (by decide) g_001000 g_001001

theorem g_001010 : Tree.Good D 102665 98304 :=
  Tree.good_node' D 102665 98304 17 233737 229376 (by decide) (by decide) (by decide) (by decide) g_0010100 g_0010101

theorem g_001011 : Tree.Good D 102665 98312 :=
  Tree.good_node' D 102665 98312 17 233737 229384 (by decide) (by decide) (by decide) (by decide) g_0010110 g_0010111

theorem g_00101 : Tree.Good D 102657 98304 :=
  Tree.good_node' D 102657 98304 3 102665 98312 (by decide) (by decide) (by decide) (by decide) g_001010 g_001011

theorem g_0010 : Tree.Good D 69889 65536 :=
  Tree.good_node' D 69889 65536 15 102657 98304 (by decide) (by decide) (by decide) (by decide) g_00100 g_00101

theorem g_001100 : Tree.Good D 102665 65792 :=
  Tree.good_node' D 102665 65792 17 233737 196864 (by decide) (by decide) (by decide) (by decide) g_0011000 g_0011001

theorem g_001101 : Tree.Good D 102665 65800 :=
  Tree.good_node' D 102665 65800 17 233737 196872 (by decide) (by decide) (by decide) (by decide) g_0011010 g_0011011

theorem g_00110 : Tree.Good D 102657 65792 :=
  Tree.good_node' D 102657 65792 3 102665 65800 (by decide) (by decide) (by decide) (by decide) g_001100 g_001101

theorem g_001110 : Tree.Good D 102665 98560 :=
  Tree.good_node' D 102665 98560 17 233737 229632 (by decide) (by decide) (by decide) (by decide) g_0011100 g_0011101

theorem g_001111 : Tree.Good D 102665 98568 :=
  Tree.good_node' D 102665 98568 17 233737 229640 (by decide) (by decide) (by decide) (by decide) g_0011110 g_0011111

theorem g_00111 : Tree.Good D 102657 98560 :=
  Tree.good_node' D 102657 98560 3 102665 98568 (by decide) (by decide) (by decide) (by decide) g_001110 g_001111

theorem g_0011 : Tree.Good D 69889 65792 :=
  Tree.good_node' D 69889 65792 15 102657 98560 (by decide) (by decide) (by decide) (by decide) g_00110 g_00111

theorem g_001 : Tree.Good D 69633 65536 :=
  Tree.good_node' D 69633 65536 8 69889 65792 (by decide) (by decide) (by decide) (by decide) g_0010 g_0011

theorem g_00 : Tree.Good D 4097 0 :=
  Tree.good_node' D 4097 0 16 69633 65536 (by decide) (by decide) (by decide) (by decide) g_000 g_001

theorem g_010000 : Tree.Good D 102665 1 :=
  Tree.good_node' D 102665 1 17 233737 131073 (by decide) (by decide) (by decide) (by decide) g_0100000 g_0100001

theorem g_010001 : Tree.Good D 102665 9 :=
  Tree.good_node' D 102665 9 17 233737 131081 (by decide) (by decide) (by decide) (by decide) g_0100010 g_0100011

theorem g_01000 : Tree.Good D 102657 1 :=
  Tree.good_node' D 102657 1 3 102665 9 (by decide) (by decide) (by decide) (by decide) g_010000 g_010001

theorem g_010010 : Tree.Good D 102665 32769 :=
  Tree.good_node' D 102665 32769 17 233737 163841 (by decide) (by decide) (by decide) (by decide) g_0100100 g_0100101

theorem g_010011 : Tree.Good D 102665 32777 :=
  Tree.good_node' D 102665 32777 17 233737 163849 (by decide) (by decide) (by decide) (by decide) g_0100110 g_0100111

theorem g_01001 : Tree.Good D 102657 32769 :=
  Tree.good_node' D 102657 32769 3 102665 32777 (by decide) (by decide) (by decide) (by decide) g_010010 g_010011

theorem g_0100 : Tree.Good D 69889 1 :=
  Tree.good_node' D 69889 1 15 102657 32769 (by decide) (by decide) (by decide) (by decide) g_01000 g_01001

theorem g_010100 : Tree.Good D 102665 257 :=
  Tree.good_node' D 102665 257 17 233737 131329 (by decide) (by decide) (by decide) (by decide) g_0101000 g_0101001

theorem g_010101 : Tree.Good D 102665 265 :=
  Tree.good_node' D 102665 265 17 233737 131337 (by decide) (by decide) (by decide) (by decide) g_0101010 g_0101011

theorem g_01010 : Tree.Good D 102657 257 :=
  Tree.good_node' D 102657 257 3 102665 265 (by decide) (by decide) (by decide) (by decide) g_010100 g_010101

theorem g_010110 : Tree.Good D 102665 33025 :=
  Tree.good_node' D 102665 33025 17 233737 164097 (by decide) (by decide) (by decide) (by decide) g_0101100 g_0101101

theorem g_010111 : Tree.Good D 102665 33033 :=
  Tree.good_node' D 102665 33033 17 233737 164105 (by decide) (by decide) (by decide) (by decide) g_0101110 g_0101111

theorem g_01011 : Tree.Good D 102657 33025 :=
  Tree.good_node' D 102657 33025 3 102665 33033 (by decide) (by decide) (by decide) (by decide) g_010110 g_010111

theorem g_0101 : Tree.Good D 69889 257 :=
  Tree.good_node' D 69889 257 15 102657 33025 (by decide) (by decide) (by decide) (by decide) g_01010 g_01011

theorem g_010 : Tree.Good D 69633 1 :=
  Tree.good_node' D 69633 1 8 69889 257 (by decide) (by decide) (by decide) (by decide) g_0100 g_0101

theorem g_011010 : Tree.Good D 102665 98305 :=
  Tree.good_node' D 102665 98305 17 233737 229377 (by decide) (by decide) (by decide) (by decide) g_0110100 g_0110101

theorem g_011011 : Tree.Good D 102665 98313 :=
  Tree.good_node' D 102665 98313 17 233737 229385 (by decide) (by decide) (by decide) (by decide) g_0110110 g_0110111

theorem g_01101 : Tree.Good D 102657 98305 :=
  Tree.good_node' D 102657 98305 3 102665 98313 (by decide) (by decide) (by decide) (by decide) g_011010 g_011011

theorem g_0110 : Tree.Good D 69889 65537 :=
  Tree.good_node' D 69889 65537 15 102657 98305 (by decide) (by decide) (by decide) (by decide) g_01100 g_01101

theorem g_011100 : Tree.Good D 102665 65793 :=
  Tree.good_node' D 102665 65793 17 233737 196865 (by decide) (by decide) (by decide) (by decide) g_0111000 g_0111001

theorem g_011101 : Tree.Good D 102665 65801 :=
  Tree.good_node' D 102665 65801 17 233737 196873 (by decide) (by decide) (by decide) (by decide) g_0111010 g_0111011

theorem g_01110 : Tree.Good D 102657 65793 :=
  Tree.good_node' D 102657 65793 3 102665 65801 (by decide) (by decide) (by decide) (by decide) g_011100 g_011101

theorem g_0111 : Tree.Good D 69889 65793 :=
  Tree.good_node' D 69889 65793 15 102657 98561 (by decide) (by decide) (by decide) (by decide) g_01110 g_01111

theorem g_011 : Tree.Good D 69633 65537 :=
  Tree.good_node' D 69633 65537 8 69889 65793 (by decide) (by decide) (by decide) (by decide) g_0110 g_0111

theorem g_01 : Tree.Good D 4097 1 :=
  Tree.good_node' D 4097 1 16 69633 65537 (by decide) (by decide) (by decide) (by decide) g_010 g_011

theorem g_0 : Tree.Good D 4096 0 :=
  Tree.good_node' D 4096 0 0 4097 1 (by decide) (by decide) (by decide) (by decide) g_00 g_01

theorem g_100000 : Tree.Good D 102665 4096 :=
  Tree.good_node' D 102665 4096 17 233737 135168 (by decide) (by decide) (by decide) (by decide) g_1000000 g_1000001

theorem g_100001 : Tree.Good D 102665 4104 :=
  Tree.good_node' D 102665 4104 17 233737 135176 (by decide) (by decide) (by decide) (by decide) g_1000010 g_1000011

theorem g_10000 : Tree.Good D 102657 4096 :=
  Tree.good_node' D 102657 4096 3 102665 4104 (by decide) (by decide) (by decide) (by decide) g_100000 g_100001

theorem g_100010 : Tree.Good D 102665 36864 :=
  Tree.good_node' D 102665 36864 17 233737 167936 (by decide) (by decide) (by decide) (by decide) g_1000100 g_1000101

theorem g_100011 : Tree.Good D 102665 36872 :=
  Tree.good_node' D 102665 36872 17 233737 167944 (by decide) (by decide) (by decide) (by decide) g_1000110 g_1000111

theorem g_10001 : Tree.Good D 102657 36864 :=
  Tree.good_node' D 102657 36864 3 102665 36872 (by decide) (by decide) (by decide) (by decide) g_100010 g_100011

theorem g_1000 : Tree.Good D 69889 4096 :=
  Tree.good_node' D 69889 4096 15 102657 36864 (by decide) (by decide) (by decide) (by decide) g_10000 g_10001

theorem g_100100 : Tree.Good D 102665 4352 :=
  Tree.good_node' D 102665 4352 17 233737 135424 (by decide) (by decide) (by decide) (by decide) g_1001000 g_1001001

theorem g_100101 : Tree.Good D 102665 4360 :=
  Tree.good_node' D 102665 4360 17 233737 135432 (by decide) (by decide) (by decide) (by decide) g_1001010 g_1001011

theorem g_10010 : Tree.Good D 102657 4352 :=
  Tree.good_node' D 102657 4352 3 102665 4360 (by decide) (by decide) (by decide) (by decide) g_100100 g_100101

theorem g_100110 : Tree.Good D 102665 37120 :=
  Tree.good_node' D 102665 37120 17 233737 168192 (by decide) (by decide) (by decide) (by decide) g_1001100 g_1001101

theorem g_100111 : Tree.Good D 102665 37128 :=
  Tree.good_node' D 102665 37128 17 233737 168200 (by decide) (by decide) (by decide) (by decide) g_1001110 g_1001111

theorem g_10011 : Tree.Good D 102657 37120 :=
  Tree.good_node' D 102657 37120 3 102665 37128 (by decide) (by decide) (by decide) (by decide) g_100110 g_100111

theorem g_1001 : Tree.Good D 69889 4352 :=
  Tree.good_node' D 69889 4352 15 102657 37120 (by decide) (by decide) (by decide) (by decide) g_10010 g_10011

theorem g_100 : Tree.Good D 69633 4096 :=
  Tree.good_node' D 69633 4096 8 69889 4352 (by decide) (by decide) (by decide) (by decide) g_1000 g_1001

theorem g_101000 : Tree.Good D 102665 69632 :=
  Tree.good_node' D 102665 69632 17 233737 200704 (by decide) (by decide) (by decide) (by decide) g_1010000 g_1010001

theorem g_101001 : Tree.Good D 102665 69640 :=
  Tree.good_node' D 102665 69640 17 233737 200712 (by decide) (by decide) (by decide) (by decide) g_1010010 g_1010011

theorem g_10100 : Tree.Good D 102657 69632 :=
  Tree.good_node' D 102657 69632 3 102665 69640 (by decide) (by decide) (by decide) (by decide) g_101000 g_101001

theorem g_101010 : Tree.Good D 102665 102400 :=
  Tree.good_node' D 102665 102400 17 233737 233472 (by decide) (by decide) (by decide) (by decide) g_1010100 g_1010101

theorem g_101011 : Tree.Good D 102665 102408 :=
  Tree.good_node' D 102665 102408 17 233737 233480 (by decide) (by decide) (by decide) (by decide) g_1010110 g_1010111

theorem g_10101 : Tree.Good D 102657 102400 :=
  Tree.good_node' D 102657 102400 3 102665 102408 (by decide) (by decide) (by decide) (by decide) g_101010 g_101011

theorem g_1010 : Tree.Good D 69889 69632 :=
  Tree.good_node' D 69889 69632 15 102657 102400 (by decide) (by decide) (by decide) (by decide) g_10100 g_10101

theorem g_101100 : Tree.Good D 102665 69888 :=
  Tree.good_node' D 102665 69888 17 233737 200960 (by decide) (by decide) (by decide) (by decide) g_1011000 g_1011001

theorem g_101101 : Tree.Good D 102665 69896 :=
  Tree.good_node' D 102665 69896 17 233737 200968 (by decide) (by decide) (by decide) (by decide) g_1011010 g_1011011

theorem g_10110 : Tree.Good D 102657 69888 :=
  Tree.good_node' D 102657 69888 3 102665 69896 (by decide) (by decide) (by decide) (by decide) g_101100 g_101101

theorem g_101110 : Tree.Good D 102665 102656 :=
  Tree.good_node' D 102665 102656 17 233737 233728 (by decide) (by decide) (by decide) (by decide) g_1011100 g_1011101

theorem g_101111 : Tree.Good D 102665 102664 :=
  Tree.good_node' D 102665 102664 17 233737 233736 (by decide) (by decide) (by decide) (by decide) g_1011110 g_1011111

theorem g_10111 : Tree.Good D 102657 102656 :=
  Tree.good_node' D 102657 102656 3 102665 102664 (by decide) (by decide) (by decide) (by decide) g_101110 g_101111

theorem g_1011 : Tree.Good D 69889 69888 :=
  Tree.good_node' D 69889 69888 15 102657 102656 (by decide) (by decide) (by decide) (by decide) g_10110 g_10111

theorem g_101 : Tree.Good D 69633 69632 :=
  Tree.good_node' D 69633 69632 8 69889 69888 (by decide) (by decide) (by decide) (by decide) g_1010 g_1011

theorem g_10 : Tree.Good D 4097 4096 :=
  Tree.good_node' D 4097 4096 16 69633 69632 (by decide) (by decide) (by decide) (by decide) g_100 g_101

theorem g_110010 : Tree.Good D 102665 36865 :=
  Tree.good_node' D 102665 36865 17 233737 167937 (by decide) (by decide) (by decide) (by decide) g_1100100 g_1100101

theorem g_110011 : Tree.Good D 102665 36873 :=
  Tree.good_node' D 102665 36873 17 233737 167945 (by decide) (by decide) (by decide) (by decide) g_1100110 g_1100111

theorem g_11001 : Tree.Good D 102657 36865 :=
  Tree.good_node' D 102657 36865 3 102665 36873 (by decide) (by decide) (by decide) (by decide) g_110010 g_110011

theorem g_1100 : Tree.Good D 69889 4097 :=
  Tree.good_node' D 69889 4097 15 102657 36865 (by decide) (by decide) (by decide) (by decide) g_11000 g_11001

theorem g_110100 : Tree.Good D 102665 4353 :=
  Tree.good_node' D 102665 4353 17 233737 135425 (by decide) (by decide) (by decide) (by decide) g_1101000 g_1101001

theorem g_110101 : Tree.Good D 102665 4361 :=
  Tree.good_node' D 102665 4361 17 233737 135433 (by decide) (by decide) (by decide) (by decide) g_1101010 g_1101011

theorem g_11010 : Tree.Good D 102657 4353 :=
  Tree.good_node' D 102657 4353 3 102665 4361 (by decide) (by decide) (by decide) (by decide) g_110100 g_110101

theorem g_1101 : Tree.Good D 69889 4353 :=
  Tree.good_node' D 69889 4353 15 102657 37121 (by decide) (by decide) (by decide) (by decide) g_11010 g_11011

theorem g_110 : Tree.Good D 69633 4097 :=
  Tree.good_node' D 69633 4097 8 69889 4353 (by decide) (by decide) (by decide) (by decide) g_1100 g_1101

theorem g_111000 : Tree.Good D 102665 69633 :=
  Tree.good_node' D 102665 69633 17 233737 200705 (by decide) (by decide) (by decide) (by decide) g_1110000 g_1110001

theorem g_111001 : Tree.Good D 102665 69641 :=
  Tree.good_node' D 102665 69641 17 233737 200713 (by decide) (by decide) (by decide) (by decide) g_1110010 g_1110011

theorem g_11100 : Tree.Good D 102657 69633 :=
  Tree.good_node' D 102657 69633 3 102665 69641 (by decide) (by decide) (by decide) (by decide) g_111000 g_111001

theorem g_111010 : Tree.Good D 102665 102401 :=
  Tree.good_node' D 102665 102401 17 233737 233473 (by decide) (by decide) (by decide) (by decide) g_1110100 g_1110101

theorem g_111011 : Tree.Good D 102665 102409 :=
  Tree.good_node' D 102665 102409 17 233737 233481 (by decide) (by decide) (by decide) (by decide) g_1110110 g_1110111

theorem g_11101 : Tree.Good D 102657 102401 :=
  Tree.good_node' D 102657 102401 3 102665 102409 (by decide) (by decide) (by decide) (by decide) g_111010 g_111011

theorem g_1110 : Tree.Good D 69889 69633 :=
  Tree.good_node' D 69889 69633 15 102657 102401 (by decide) (by decide) (by decide) (by decide) g_11100 g_11101

theorem g_111100 : Tree.Good D 102665 69889 :=
  Tree.good_node' D 102665 69889 17 233737 200961 (by decide) (by decide) (by decide) (by decide) g_1111000 g_1111001

theorem g_111101 : Tree.Good D 102665 69897 :=
  Tree.good_node' D 102665 69897 17 233737 200969 (by decide) (by decide) (by decide) (by decide) g_1111010 g_1111011

theorem g_11110 : Tree.Good D 102657 69889 :=
  Tree.good_node' D 102657 69889 3 102665 69897 (by decide) (by decide) (by decide) (by decide) g_111100 g_111101

theorem g_111110 : Tree.Good D 102665 102657 :=
  Tree.good_node' D 102665 102657 17 233737 233729 (by decide) (by decide) (by decide) (by decide) g_1111100 g_1111101

theorem g_111111 : Tree.Good D 102665 102665 :=
  Tree.good_node' D 102665 102665 17 233737 233737 (by decide) (by decide) (by decide) (by decide) g_1111110 g_1111111

theorem g_11111 : Tree.Good D 102657 102657 :=
  Tree.good_node' D 102657 102657 3 102665 102665 (by decide) (by decide) (by decide) (by decide) g_111110 g_111111

theorem g_1111 : Tree.Good D 69889 69889 :=
  Tree.good_node' D 69889 69889 15 102657 102657 (by decide) (by decide) (by decide) (by decide) g_11110 g_11111

theorem g_111 : Tree.Good D 69633 69633 :=
  Tree.good_node' D 69633 69633 8 69889 69889 (by decide) (by decide) (by decide) (by decide) g_1110 g_1111

theorem g_11 : Tree.Good D 4097 4097 :=
  Tree.good_node' D 4097 4097 16 69633 69633 (by decide) (by decide) (by decide) (by decide) g_110 g_111

theorem g_1 : Tree.Good D 4096 4096 :=
  Tree.good_node' D 4096 4096 0 4097 4097 (by decide) (by decide) (by decide) (by decide) g_10 g_11

theorem g_root : Tree.Good D 0 0 :=
  Tree.good_node' D 0 0 12 4096 4096 (by decide) (by decide) (by decide) (by decide) g_0 g_1

theorem dist_lt (x y : Fin 19) : G.dist x y < 4 := by
  rw [dist_eq]; exact D_lt x y

theorem not_isMResolving (W : Finset (Fin 19)) (hW : W ≠ Finset.univ) : ¬ IsMResolving G W := by
  obtain ⟨u, v, huv, h⟩ := g_root W (fun w hw => by simp at hw) hW
  exact not_isMResolving_of_counts G W u v huv 4 dist_lt (fun d _ => by simpa only [dist_eq] using h d)

theorem univ_counts : ∀ u v : Fin 19, u ≠ v → ∃ d, d < 4 ∧
    ((Finset.univ : Finset (Fin 19)).filter (fun w => D u w = d)).card ≠
    ((Finset.univ : Finset (Fin 19)).filter (fun w => D v w = d)).card := by
  decide +kernel

theorem isMResolving_univ : IsMResolving G Finset.univ := by
  apply isMResolving_of_counts
  intro u v huv
  obtain ⟨d, -, hd⟩ := univ_counts u v huv
  exact ⟨d, by simpa only [dist_eq] using hd⟩

theorem mdim_eq : mdim G = 19 := by
  apply le_antisymm
  · calc mdim G ≤ ((Finset.univ : Finset (Fin 19)).card : ℕ∞) :=
          iInf₂_le (f := fun (W : Finset (Fin 19)) (_ : IsMResolving G W) => (W.card : ℕ∞))
            Finset.univ isMResolving_univ
      _ = 19 := by simp
  · refine le_iInf₂ (fun W hW => ?_)
    by_cases h : W = Finset.univ
    · subst h; simp
    · exact absurd hW (not_isMResolving W h)

end MultisetDim.Graph19
