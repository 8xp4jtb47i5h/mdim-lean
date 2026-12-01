module

public import MultisetDim.Tree18Part0
public import MultisetDim.Tree18Part1
public import MultisetDim.Tree18Part2
public import MultisetDim.Tree18Part3
public import MultisetDim.Counting

@[expose] public section

/-!
# No proper subset of `V(G)` is m-resolving, so `mdim G = 18`

The decision-tree certificate (`MultisetDim.Tree`): the subtrees below depth 7 are checked in
`Tree18Part*`; here they are glued with `Tree.good_node`.
-/

set_option linter.unusedSectionVars false

namespace MultisetDim.Graph18

theorem g_000100 : Tree.Good D 21041 512 :=
  Tree.good_node' D 21041 512 2 21045 516 (by decide) (by decide) (by decide) (by decide) g_0001000 g_0001001

theorem g_000101 : Tree.Good D 21041 544 :=
  Tree.good_node' D 21041 544 2 21045 548 (by decide) (by decide) (by decide) (by decide) g_0001010 g_0001011

theorem g_00010 : Tree.Good D 21009 512 :=
  Tree.good_node' D 21009 512 5 21041 544 (by decide) (by decide) (by decide) (by decide) g_000100 g_000101

theorem g_000110 : Tree.Good D 21041 16896 :=
  Tree.good_node' D 21041 16896 2 21045 16900 (by decide) (by decide) (by decide) (by decide) g_0001100 g_0001101

theorem g_000111 : Tree.Good D 21041 16928 :=
  Tree.good_node' D 21041 16928 2 21045 16932 (by decide) (by decide) (by decide) (by decide) g_0001110 g_0001111

theorem g_00011 : Tree.Good D 21009 16896 :=
  Tree.good_node' D 21009 16896 5 21041 16928 (by decide) (by decide) (by decide) (by decide) g_000110 g_000111

theorem g_0001 : Tree.Good D 4625 512 :=
  Tree.good_node' D 4625 512 14 21009 16896 (by decide) (by decide) (by decide) (by decide) g_00010 g_00011

theorem g_000 : Tree.Good D 4113 0 :=
  Tree.good_node' D 4113 0 9 4625 512 (by decide) (by decide) (by decide) (by decide) g_0000 g_0001

theorem g_001000 : Tree.Good D 21041 16 :=
  Tree.good_node' D 21041 16 2 21045 20 (by decide) (by decide) (by decide) (by decide) g_0010000 g_0010001

theorem g_001001 : Tree.Good D 21041 48 :=
  Tree.good_node' D 21041 48 2 21045 52 (by decide) (by decide) (by decide) (by decide) g_0010010 g_0010011

theorem g_00100 : Tree.Good D 21009 16 :=
  Tree.good_node' D 21009 16 5 21041 48 (by decide) (by decide) (by decide) (by decide) g_001000 g_001001

theorem g_001010 : Tree.Good D 21041 16400 :=
  Tree.good_node' D 21041 16400 2 21045 16404 (by decide) (by decide) (by decide) (by decide) g_0010100 g_0010101

theorem g_001011 : Tree.Good D 21041 16432 :=
  Tree.good_node' D 21041 16432 2 21045 16436 (by decide) (by decide) (by decide) (by decide) g_0010110 g_0010111

theorem g_00101 : Tree.Good D 21009 16400 :=
  Tree.good_node' D 21009 16400 5 21041 16432 (by decide) (by decide) (by decide) (by decide) g_001010 g_001011

theorem g_0010 : Tree.Good D 4625 16 :=
  Tree.good_node' D 4625 16 14 21009 16400 (by decide) (by decide) (by decide) (by decide) g_00100 g_00101

theorem g_001 : Tree.Good D 4113 16 :=
  Tree.good_node' D 4113 16 9 4625 528 (by decide) (by decide) (by decide) (by decide) g_0010 g_0011

theorem g_00 : Tree.Good D 4097 0 :=
  Tree.good_node' D 4097 0 4 4113 16 (by decide) (by decide) (by decide) (by decide) g_000 g_001

theorem g_010000 : Tree.Good D 21041 1 :=
  Tree.good_node' D 21041 1 2 21045 5 (by decide) (by decide) (by decide) (by decide) g_0100000 g_0100001

theorem g_010001 : Tree.Good D 21041 33 :=
  Tree.good_node' D 21041 33 2 21045 37 (by decide) (by decide) (by decide) (by decide) g_0100010 g_0100011

theorem g_01000 : Tree.Good D 21009 1 :=
  Tree.good_node' D 21009 1 5 21041 33 (by decide) (by decide) (by decide) (by decide) g_010000 g_010001

theorem g_010010 : Tree.Good D 21041 16385 :=
  Tree.good_node' D 21041 16385 2 21045 16389 (by decide) (by decide) (by decide) (by decide) g_0100100 g_0100101

theorem g_010011 : Tree.Good D 21041 16417 :=
  Tree.good_node' D 21041 16417 2 21045 16421 (by decide) (by decide) (by decide) (by decide) g_0100110 g_0100111

theorem g_01001 : Tree.Good D 21009 16385 :=
  Tree.good_node' D 21009 16385 5 21041 16417 (by decide) (by decide) (by decide) (by decide) g_010010 g_010011

theorem g_0100 : Tree.Good D 4625 1 :=
  Tree.good_node' D 4625 1 14 21009 16385 (by decide) (by decide) (by decide) (by decide) g_01000 g_01001

theorem g_010100 : Tree.Good D 21041 513 :=
  Tree.good_node' D 21041 513 2 21045 517 (by decide) (by decide) (by decide) (by decide) g_0101000 g_0101001

theorem g_010101 : Tree.Good D 21041 545 :=
  Tree.good_node' D 21041 545 2 21045 549 (by decide) (by decide) (by decide) (by decide) g_0101010 g_0101011

theorem g_01010 : Tree.Good D 21009 513 :=
  Tree.good_node' D 21009 513 5 21041 545 (by decide) (by decide) (by decide) (by decide) g_010100 g_010101

theorem g_010110 : Tree.Good D 21041 16897 :=
  Tree.good_node' D 21041 16897 2 21045 16901 (by decide) (by decide) (by decide) (by decide) g_0101100 g_0101101

theorem g_010111 : Tree.Good D 21041 16929 :=
  Tree.good_node' D 21041 16929 2 21045 16933 (by decide) (by decide) (by decide) (by decide) g_0101110 g_0101111

theorem g_01011 : Tree.Good D 21009 16897 :=
  Tree.good_node' D 21009 16897 5 21041 16929 (by decide) (by decide) (by decide) (by decide) g_010110 g_010111

theorem g_0101 : Tree.Good D 4625 513 :=
  Tree.good_node' D 4625 513 14 21009 16897 (by decide) (by decide) (by decide) (by decide) g_01010 g_01011

theorem g_010 : Tree.Good D 4113 1 :=
  Tree.good_node' D 4113 1 9 4625 513 (by decide) (by decide) (by decide) (by decide) g_0100 g_0101

theorem g_011000 : Tree.Good D 21041 17 :=
  Tree.good_node' D 21041 17 2 21045 21 (by decide) (by decide) (by decide) (by decide) g_0110000 g_0110001

theorem g_011001 : Tree.Good D 21041 49 :=
  Tree.good_node' D 21041 49 2 21045 53 (by decide) (by decide) (by decide) (by decide) g_0110010 g_0110011

theorem g_01100 : Tree.Good D 21009 17 :=
  Tree.good_node' D 21009 17 5 21041 49 (by decide) (by decide) (by decide) (by decide) g_011000 g_011001

theorem g_011010 : Tree.Good D 21041 16401 :=
  Tree.good_node' D 21041 16401 2 21045 16405 (by decide) (by decide) (by decide) (by decide) g_0110100 g_0110101

theorem g_011011 : Tree.Good D 21041 16433 :=
  Tree.good_node' D 21041 16433 2 21045 16437 (by decide) (by decide) (by decide) (by decide) g_0110110 g_0110111

theorem g_01101 : Tree.Good D 21009 16401 :=
  Tree.good_node' D 21009 16401 5 21041 16433 (by decide) (by decide) (by decide) (by decide) g_011010 g_011011

theorem g_0110 : Tree.Good D 4625 17 :=
  Tree.good_node' D 4625 17 14 21009 16401 (by decide) (by decide) (by decide) (by decide) g_01100 g_01101

theorem g_011100 : Tree.Good D 21041 529 :=
  Tree.good_node' D 21041 529 2 21045 533 (by decide) (by decide) (by decide) (by decide) g_0111000 g_0111001

theorem g_011101 : Tree.Good D 21041 561 :=
  Tree.good_node' D 21041 561 2 21045 565 (by decide) (by decide) (by decide) (by decide) g_0111010 g_0111011

theorem g_01110 : Tree.Good D 21009 529 :=
  Tree.good_node' D 21009 529 5 21041 561 (by decide) (by decide) (by decide) (by decide) g_011100 g_011101

theorem g_011110 : Tree.Good D 21041 16913 :=
  Tree.good_node' D 21041 16913 2 21045 16917 (by decide) (by decide) (by decide) (by decide) g_0111100 g_0111101

theorem g_011111 : Tree.Good D 21041 16945 :=
  Tree.good_node' D 21041 16945 2 21045 16949 (by decide) (by decide) (by decide) (by decide) g_0111110 g_0111111

theorem g_01111 : Tree.Good D 21009 16913 :=
  Tree.good_node' D 21009 16913 5 21041 16945 (by decide) (by decide) (by decide) (by decide) g_011110 g_011111

theorem g_0111 : Tree.Good D 4625 529 :=
  Tree.good_node' D 4625 529 14 21009 16913 (by decide) (by decide) (by decide) (by decide) g_01110 g_01111

theorem g_011 : Tree.Good D 4113 17 :=
  Tree.good_node' D 4113 17 9 4625 529 (by decide) (by decide) (by decide) (by decide) g_0110 g_0111

theorem g_01 : Tree.Good D 4097 1 :=
  Tree.good_node' D 4097 1 4 4113 17 (by decide) (by decide) (by decide) (by decide) g_010 g_011

theorem g_0 : Tree.Good D 4096 0 :=
  Tree.good_node' D 4096 0 0 4097 1 (by decide) (by decide) (by decide) (by decide) g_00 g_01

theorem g_100000 : Tree.Good D 21041 4096 :=
  Tree.good_node' D 21041 4096 2 21045 4100 (by decide) (by decide) (by decide) (by decide) g_1000000 g_1000001

theorem g_100001 : Tree.Good D 21041 4128 :=
  Tree.good_node' D 21041 4128 2 21045 4132 (by decide) (by decide) (by decide) (by decide) g_1000010 g_1000011

theorem g_10000 : Tree.Good D 21009 4096 :=
  Tree.good_node' D 21009 4096 5 21041 4128 (by decide) (by decide) (by decide) (by decide) g_100000 g_100001

theorem g_100010 : Tree.Good D 21041 20480 :=
  Tree.good_node' D 21041 20480 2 21045 20484 (by decide) (by decide) (by decide) (by decide) g_1000100 g_1000101

theorem g_100011 : Tree.Good D 21041 20512 :=
  Tree.good_node' D 21041 20512 2 21045 20516 (by decide) (by decide) (by decide) (by decide) g_1000110 g_1000111

theorem g_10001 : Tree.Good D 21009 20480 :=
  Tree.good_node' D 21009 20480 5 21041 20512 (by decide) (by decide) (by decide) (by decide) g_100010 g_100011

theorem g_1000 : Tree.Good D 4625 4096 :=
  Tree.good_node' D 4625 4096 14 21009 20480 (by decide) (by decide) (by decide) (by decide) g_10000 g_10001

theorem g_100100 : Tree.Good D 21041 4608 :=
  Tree.good_node' D 21041 4608 2 21045 4612 (by decide) (by decide) (by decide) (by decide) g_1001000 g_1001001

theorem g_100101 : Tree.Good D 21041 4640 :=
  Tree.good_node' D 21041 4640 2 21045 4644 (by decide) (by decide) (by decide) (by decide) g_1001010 g_1001011

theorem g_10010 : Tree.Good D 21009 4608 :=
  Tree.good_node' D 21009 4608 5 21041 4640 (by decide) (by decide) (by decide) (by decide) g_100100 g_100101

theorem g_100110 : Tree.Good D 21041 20992 :=
  Tree.good_node' D 21041 20992 2 21045 20996 (by decide) (by decide) (by decide) (by decide) g_1001100 g_1001101

theorem g_100111 : Tree.Good D 21041 21024 :=
  Tree.good_node' D 21041 21024 2 21045 21028 (by decide) (by decide) (by decide) (by decide) g_1001110 g_1001111

theorem g_10011 : Tree.Good D 21009 20992 :=
  Tree.good_node' D 21009 20992 5 21041 21024 (by decide) (by decide) (by decide) (by decide) g_100110 g_100111

theorem g_1001 : Tree.Good D 4625 4608 :=
  Tree.good_node' D 4625 4608 14 21009 20992 (by decide) (by decide) (by decide) (by decide) g_10010 g_10011

theorem g_100 : Tree.Good D 4113 4096 :=
  Tree.good_node' D 4113 4096 9 4625 4608 (by decide) (by decide) (by decide) (by decide) g_1000 g_1001

theorem g_101000 : Tree.Good D 21041 4112 :=
  Tree.good_node' D 21041 4112 2 21045 4116 (by decide) (by decide) (by decide) (by decide) g_1010000 g_1010001

theorem g_101001 : Tree.Good D 21041 4144 :=
  Tree.good_node' D 21041 4144 2 21045 4148 (by decide) (by decide) (by decide) (by decide) g_1010010 g_1010011

theorem g_10100 : Tree.Good D 21009 4112 :=
  Tree.good_node' D 21009 4112 5 21041 4144 (by decide) (by decide) (by decide) (by decide) g_101000 g_101001

theorem g_101010 : Tree.Good D 21041 20496 :=
  Tree.good_node' D 21041 20496 2 21045 20500 (by decide) (by decide) (by decide) (by decide) g_1010100 g_1010101

theorem g_101011 : Tree.Good D 21041 20528 :=
  Tree.good_node' D 21041 20528 2 21045 20532 (by decide) (by decide) (by decide) (by decide) g_1010110 g_1010111

theorem g_10101 : Tree.Good D 21009 20496 :=
  Tree.good_node' D 21009 20496 5 21041 20528 (by decide) (by decide) (by decide) (by decide) g_101010 g_101011

theorem g_1010 : Tree.Good D 4625 4112 :=
  Tree.good_node' D 4625 4112 14 21009 20496 (by decide) (by decide) (by decide) (by decide) g_10100 g_10101

theorem g_101100 : Tree.Good D 21041 4624 :=
  Tree.good_node' D 21041 4624 2 21045 4628 (by decide) (by decide) (by decide) (by decide) g_1011000 g_1011001

theorem g_101101 : Tree.Good D 21041 4656 :=
  Tree.good_node' D 21041 4656 2 21045 4660 (by decide) (by decide) (by decide) (by decide) g_1011010 g_1011011

theorem g_10110 : Tree.Good D 21009 4624 :=
  Tree.good_node' D 21009 4624 5 21041 4656 (by decide) (by decide) (by decide) (by decide) g_101100 g_101101

theorem g_101110 : Tree.Good D 21041 21008 :=
  Tree.good_node' D 21041 21008 2 21045 21012 (by decide) (by decide) (by decide) (by decide) g_1011100 g_1011101

theorem g_101111 : Tree.Good D 21041 21040 :=
  Tree.good_node' D 21041 21040 2 21045 21044 (by decide) (by decide) (by decide) (by decide) g_1011110 g_1011111

theorem g_10111 : Tree.Good D 21009 21008 :=
  Tree.good_node' D 21009 21008 5 21041 21040 (by decide) (by decide) (by decide) (by decide) g_101110 g_101111

theorem g_1011 : Tree.Good D 4625 4624 :=
  Tree.good_node' D 4625 4624 14 21009 21008 (by decide) (by decide) (by decide) (by decide) g_10110 g_10111

theorem g_101 : Tree.Good D 4113 4112 :=
  Tree.good_node' D 4113 4112 9 4625 4624 (by decide) (by decide) (by decide) (by decide) g_1010 g_1011

theorem g_10 : Tree.Good D 4097 4096 :=
  Tree.good_node' D 4097 4096 4 4113 4112 (by decide) (by decide) (by decide) (by decide) g_100 g_101

theorem g_110000 : Tree.Good D 21041 4097 :=
  Tree.good_node' D 21041 4097 2 21045 4101 (by decide) (by decide) (by decide) (by decide) g_1100000 g_1100001

theorem g_110001 : Tree.Good D 21041 4129 :=
  Tree.good_node' D 21041 4129 2 21045 4133 (by decide) (by decide) (by decide) (by decide) g_1100010 g_1100011

theorem g_11000 : Tree.Good D 21009 4097 :=
  Tree.good_node' D 21009 4097 5 21041 4129 (by decide) (by decide) (by decide) (by decide) g_110000 g_110001

theorem g_110010 : Tree.Good D 21041 20481 :=
  Tree.good_node' D 21041 20481 2 21045 20485 (by decide) (by decide) (by decide) (by decide) g_1100100 g_1100101

theorem g_110011 : Tree.Good D 21041 20513 :=
  Tree.good_node' D 21041 20513 2 21045 20517 (by decide) (by decide) (by decide) (by decide) g_1100110 g_1100111

theorem g_11001 : Tree.Good D 21009 20481 :=
  Tree.good_node' D 21009 20481 5 21041 20513 (by decide) (by decide) (by decide) (by decide) g_110010 g_110011

theorem g_1100 : Tree.Good D 4625 4097 :=
  Tree.good_node' D 4625 4097 14 21009 20481 (by decide) (by decide) (by decide) (by decide) g_11000 g_11001

theorem g_110100 : Tree.Good D 21041 4609 :=
  Tree.good_node' D 21041 4609 2 21045 4613 (by decide) (by decide) (by decide) (by decide) g_1101000 g_1101001

theorem g_110101 : Tree.Good D 21041 4641 :=
  Tree.good_node' D 21041 4641 2 21045 4645 (by decide) (by decide) (by decide) (by decide) g_1101010 g_1101011

theorem g_11010 : Tree.Good D 21009 4609 :=
  Tree.good_node' D 21009 4609 5 21041 4641 (by decide) (by decide) (by decide) (by decide) g_110100 g_110101

theorem g_110110 : Tree.Good D 21041 20993 :=
  Tree.good_node' D 21041 20993 2 21045 20997 (by decide) (by decide) (by decide) (by decide) g_1101100 g_1101101

theorem g_110111 : Tree.Good D 21041 21025 :=
  Tree.good_node' D 21041 21025 2 21045 21029 (by decide) (by decide) (by decide) (by decide) g_1101110 g_1101111

theorem g_11011 : Tree.Good D 21009 20993 :=
  Tree.good_node' D 21009 20993 5 21041 21025 (by decide) (by decide) (by decide) (by decide) g_110110 g_110111

theorem g_1101 : Tree.Good D 4625 4609 :=
  Tree.good_node' D 4625 4609 14 21009 20993 (by decide) (by decide) (by decide) (by decide) g_11010 g_11011

theorem g_110 : Tree.Good D 4113 4097 :=
  Tree.good_node' D 4113 4097 9 4625 4609 (by decide) (by decide) (by decide) (by decide) g_1100 g_1101

theorem g_111000 : Tree.Good D 21041 4113 :=
  Tree.good_node' D 21041 4113 2 21045 4117 (by decide) (by decide) (by decide) (by decide) g_1110000 g_1110001

theorem g_111001 : Tree.Good D 21041 4145 :=
  Tree.good_node' D 21041 4145 2 21045 4149 (by decide) (by decide) (by decide) (by decide) g_1110010 g_1110011

theorem g_11100 : Tree.Good D 21009 4113 :=
  Tree.good_node' D 21009 4113 5 21041 4145 (by decide) (by decide) (by decide) (by decide) g_111000 g_111001

theorem g_111010 : Tree.Good D 21041 20497 :=
  Tree.good_node' D 21041 20497 2 21045 20501 (by decide) (by decide) (by decide) (by decide) g_1110100 g_1110101

theorem g_111011 : Tree.Good D 21041 20529 :=
  Tree.good_node' D 21041 20529 2 21045 20533 (by decide) (by decide) (by decide) (by decide) g_1110110 g_1110111

theorem g_11101 : Tree.Good D 21009 20497 :=
  Tree.good_node' D 21009 20497 5 21041 20529 (by decide) (by decide) (by decide) (by decide) g_111010 g_111011

theorem g_1110 : Tree.Good D 4625 4113 :=
  Tree.good_node' D 4625 4113 14 21009 20497 (by decide) (by decide) (by decide) (by decide) g_11100 g_11101

theorem g_111100 : Tree.Good D 21041 4625 :=
  Tree.good_node' D 21041 4625 2 21045 4629 (by decide) (by decide) (by decide) (by decide) g_1111000 g_1111001

theorem g_111101 : Tree.Good D 21041 4657 :=
  Tree.good_node' D 21041 4657 2 21045 4661 (by decide) (by decide) (by decide) (by decide) g_1111010 g_1111011

theorem g_11110 : Tree.Good D 21009 4625 :=
  Tree.good_node' D 21009 4625 5 21041 4657 (by decide) (by decide) (by decide) (by decide) g_111100 g_111101

theorem g_111110 : Tree.Good D 21041 21009 :=
  Tree.good_node' D 21041 21009 2 21045 21013 (by decide) (by decide) (by decide) (by decide) g_1111100 g_1111101

theorem g_111111 : Tree.Good D 21041 21041 :=
  Tree.good_node' D 21041 21041 2 21045 21045 (by decide) (by decide) (by decide) (by decide) g_1111110 g_1111111

theorem g_11111 : Tree.Good D 21009 21009 :=
  Tree.good_node' D 21009 21009 5 21041 21041 (by decide) (by decide) (by decide) (by decide) g_111110 g_111111

theorem g_1111 : Tree.Good D 4625 4625 :=
  Tree.good_node' D 4625 4625 14 21009 21009 (by decide) (by decide) (by decide) (by decide) g_11110 g_11111

theorem g_111 : Tree.Good D 4113 4113 :=
  Tree.good_node' D 4113 4113 9 4625 4625 (by decide) (by decide) (by decide) (by decide) g_1110 g_1111

theorem g_11 : Tree.Good D 4097 4097 :=
  Tree.good_node' D 4097 4097 4 4113 4113 (by decide) (by decide) (by decide) (by decide) g_110 g_111

theorem g_1 : Tree.Good D 4096 4096 :=
  Tree.good_node' D 4096 4096 0 4097 4097 (by decide) (by decide) (by decide) (by decide) g_10 g_11

theorem g_root : Tree.Good D 0 0 :=
  Tree.good_node' D 0 0 12 4096 4096 (by decide) (by decide) (by decide) (by decide) g_0 g_1

theorem dist_lt (x y : Fin 18) : G.dist x y < 4 := by
  rw [dist_eq]; exact D_lt x y

theorem not_isMResolving (W : Finset (Fin 18)) (hW : W ≠ Finset.univ) : ¬ IsMResolving G W := by
  obtain ⟨u, v, huv, h⟩ := g_root W (fun w hw => by simp at hw) hW
  exact not_isMResolving_of_counts G W u v huv 4 dist_lt (fun d _ => by simpa only [dist_eq] using h d)

theorem univ_counts : ∀ u v : Fin 18, u ≠ v → ∃ d, d < 4 ∧
    ((Finset.univ : Finset (Fin 18)).filter (fun w => D u w = d)).card ≠
    ((Finset.univ : Finset (Fin 18)).filter (fun w => D v w = d)).card := by
  decide +kernel

theorem isMResolving_univ : IsMResolving G Finset.univ := by
  apply isMResolving_of_counts
  intro u v huv
  obtain ⟨d, -, hd⟩ := univ_counts u v huv
  exact ⟨d, by simpa only [dist_eq] using hd⟩

theorem mdim_eq : mdim G = 18 := by
  apply le_antisymm
  · calc mdim G ≤ ((Finset.univ : Finset (Fin 18)).card : ℕ∞) :=
          iInf₂_le (f := fun (W : Finset (Fin 18)) (_ : IsMResolving G W) => (W.card : ℕ∞))
            Finset.univ isMResolving_univ
      _ = 18 := by simp
  · refine le_iInf₂ (fun W hW => ?_)
    by_cases h : W = Finset.univ
    · subst h; simp
    · exact absurd hW (not_isMResolving W h)

end MultisetDim.Graph18
