module

public import MultisetDim.Tree20Part0
public import MultisetDim.Tree20Part1
public import MultisetDim.Tree20Part2
public import MultisetDim.Tree20Part3
public import MultisetDim.Counting

@[expose] public section

/-!
# No proper subset of `V(G)` is m-resolving, so `mdim G = 20`

The decision-tree certificate (`MultisetDim.Tree`): the subtrees below depth 7 are checked in
`Tree20Part*`; here they are glued with `Tree.good_node`.
-/

set_option linter.unusedSectionVars false

namespace MultisetDim.Graph20

theorem g_000100 : Tree.Good D 102800 32768 :=
  Tree.good_node' D 102800 32768 2 102804 32772 (by decide) (by decide) (by decide) (by decide) g_0001000 g_0001001

theorem g_000101 : Tree.Good D 102800 32896 :=
  Tree.good_node' D 102800 32896 2 102804 32900 (by decide) (by decide) (by decide) (by decide) g_0001010 g_0001011

theorem g_00010 : Tree.Good D 102672 32768 :=
  Tree.good_node' D 102672 32768 7 102800 32896 (by decide) (by decide) (by decide) (by decide) g_000100 g_000101

theorem g_000110 : Tree.Good D 102800 32784 :=
  Tree.good_node' D 102800 32784 2 102804 32788 (by decide) (by decide) (by decide) (by decide) g_0001100 g_0001101

theorem g_000111 : Tree.Good D 102800 32912 :=
  Tree.good_node' D 102800 32912 2 102804 32916 (by decide) (by decide) (by decide) (by decide) g_0001110 g_0001111

theorem g_00011 : Tree.Good D 102672 32784 :=
  Tree.good_node' D 102672 32784 7 102800 32912 (by decide) (by decide) (by decide) (by decide) g_000110 g_000111

theorem g_0001 : Tree.Good D 102656 32768 :=
  Tree.good_node' D 102656 32768 4 102672 32784 (by decide) (by decide) (by decide) (by decide) g_00010 g_00011

theorem g_000 : Tree.Good D 69888 0 :=
  Tree.good_node' D 69888 0 15 102656 32768 (by decide) (by decide) (by decide) (by decide) g_0000 g_0001

theorem g_001000 : Tree.Good D 102800 256 :=
  Tree.good_node' D 102800 256 2 102804 260 (by decide) (by decide) (by decide) (by decide) g_0010000 g_0010001

theorem g_001001 : Tree.Good D 102800 384 :=
  Tree.good_node' D 102800 384 2 102804 388 (by decide) (by decide) (by decide) (by decide) g_0010010 g_0010011

theorem g_00100 : Tree.Good D 102672 256 :=
  Tree.good_node' D 102672 256 7 102800 384 (by decide) (by decide) (by decide) (by decide) g_001000 g_001001

theorem g_001010 : Tree.Good D 102800 272 :=
  Tree.good_node' D 102800 272 2 102804 276 (by decide) (by decide) (by decide) (by decide) g_0010100 g_0010101

theorem g_001011 : Tree.Good D 102800 400 :=
  Tree.good_node' D 102800 400 2 102804 404 (by decide) (by decide) (by decide) (by decide) g_0010110 g_0010111

theorem g_00101 : Tree.Good D 102672 272 :=
  Tree.good_node' D 102672 272 7 102800 400 (by decide) (by decide) (by decide) (by decide) g_001010 g_001011

theorem g_0010 : Tree.Good D 102656 256 :=
  Tree.good_node' D 102656 256 4 102672 272 (by decide) (by decide) (by decide) (by decide) g_00100 g_00101

theorem g_001 : Tree.Good D 69888 256 :=
  Tree.good_node' D 69888 256 15 102656 33024 (by decide) (by decide) (by decide) (by decide) g_0010 g_0011

theorem g_00 : Tree.Good D 69632 0 :=
  Tree.good_node' D 69632 0 8 69888 256 (by decide) (by decide) (by decide) (by decide) g_000 g_001

theorem g_010000 : Tree.Good D 102800 65536 :=
  Tree.good_node' D 102800 65536 2 102804 65540 (by decide) (by decide) (by decide) (by decide) g_0100000 g_0100001

theorem g_010001 : Tree.Good D 102800 65664 :=
  Tree.good_node' D 102800 65664 2 102804 65668 (by decide) (by decide) (by decide) (by decide) g_0100010 g_0100011

theorem g_01000 : Tree.Good D 102672 65536 :=
  Tree.good_node' D 102672 65536 7 102800 65664 (by decide) (by decide) (by decide) (by decide) g_010000 g_010001

theorem g_010010 : Tree.Good D 102800 65552 :=
  Tree.good_node' D 102800 65552 2 102804 65556 (by decide) (by decide) (by decide) (by decide) g_0100100 g_0100101

theorem g_010011 : Tree.Good D 102800 65680 :=
  Tree.good_node' D 102800 65680 2 102804 65684 (by decide) (by decide) (by decide) (by decide) g_0100110 g_0100111

theorem g_01001 : Tree.Good D 102672 65552 :=
  Tree.good_node' D 102672 65552 7 102800 65680 (by decide) (by decide) (by decide) (by decide) g_010010 g_010011

theorem g_0100 : Tree.Good D 102656 65536 :=
  Tree.good_node' D 102656 65536 4 102672 65552 (by decide) (by decide) (by decide) (by decide) g_01000 g_01001

theorem g_010100 : Tree.Good D 102800 98304 :=
  Tree.good_node' D 102800 98304 2 102804 98308 (by decide) (by decide) (by decide) (by decide) g_0101000 g_0101001

theorem g_010101 : Tree.Good D 102800 98432 :=
  Tree.good_node' D 102800 98432 2 102804 98436 (by decide) (by decide) (by decide) (by decide) g_0101010 g_0101011

theorem g_01010 : Tree.Good D 102672 98304 :=
  Tree.good_node' D 102672 98304 7 102800 98432 (by decide) (by decide) (by decide) (by decide) g_010100 g_010101

theorem g_010110 : Tree.Good D 102800 98320 :=
  Tree.good_node' D 102800 98320 2 102804 98324 (by decide) (by decide) (by decide) (by decide) g_0101100 g_0101101

theorem g_010111 : Tree.Good D 102800 98448 :=
  Tree.good_node' D 102800 98448 2 102804 98452 (by decide) (by decide) (by decide) (by decide) g_0101110 g_0101111

theorem g_01011 : Tree.Good D 102672 98320 :=
  Tree.good_node' D 102672 98320 7 102800 98448 (by decide) (by decide) (by decide) (by decide) g_010110 g_010111

theorem g_0101 : Tree.Good D 102656 98304 :=
  Tree.good_node' D 102656 98304 4 102672 98320 (by decide) (by decide) (by decide) (by decide) g_01010 g_01011

theorem g_010 : Tree.Good D 69888 65536 :=
  Tree.good_node' D 69888 65536 15 102656 98304 (by decide) (by decide) (by decide) (by decide) g_0100 g_0101

theorem g_011000 : Tree.Good D 102800 65792 :=
  Tree.good_node' D 102800 65792 2 102804 65796 (by decide) (by decide) (by decide) (by decide) g_0110000 g_0110001

theorem g_011001 : Tree.Good D 102800 65920 :=
  Tree.good_node' D 102800 65920 2 102804 65924 (by decide) (by decide) (by decide) (by decide) g_0110010 g_0110011

theorem g_01100 : Tree.Good D 102672 65792 :=
  Tree.good_node' D 102672 65792 7 102800 65920 (by decide) (by decide) (by decide) (by decide) g_011000 g_011001

theorem g_011010 : Tree.Good D 102800 65808 :=
  Tree.good_node' D 102800 65808 2 102804 65812 (by decide) (by decide) (by decide) (by decide) g_0110100 g_0110101

theorem g_011011 : Tree.Good D 102800 65936 :=
  Tree.good_node' D 102800 65936 2 102804 65940 (by decide) (by decide) (by decide) (by decide) g_0110110 g_0110111

theorem g_01101 : Tree.Good D 102672 65808 :=
  Tree.good_node' D 102672 65808 7 102800 65936 (by decide) (by decide) (by decide) (by decide) g_011010 g_011011

theorem g_0110 : Tree.Good D 102656 65792 :=
  Tree.good_node' D 102656 65792 4 102672 65808 (by decide) (by decide) (by decide) (by decide) g_01100 g_01101

theorem g_011100 : Tree.Good D 102800 98560 :=
  Tree.good_node' D 102800 98560 2 102804 98564 (by decide) (by decide) (by decide) (by decide) g_0111000 g_0111001

theorem g_011101 : Tree.Good D 102800 98688 :=
  Tree.good_node' D 102800 98688 2 102804 98692 (by decide) (by decide) (by decide) (by decide) g_0111010 g_0111011

theorem g_01110 : Tree.Good D 102672 98560 :=
  Tree.good_node' D 102672 98560 7 102800 98688 (by decide) (by decide) (by decide) (by decide) g_011100 g_011101

theorem g_011110 : Tree.Good D 102800 98576 :=
  Tree.good_node' D 102800 98576 2 102804 98580 (by decide) (by decide) (by decide) (by decide) g_0111100 g_0111101

theorem g_011111 : Tree.Good D 102800 98704 :=
  Tree.good_node' D 102800 98704 2 102804 98708 (by decide) (by decide) (by decide) (by decide) g_0111110 g_0111111

theorem g_01111 : Tree.Good D 102672 98576 :=
  Tree.good_node' D 102672 98576 7 102800 98704 (by decide) (by decide) (by decide) (by decide) g_011110 g_011111

theorem g_0111 : Tree.Good D 102656 98560 :=
  Tree.good_node' D 102656 98560 4 102672 98576 (by decide) (by decide) (by decide) (by decide) g_01110 g_01111

theorem g_011 : Tree.Good D 69888 65792 :=
  Tree.good_node' D 69888 65792 15 102656 98560 (by decide) (by decide) (by decide) (by decide) g_0110 g_0111

theorem g_01 : Tree.Good D 69632 65536 :=
  Tree.good_node' D 69632 65536 8 69888 65792 (by decide) (by decide) (by decide) (by decide) g_010 g_011

theorem g_0 : Tree.Good D 4096 0 :=
  Tree.good_node' D 4096 0 16 69632 65536 (by decide) (by decide) (by decide) (by decide) g_00 g_01

theorem g_100000 : Tree.Good D 102800 4096 :=
  Tree.good_node' D 102800 4096 2 102804 4100 (by decide) (by decide) (by decide) (by decide) g_1000000 g_1000001

theorem g_100001 : Tree.Good D 102800 4224 :=
  Tree.good_node' D 102800 4224 2 102804 4228 (by decide) (by decide) (by decide) (by decide) g_1000010 g_1000011

theorem g_10000 : Tree.Good D 102672 4096 :=
  Tree.good_node' D 102672 4096 7 102800 4224 (by decide) (by decide) (by decide) (by decide) g_100000 g_100001

theorem g_100010 : Tree.Good D 102800 4112 :=
  Tree.good_node' D 102800 4112 2 102804 4116 (by decide) (by decide) (by decide) (by decide) g_1000100 g_1000101

theorem g_100011 : Tree.Good D 102800 4240 :=
  Tree.good_node' D 102800 4240 2 102804 4244 (by decide) (by decide) (by decide) (by decide) g_1000110 g_1000111

theorem g_10001 : Tree.Good D 102672 4112 :=
  Tree.good_node' D 102672 4112 7 102800 4240 (by decide) (by decide) (by decide) (by decide) g_100010 g_100011

theorem g_1000 : Tree.Good D 102656 4096 :=
  Tree.good_node' D 102656 4096 4 102672 4112 (by decide) (by decide) (by decide) (by decide) g_10000 g_10001

theorem g_100100 : Tree.Good D 102800 36864 :=
  Tree.good_node' D 102800 36864 2 102804 36868 (by decide) (by decide) (by decide) (by decide) g_1001000 g_1001001

theorem g_100101 : Tree.Good D 102800 36992 :=
  Tree.good_node' D 102800 36992 2 102804 36996 (by decide) (by decide) (by decide) (by decide) g_1001010 g_1001011

theorem g_10010 : Tree.Good D 102672 36864 :=
  Tree.good_node' D 102672 36864 7 102800 36992 (by decide) (by decide) (by decide) (by decide) g_100100 g_100101

theorem g_100110 : Tree.Good D 102800 36880 :=
  Tree.good_node' D 102800 36880 2 102804 36884 (by decide) (by decide) (by decide) (by decide) g_1001100 g_1001101

theorem g_100111 : Tree.Good D 102800 37008 :=
  Tree.good_node' D 102800 37008 2 102804 37012 (by decide) (by decide) (by decide) (by decide) g_1001110 g_1001111

theorem g_10011 : Tree.Good D 102672 36880 :=
  Tree.good_node' D 102672 36880 7 102800 37008 (by decide) (by decide) (by decide) (by decide) g_100110 g_100111

theorem g_1001 : Tree.Good D 102656 36864 :=
  Tree.good_node' D 102656 36864 4 102672 36880 (by decide) (by decide) (by decide) (by decide) g_10010 g_10011

theorem g_100 : Tree.Good D 69888 4096 :=
  Tree.good_node' D 69888 4096 15 102656 36864 (by decide) (by decide) (by decide) (by decide) g_1000 g_1001

theorem g_101000 : Tree.Good D 102800 4352 :=
  Tree.good_node' D 102800 4352 2 102804 4356 (by decide) (by decide) (by decide) (by decide) g_1010000 g_1010001

theorem g_101001 : Tree.Good D 102800 4480 :=
  Tree.good_node' D 102800 4480 2 102804 4484 (by decide) (by decide) (by decide) (by decide) g_1010010 g_1010011

theorem g_10100 : Tree.Good D 102672 4352 :=
  Tree.good_node' D 102672 4352 7 102800 4480 (by decide) (by decide) (by decide) (by decide) g_101000 g_101001

theorem g_101010 : Tree.Good D 102800 4368 :=
  Tree.good_node' D 102800 4368 2 102804 4372 (by decide) (by decide) (by decide) (by decide) g_1010100 g_1010101

theorem g_101011 : Tree.Good D 102800 4496 :=
  Tree.good_node' D 102800 4496 2 102804 4500 (by decide) (by decide) (by decide) (by decide) g_1010110 g_1010111

theorem g_10101 : Tree.Good D 102672 4368 :=
  Tree.good_node' D 102672 4368 7 102800 4496 (by decide) (by decide) (by decide) (by decide) g_101010 g_101011

theorem g_1010 : Tree.Good D 102656 4352 :=
  Tree.good_node' D 102656 4352 4 102672 4368 (by decide) (by decide) (by decide) (by decide) g_10100 g_10101

theorem g_101100 : Tree.Good D 102800 37120 :=
  Tree.good_node' D 102800 37120 2 102804 37124 (by decide) (by decide) (by decide) (by decide) g_1011000 g_1011001

theorem g_101101 : Tree.Good D 102800 37248 :=
  Tree.good_node' D 102800 37248 2 102804 37252 (by decide) (by decide) (by decide) (by decide) g_1011010 g_1011011

theorem g_10110 : Tree.Good D 102672 37120 :=
  Tree.good_node' D 102672 37120 7 102800 37248 (by decide) (by decide) (by decide) (by decide) g_101100 g_101101

theorem g_101110 : Tree.Good D 102800 37136 :=
  Tree.good_node' D 102800 37136 2 102804 37140 (by decide) (by decide) (by decide) (by decide) g_1011100 g_1011101

theorem g_101111 : Tree.Good D 102800 37264 :=
  Tree.good_node' D 102800 37264 2 102804 37268 (by decide) (by decide) (by decide) (by decide) g_1011110 g_1011111

theorem g_10111 : Tree.Good D 102672 37136 :=
  Tree.good_node' D 102672 37136 7 102800 37264 (by decide) (by decide) (by decide) (by decide) g_101110 g_101111

theorem g_1011 : Tree.Good D 102656 37120 :=
  Tree.good_node' D 102656 37120 4 102672 37136 (by decide) (by decide) (by decide) (by decide) g_10110 g_10111

theorem g_101 : Tree.Good D 69888 4352 :=
  Tree.good_node' D 69888 4352 15 102656 37120 (by decide) (by decide) (by decide) (by decide) g_1010 g_1011

theorem g_10 : Tree.Good D 69632 4096 :=
  Tree.good_node' D 69632 4096 8 69888 4352 (by decide) (by decide) (by decide) (by decide) g_100 g_101

theorem g_110000 : Tree.Good D 102800 69632 :=
  Tree.good_node' D 102800 69632 2 102804 69636 (by decide) (by decide) (by decide) (by decide) g_1100000 g_1100001

theorem g_110001 : Tree.Good D 102800 69760 :=
  Tree.good_node' D 102800 69760 2 102804 69764 (by decide) (by decide) (by decide) (by decide) g_1100010 g_1100011

theorem g_11000 : Tree.Good D 102672 69632 :=
  Tree.good_node' D 102672 69632 7 102800 69760 (by decide) (by decide) (by decide) (by decide) g_110000 g_110001

theorem g_110010 : Tree.Good D 102800 69648 :=
  Tree.good_node' D 102800 69648 2 102804 69652 (by decide) (by decide) (by decide) (by decide) g_1100100 g_1100101

theorem g_110011 : Tree.Good D 102800 69776 :=
  Tree.good_node' D 102800 69776 2 102804 69780 (by decide) (by decide) (by decide) (by decide) g_1100110 g_1100111

theorem g_11001 : Tree.Good D 102672 69648 :=
  Tree.good_node' D 102672 69648 7 102800 69776 (by decide) (by decide) (by decide) (by decide) g_110010 g_110011

theorem g_1100 : Tree.Good D 102656 69632 :=
  Tree.good_node' D 102656 69632 4 102672 69648 (by decide) (by decide) (by decide) (by decide) g_11000 g_11001

theorem g_110100 : Tree.Good D 102800 102400 :=
  Tree.good_node' D 102800 102400 2 102804 102404 (by decide) (by decide) (by decide) (by decide) g_1101000 g_1101001

theorem g_110101 : Tree.Good D 102800 102528 :=
  Tree.good_node' D 102800 102528 2 102804 102532 (by decide) (by decide) (by decide) (by decide) g_1101010 g_1101011

theorem g_11010 : Tree.Good D 102672 102400 :=
  Tree.good_node' D 102672 102400 7 102800 102528 (by decide) (by decide) (by decide) (by decide) g_110100 g_110101

theorem g_110110 : Tree.Good D 102800 102416 :=
  Tree.good_node' D 102800 102416 2 102804 102420 (by decide) (by decide) (by decide) (by decide) g_1101100 g_1101101

theorem g_110111 : Tree.Good D 102800 102544 :=
  Tree.good_node' D 102800 102544 2 102804 102548 (by decide) (by decide) (by decide) (by decide) g_1101110 g_1101111

theorem g_11011 : Tree.Good D 102672 102416 :=
  Tree.good_node' D 102672 102416 7 102800 102544 (by decide) (by decide) (by decide) (by decide) g_110110 g_110111

theorem g_1101 : Tree.Good D 102656 102400 :=
  Tree.good_node' D 102656 102400 4 102672 102416 (by decide) (by decide) (by decide) (by decide) g_11010 g_11011

theorem g_110 : Tree.Good D 69888 69632 :=
  Tree.good_node' D 69888 69632 15 102656 102400 (by decide) (by decide) (by decide) (by decide) g_1100 g_1101

theorem g_111000 : Tree.Good D 102800 69888 :=
  Tree.good_node' D 102800 69888 2 102804 69892 (by decide) (by decide) (by decide) (by decide) g_1110000 g_1110001

theorem g_111001 : Tree.Good D 102800 70016 :=
  Tree.good_node' D 102800 70016 2 102804 70020 (by decide) (by decide) (by decide) (by decide) g_1110010 g_1110011

theorem g_11100 : Tree.Good D 102672 69888 :=
  Tree.good_node' D 102672 69888 7 102800 70016 (by decide) (by decide) (by decide) (by decide) g_111000 g_111001

theorem g_111010 : Tree.Good D 102800 69904 :=
  Tree.good_node' D 102800 69904 2 102804 69908 (by decide) (by decide) (by decide) (by decide) g_1110100 g_1110101

theorem g_111011 : Tree.Good D 102800 70032 :=
  Tree.good_node' D 102800 70032 2 102804 70036 (by decide) (by decide) (by decide) (by decide) g_1110110 g_1110111

theorem g_11101 : Tree.Good D 102672 69904 :=
  Tree.good_node' D 102672 69904 7 102800 70032 (by decide) (by decide) (by decide) (by decide) g_111010 g_111011

theorem g_1110 : Tree.Good D 102656 69888 :=
  Tree.good_node' D 102656 69888 4 102672 69904 (by decide) (by decide) (by decide) (by decide) g_11100 g_11101

theorem g_111100 : Tree.Good D 102800 102656 :=
  Tree.good_node' D 102800 102656 2 102804 102660 (by decide) (by decide) (by decide) (by decide) g_1111000 g_1111001

theorem g_111101 : Tree.Good D 102800 102784 :=
  Tree.good_node' D 102800 102784 2 102804 102788 (by decide) (by decide) (by decide) (by decide) g_1111010 g_1111011

theorem g_11110 : Tree.Good D 102672 102656 :=
  Tree.good_node' D 102672 102656 7 102800 102784 (by decide) (by decide) (by decide) (by decide) g_111100 g_111101

theorem g_111110 : Tree.Good D 102800 102672 :=
  Tree.good_node' D 102800 102672 2 102804 102676 (by decide) (by decide) (by decide) (by decide) g_1111100 g_1111101

theorem g_111111 : Tree.Good D 102800 102800 :=
  Tree.good_node' D 102800 102800 2 102804 102804 (by decide) (by decide) (by decide) (by decide) g_1111110 g_1111111

theorem g_11111 : Tree.Good D 102672 102672 :=
  Tree.good_node' D 102672 102672 7 102800 102800 (by decide) (by decide) (by decide) (by decide) g_111110 g_111111

theorem g_1111 : Tree.Good D 102656 102656 :=
  Tree.good_node' D 102656 102656 4 102672 102672 (by decide) (by decide) (by decide) (by decide) g_11110 g_11111

theorem g_111 : Tree.Good D 69888 69888 :=
  Tree.good_node' D 69888 69888 15 102656 102656 (by decide) (by decide) (by decide) (by decide) g_1110 g_1111

theorem g_11 : Tree.Good D 69632 69632 :=
  Tree.good_node' D 69632 69632 8 69888 69888 (by decide) (by decide) (by decide) (by decide) g_110 g_111

theorem g_1 : Tree.Good D 4096 4096 :=
  Tree.good_node' D 4096 4096 16 69632 69632 (by decide) (by decide) (by decide) (by decide) g_10 g_11

theorem g_root : Tree.Good D 0 0 :=
  Tree.good_node' D 0 0 12 4096 4096 (by decide) (by decide) (by decide) (by decide) g_0 g_1

theorem dist_lt (x y : Fin 20) : G.dist x y < 4 := by
  rw [dist_eq]; exact D_lt x y

theorem not_isMResolving (W : Finset (Fin 20)) (hW : W ≠ Finset.univ) : ¬ IsMResolving G W := by
  obtain ⟨u, v, huv, h⟩ := g_root W (fun w hw => by simp at hw) hW
  exact not_isMResolving_of_counts G W u v huv 4 dist_lt (fun d _ => by simpa only [dist_eq] using h d)

theorem univ_counts : ∀ u v : Fin 20, u ≠ v → ∃ d, d < 4 ∧
    ((Finset.univ : Finset (Fin 20)).filter (fun w => D u w = d)).card ≠
    ((Finset.univ : Finset (Fin 20)).filter (fun w => D v w = d)).card := by
  decide +kernel

theorem isMResolving_univ : IsMResolving G Finset.univ := by
  apply isMResolving_of_counts
  intro u v huv
  obtain ⟨d, -, hd⟩ := univ_counts u v huv
  exact ⟨d, by simpa only [dist_eq] using hd⟩

theorem mdim_eq : mdim G = 20 := by
  apply le_antisymm
  · calc mdim G ≤ ((Finset.univ : Finset (Fin 20)).card : ℕ∞) :=
          iInf₂_le (f := fun (W : Finset (Fin 20)) (_ : IsMResolving G W) => (W.card : ℕ∞))
            Finset.univ isMResolving_univ
      _ = 20 := by simp
  · refine le_iInf₂ (fun W hW => ?_)
    by_cases h : W = Finset.univ
    · subst h; simp
    · exact absurd hW (not_isMResolving W h)

end MultisetDim.Graph20
