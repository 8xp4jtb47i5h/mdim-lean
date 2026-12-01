module

public import MultisetDim.Tree22Part0
public import MultisetDim.Tree22Part1
public import MultisetDim.Tree22Part2
public import MultisetDim.Tree22Part3
public import MultisetDim.Tree22Part4
public import MultisetDim.Tree22Part5
public import MultisetDim.Tree22Part6
public import MultisetDim.Tree22Part7
public import MultisetDim.Counting

@[expose] public section

/-!
# No proper subset of `V(G)` is m-resolving, so `mdim G = 22`

The decision-tree certificate (`MultisetDim.Tree`): the subtrees below depth 9 are checked in
`Tree22Part*`; here they are glued with `Tree.good_node`.
-/

set_option linter.unusedSectionVars false

namespace MultisetDim.Graph22

theorem g_00010001 : Tree.Good D 858181 262145 :=
  Tree.good_node' D 858181 262145 21 2955333 2359297 (by decide) (by decide) (by decide) (by decide) g_000100010 g_000100011

theorem g_0001000 : Tree.Good D 596037 1 :=
  Tree.good_node' D 596037 1 18 858181 262145 (by decide) (by decide) (by decide) (by decide) g_00010000 g_00010001

theorem g_00010011 : Tree.Good D 858181 262149 :=
  Tree.good_node' D 858181 262149 21 2955333 2359301 (by decide) (by decide) (by decide) (by decide) g_000100110 g_000100111

theorem g_0001001 : Tree.Good D 596037 5 :=
  Tree.good_node' D 596037 5 18 858181 262149 (by decide) (by decide) (by decide) (by decide) g_00010010 g_00010011

theorem g_000100 : Tree.Good D 596033 1 :=
  Tree.good_node' D 596033 1 2 596037 5 (by decide) (by decide) (by decide) (by decide) g_0001000 g_0001001

theorem g_00010100 : Tree.Good D 858181 4097 :=
  Tree.good_node' D 858181 4097 21 2955333 2101249 (by decide) (by decide) (by decide) (by decide) g_000101000 g_000101001

theorem g_0001010 : Tree.Good D 596037 4097 :=
  Tree.good_node' D 596037 4097 18 858181 266241 (by decide) (by decide) (by decide) (by decide) g_00010100 g_00010101

theorem g_00010110 : Tree.Good D 858181 4101 :=
  Tree.good_node' D 858181 4101 21 2955333 2101253 (by decide) (by decide) (by decide) (by decide) g_000101100 g_000101101

theorem g_0001011 : Tree.Good D 596037 4101 :=
  Tree.good_node' D 596037 4101 18 858181 266245 (by decide) (by decide) (by decide) (by decide) g_00010110 g_00010111

theorem g_000101 : Tree.Good D 596033 4097 :=
  Tree.good_node' D 596033 4097 2 596037 4101 (by decide) (by decide) (by decide) (by decide) g_0001010 g_0001011

theorem g_00010 : Tree.Good D 591937 1 :=
  Tree.good_node' D 591937 1 12 596033 4097 (by decide) (by decide) (by decide) (by decide) g_000100 g_000101

theorem g_00011000 : Tree.Good D 858181 2049 :=
  Tree.good_node' D 858181 2049 21 2955333 2099201 (by decide) (by decide) (by decide) (by decide) g_000110000 g_000110001

theorem g_0001100 : Tree.Good D 596037 2049 :=
  Tree.good_node' D 596037 2049 18 858181 264193 (by decide) (by decide) (by decide) (by decide) g_00011000 g_00011001

theorem g_00011010 : Tree.Good D 858181 2053 :=
  Tree.good_node' D 858181 2053 21 2955333 2099205 (by decide) (by decide) (by decide) (by decide) g_000110100 g_000110101

theorem g_0001101 : Tree.Good D 596037 2053 :=
  Tree.good_node' D 596037 2053 18 858181 264197 (by decide) (by decide) (by decide) (by decide) g_00011010 g_00011011

theorem g_000110 : Tree.Good D 596033 2049 :=
  Tree.good_node' D 596033 2049 2 596037 2053 (by decide) (by decide) (by decide) (by decide) g_0001100 g_0001101

theorem g_00011100 : Tree.Good D 858181 6145 :=
  Tree.good_node' D 858181 6145 21 2955333 2103297 (by decide) (by decide) (by decide) (by decide) g_000111000 g_000111001

theorem g_00011101 : Tree.Good D 858181 268289 :=
  Tree.good_node' D 858181 268289 21 2955333 2365441 (by decide) (by decide) (by decide) (by decide) g_000111010 g_000111011

theorem g_0001110 : Tree.Good D 596037 6145 :=
  Tree.good_node' D 596037 6145 18 858181 268289 (by decide) (by decide) (by decide) (by decide) g_00011100 g_00011101

theorem g_00011110 : Tree.Good D 858181 6149 :=
  Tree.good_node' D 858181 6149 21 2955333 2103301 (by decide) (by decide) (by decide) (by decide) g_000111100 g_000111101

theorem g_00011111 : Tree.Good D 858181 268293 :=
  Tree.good_node' D 858181 268293 21 2955333 2365445 (by decide) (by decide) (by decide) (by decide) g_000111110 g_000111111

theorem g_0001111 : Tree.Good D 596037 6149 :=
  Tree.good_node' D 596037 6149 18 858181 268293 (by decide) (by decide) (by decide) (by decide) g_00011110 g_00011111

theorem g_000111 : Tree.Good D 596033 6145 :=
  Tree.good_node' D 596033 6145 2 596037 6149 (by decide) (by decide) (by decide) (by decide) g_0001110 g_0001111

theorem g_00011 : Tree.Good D 591937 2049 :=
  Tree.good_node' D 591937 2049 12 596033 6145 (by decide) (by decide) (by decide) (by decide) g_000110 g_000111

theorem g_0001 : Tree.Good D 589889 1 :=
  Tree.good_node' D 589889 1 11 591937 2049 (by decide) (by decide) (by decide) (by decide) g_00010 g_00011

theorem g_000 : Tree.Good D 589888 0 :=
  Tree.good_node' D 589888 0 0 589889 1 (by decide) (by decide) (by decide) (by decide) g_0000 g_0001

theorem g_00100001 : Tree.Good D 858181 786432 :=
  Tree.good_node' D 858181 786432 21 2955333 2883584 (by decide) (by decide) (by decide) (by decide) g_001000010 g_001000011

theorem g_0010000 : Tree.Good D 596037 524288 :=
  Tree.good_node' D 596037 524288 18 858181 786432 (by decide) (by decide) (by decide) (by decide) g_00100000 g_00100001

theorem g_00100010 : Tree.Good D 858181 524292 :=
  Tree.good_node' D 858181 524292 21 2955333 2621444 (by decide) (by decide) (by decide) (by decide) g_001000100 g_001000101

theorem g_00100011 : Tree.Good D 858181 786436 :=
  Tree.good_node' D 858181 786436 21 2955333 2883588 (by decide) (by decide) (by decide) (by decide) g_001000110 g_001000111

theorem g_0010001 : Tree.Good D 596037 524292 :=
  Tree.good_node' D 596037 524292 18 858181 786436 (by decide) (by decide) (by decide) (by decide) g_00100010 g_00100011

theorem g_001000 : Tree.Good D 596033 524288 :=
  Tree.good_node' D 596033 524288 2 596037 524292 (by decide) (by decide) (by decide) (by decide) g_0010000 g_0010001

theorem g_0010010 : Tree.Good D 596037 528384 :=
  Tree.good_node' D 596037 528384 18 858181 790528 (by decide) (by decide) (by decide) (by decide) g_00100100 g_00100101

theorem g_00100110 : Tree.Good D 858181 528388 :=
  Tree.good_node' D 858181 528388 21 2955333 2625540 (by decide) (by decide) (by decide) (by decide) g_001001100 g_001001101

theorem g_00100111 : Tree.Good D 858181 790532 :=
  Tree.good_node' D 858181 790532 21 2955333 2887684 (by decide) (by decide) (by decide) (by decide) g_001001110 g_001001111

theorem g_0010011 : Tree.Good D 596037 528388 :=
  Tree.good_node' D 596037 528388 18 858181 790532 (by decide) (by decide) (by decide) (by decide) g_00100110 g_00100111

theorem g_001001 : Tree.Good D 596033 528384 :=
  Tree.good_node' D 596033 528384 2 596037 528388 (by decide) (by decide) (by decide) (by decide) g_0010010 g_0010011

theorem g_00100 : Tree.Good D 591937 524288 :=
  Tree.good_node' D 591937 524288 12 596033 528384 (by decide) (by decide) (by decide) (by decide) g_001000 g_001001

theorem g_0010100 : Tree.Good D 596037 526336 :=
  Tree.good_node' D 596037 526336 18 858181 788480 (by decide) (by decide) (by decide) (by decide) g_00101000 g_00101001

theorem g_00101010 : Tree.Good D 858181 526340 :=
  Tree.good_node' D 858181 526340 21 2955333 2623492 (by decide) (by decide) (by decide) (by decide) g_001010100 g_001010101

theorem g_00101011 : Tree.Good D 858181 788484 :=
  Tree.good_node' D 858181 788484 21 2955333 2885636 (by decide) (by decide) (by decide) (by decide) g_001010110 g_001010111

theorem g_0010101 : Tree.Good D 596037 526340 :=
  Tree.good_node' D 596037 526340 18 858181 788484 (by decide) (by decide) (by decide) (by decide) g_00101010 g_00101011

theorem g_001010 : Tree.Good D 596033 526336 :=
  Tree.good_node' D 596033 526336 2 596037 526340 (by decide) (by decide) (by decide) (by decide) g_0010100 g_0010101

theorem g_00101100 : Tree.Good D 858181 530432 :=
  Tree.good_node' D 858181 530432 21 2955333 2627584 (by decide) (by decide) (by decide) (by decide) g_001011000 g_001011001

theorem g_0010110 : Tree.Good D 596037 530432 :=
  Tree.good_node' D 596037 530432 18 858181 792576 (by decide) (by decide) (by decide) (by decide) g_00101100 g_00101101

theorem g_00101110 : Tree.Good D 858181 530436 :=
  Tree.good_node' D 858181 530436 21 2955333 2627588 (by decide) (by decide) (by decide) (by decide) g_001011100 g_001011101

theorem g_00101111 : Tree.Good D 858181 792580 :=
  Tree.good_node' D 858181 792580 21 2955333 2889732 (by decide) (by decide) (by decide) (by decide) g_001011110 g_001011111

theorem g_0010111 : Tree.Good D 596037 530436 :=
  Tree.good_node' D 596037 530436 18 858181 792580 (by decide) (by decide) (by decide) (by decide) g_00101110 g_00101111

theorem g_001011 : Tree.Good D 596033 530432 :=
  Tree.good_node' D 596033 530432 2 596037 530436 (by decide) (by decide) (by decide) (by decide) g_0010110 g_0010111

theorem g_00101 : Tree.Good D 591937 526336 :=
  Tree.good_node' D 591937 526336 12 596033 530432 (by decide) (by decide) (by decide) (by decide) g_001010 g_001011

theorem g_0010 : Tree.Good D 589889 524288 :=
  Tree.good_node' D 589889 524288 11 591937 526336 (by decide) (by decide) (by decide) (by decide) g_00100 g_00101

theorem g_00110000 : Tree.Good D 858181 524289 :=
  Tree.good_node' D 858181 524289 21 2955333 2621441 (by decide) (by decide) (by decide) (by decide) g_001100000 g_001100001

theorem g_00110001 : Tree.Good D 858181 786433 :=
  Tree.good_node' D 858181 786433 21 2955333 2883585 (by decide) (by decide) (by decide) (by decide) g_001100010 g_001100011

theorem g_0011000 : Tree.Good D 596037 524289 :=
  Tree.good_node' D 596037 524289 18 858181 786433 (by decide) (by decide) (by decide) (by decide) g_00110000 g_00110001

theorem g_00110011 : Tree.Good D 858181 786437 :=
  Tree.good_node' D 858181 786437 21 2955333 2883589 (by decide) (by decide) (by decide) (by decide) g_001100110 g_001100111

theorem g_0011001 : Tree.Good D 596037 524293 :=
  Tree.good_node' D 596037 524293 18 858181 786437 (by decide) (by decide) (by decide) (by decide) g_00110010 g_00110011

theorem g_001100 : Tree.Good D 596033 524289 :=
  Tree.good_node' D 596033 524289 2 596037 524293 (by decide) (by decide) (by decide) (by decide) g_0011000 g_0011001

theorem g_00110101 : Tree.Good D 858181 790529 :=
  Tree.good_node' D 858181 790529 21 2955333 2887681 (by decide) (by decide) (by decide) (by decide) g_001101010 g_001101011

theorem g_0011010 : Tree.Good D 596037 528385 :=
  Tree.good_node' D 596037 528385 18 858181 790529 (by decide) (by decide) (by decide) (by decide) g_00110100 g_00110101

theorem g_00110110 : Tree.Good D 858181 528389 :=
  Tree.good_node' D 858181 528389 21 2955333 2625541 (by decide) (by decide) (by decide) (by decide) g_001101100 g_001101101

theorem g_0011011 : Tree.Good D 596037 528389 :=
  Tree.good_node' D 596037 528389 18 858181 790533 (by decide) (by decide) (by decide) (by decide) g_00110110 g_00110111

theorem g_001101 : Tree.Good D 596033 528385 :=
  Tree.good_node' D 596033 528385 2 596037 528389 (by decide) (by decide) (by decide) (by decide) g_0011010 g_0011011

theorem g_00110 : Tree.Good D 591937 524289 :=
  Tree.good_node' D 591937 524289 12 596033 528385 (by decide) (by decide) (by decide) (by decide) g_001100 g_001101

theorem g_00111001 : Tree.Good D 858181 788481 :=
  Tree.good_node' D 858181 788481 21 2955333 2885633 (by decide) (by decide) (by decide) (by decide) g_001110010 g_001110011

theorem g_0011100 : Tree.Good D 596037 526337 :=
  Tree.good_node' D 596037 526337 18 858181 788481 (by decide) (by decide) (by decide) (by decide) g_00111000 g_00111001

theorem g_00111010 : Tree.Good D 858181 526341 :=
  Tree.good_node' D 858181 526341 21 2955333 2623493 (by decide) (by decide) (by decide) (by decide) g_001110100 g_001110101

theorem g_0011101 : Tree.Good D 596037 526341 :=
  Tree.good_node' D 596037 526341 18 858181 788485 (by decide) (by decide) (by decide) (by decide) g_00111010 g_00111011

theorem g_001110 : Tree.Good D 596033 526337 :=
  Tree.good_node' D 596033 526337 2 596037 526341 (by decide) (by decide) (by decide) (by decide) g_0011100 g_0011101

theorem g_00111100 : Tree.Good D 858181 530433 :=
  Tree.good_node' D 858181 530433 21 2955333 2627585 (by decide) (by decide) (by decide) (by decide) g_001111000 g_001111001

theorem g_0011110 : Tree.Good D 596037 530433 :=
  Tree.good_node' D 596037 530433 18 858181 792577 (by decide) (by decide) (by decide) (by decide) g_00111100 g_00111101

theorem g_00111110 : Tree.Good D 858181 530437 :=
  Tree.good_node' D 858181 530437 21 2955333 2627589 (by decide) (by decide) (by decide) (by decide) g_001111100 g_001111101

theorem g_00111111 : Tree.Good D 858181 792581 :=
  Tree.good_node' D 858181 792581 21 2955333 2889733 (by decide) (by decide) (by decide) (by decide) g_001111110 g_001111111

theorem g_0011111 : Tree.Good D 596037 530437 :=
  Tree.good_node' D 596037 530437 18 858181 792581 (by decide) (by decide) (by decide) (by decide) g_00111110 g_00111111

theorem g_001111 : Tree.Good D 596033 530433 :=
  Tree.good_node' D 596033 530433 2 596037 530437 (by decide) (by decide) (by decide) (by decide) g_0011110 g_0011111

theorem g_00111 : Tree.Good D 591937 526337 :=
  Tree.good_node' D 591937 526337 12 596033 530433 (by decide) (by decide) (by decide) (by decide) g_001110 g_001111

theorem g_0011 : Tree.Good D 589889 524289 :=
  Tree.good_node' D 589889 524289 11 591937 526337 (by decide) (by decide) (by decide) (by decide) g_00110 g_00111

theorem g_001 : Tree.Good D 589888 524288 :=
  Tree.good_node' D 589888 524288 0 589889 524289 (by decide) (by decide) (by decide) (by decide) g_0010 g_0011

theorem g_00 : Tree.Good D 65600 0 :=
  Tree.good_node' D 65600 0 19 589888 524288 (by decide) (by decide) (by decide) (by decide) g_000 g_001

theorem g_01000001 : Tree.Good D 858181 262208 :=
  Tree.good_node' D 858181 262208 21 2955333 2359360 (by decide) (by decide) (by decide) (by decide) g_010000010 g_010000011

theorem g_0100000 : Tree.Good D 596037 64 :=
  Tree.good_node' D 596037 64 18 858181 262208 (by decide) (by decide) (by decide) (by decide) g_01000000 g_01000001

theorem g_01000011 : Tree.Good D 858181 262212 :=
  Tree.good_node' D 858181 262212 21 2955333 2359364 (by decide) (by decide) (by decide) (by decide) g_010000110 g_010000111

theorem g_0100001 : Tree.Good D 596037 68 :=
  Tree.good_node' D 596037 68 18 858181 262212 (by decide) (by decide) (by decide) (by decide) g_01000010 g_01000011

theorem g_010000 : Tree.Good D 596033 64 :=
  Tree.good_node' D 596033 64 2 596037 68 (by decide) (by decide) (by decide) (by decide) g_0100000 g_0100001

theorem g_01000100 : Tree.Good D 858181 4160 :=
  Tree.good_node' D 858181 4160 21 2955333 2101312 (by decide) (by decide) (by decide) (by decide) g_010001000 g_010001001

theorem g_0100010 : Tree.Good D 596037 4160 :=
  Tree.good_node' D 596037 4160 18 858181 266304 (by decide) (by decide) (by decide) (by decide) g_01000100 g_01000101

theorem g_01000110 : Tree.Good D 858181 4164 :=
  Tree.good_node' D 858181 4164 21 2955333 2101316 (by decide) (by decide) (by decide) (by decide) g_010001100 g_010001101

theorem g_0100011 : Tree.Good D 596037 4164 :=
  Tree.good_node' D 596037 4164 18 858181 266308 (by decide) (by decide) (by decide) (by decide) g_01000110 g_01000111

theorem g_010001 : Tree.Good D 596033 4160 :=
  Tree.good_node' D 596033 4160 2 596037 4164 (by decide) (by decide) (by decide) (by decide) g_0100010 g_0100011

theorem g_01000 : Tree.Good D 591937 64 :=
  Tree.good_node' D 591937 64 12 596033 4160 (by decide) (by decide) (by decide) (by decide) g_010000 g_010001

theorem g_01001000 : Tree.Good D 858181 2112 :=
  Tree.good_node' D 858181 2112 21 2955333 2099264 (by decide) (by decide) (by decide) (by decide) g_010010000 g_010010001

theorem g_0100100 : Tree.Good D 596037 2112 :=
  Tree.good_node' D 596037 2112 18 858181 264256 (by decide) (by decide) (by decide) (by decide) g_01001000 g_01001001

theorem g_01001010 : Tree.Good D 858181 2116 :=
  Tree.good_node' D 858181 2116 21 2955333 2099268 (by decide) (by decide) (by decide) (by decide) g_010010100 g_010010101

theorem g_0100101 : Tree.Good D 596037 2116 :=
  Tree.good_node' D 596037 2116 18 858181 264260 (by decide) (by decide) (by decide) (by decide) g_01001010 g_01001011

theorem g_010010 : Tree.Good D 596033 2112 :=
  Tree.good_node' D 596033 2112 2 596037 2116 (by decide) (by decide) (by decide) (by decide) g_0100100 g_0100101

theorem g_01001100 : Tree.Good D 858181 6208 :=
  Tree.good_node' D 858181 6208 21 2955333 2103360 (by decide) (by decide) (by decide) (by decide) g_010011000 g_010011001

theorem g_01001101 : Tree.Good D 858181 268352 :=
  Tree.good_node' D 858181 268352 21 2955333 2365504 (by decide) (by decide) (by decide) (by decide) g_010011010 g_010011011

theorem g_0100110 : Tree.Good D 596037 6208 :=
  Tree.good_node' D 596037 6208 18 858181 268352 (by decide) (by decide) (by decide) (by decide) g_01001100 g_01001101

theorem g_01001110 : Tree.Good D 858181 6212 :=
  Tree.good_node' D 858181 6212 21 2955333 2103364 (by decide) (by decide) (by decide) (by decide) g_010011100 g_010011101

theorem g_01001111 : Tree.Good D 858181 268356 :=
  Tree.good_node' D 858181 268356 21 2955333 2365508 (by decide) (by decide) (by decide) (by decide) g_010011110 g_010011111

theorem g_0100111 : Tree.Good D 596037 6212 :=
  Tree.good_node' D 596037 6212 18 858181 268356 (by decide) (by decide) (by decide) (by decide) g_01001110 g_01001111

theorem g_010011 : Tree.Good D 596033 6208 :=
  Tree.good_node' D 596033 6208 2 596037 6212 (by decide) (by decide) (by decide) (by decide) g_0100110 g_0100111

theorem g_01001 : Tree.Good D 591937 2112 :=
  Tree.good_node' D 591937 2112 12 596033 6208 (by decide) (by decide) (by decide) (by decide) g_010010 g_010011

theorem g_0100 : Tree.Good D 589889 64 :=
  Tree.good_node' D 589889 64 11 591937 2112 (by decide) (by decide) (by decide) (by decide) g_01000 g_01001

theorem g_010 : Tree.Good D 589888 64 :=
  Tree.good_node' D 589888 64 0 589889 65 (by decide) (by decide) (by decide) (by decide) g_0100 g_0101

theorem g_01100001 : Tree.Good D 858181 786496 :=
  Tree.good_node' D 858181 786496 21 2955333 2883648 (by decide) (by decide) (by decide) (by decide) g_011000010 g_011000011

theorem g_0110000 : Tree.Good D 596037 524352 :=
  Tree.good_node' D 596037 524352 18 858181 786496 (by decide) (by decide) (by decide) (by decide) g_01100000 g_01100001

theorem g_01100010 : Tree.Good D 858181 524356 :=
  Tree.good_node' D 858181 524356 21 2955333 2621508 (by decide) (by decide) (by decide) (by decide) g_011000100 g_011000101

theorem g_01100011 : Tree.Good D 858181 786500 :=
  Tree.good_node' D 858181 786500 21 2955333 2883652 (by decide) (by decide) (by decide) (by decide) g_011000110 g_011000111

theorem g_0110001 : Tree.Good D 596037 524356 :=
  Tree.good_node' D 596037 524356 18 858181 786500 (by decide) (by decide) (by decide) (by decide) g_01100010 g_01100011

theorem g_011000 : Tree.Good D 596033 524352 :=
  Tree.good_node' D 596033 524352 2 596037 524356 (by decide) (by decide) (by decide) (by decide) g_0110000 g_0110001

theorem g_01100100 : Tree.Good D 858181 528448 :=
  Tree.good_node' D 858181 528448 21 2955333 2625600 (by decide) (by decide) (by decide) (by decide) g_011001000 g_011001001

theorem g_0110010 : Tree.Good D 596037 528448 :=
  Tree.good_node' D 596037 528448 18 858181 790592 (by decide) (by decide) (by decide) (by decide) g_01100100 g_01100101

theorem g_01100111 : Tree.Good D 858181 790596 :=
  Tree.good_node' D 858181 790596 21 2955333 2887748 (by decide) (by decide) (by decide) (by decide) g_011001110 g_011001111

theorem g_0110011 : Tree.Good D 596037 528452 :=
  Tree.good_node' D 596037 528452 18 858181 790596 (by decide) (by decide) (by decide) (by decide) g_01100110 g_01100111

theorem g_011001 : Tree.Good D 596033 528448 :=
  Tree.good_node' D 596033 528448 2 596037 528452 (by decide) (by decide) (by decide) (by decide) g_0110010 g_0110011

theorem g_01100 : Tree.Good D 591937 524352 :=
  Tree.good_node' D 591937 524352 12 596033 528448 (by decide) (by decide) (by decide) (by decide) g_011000 g_011001

theorem g_01101000 : Tree.Good D 858181 526400 :=
  Tree.good_node' D 858181 526400 21 2955333 2623552 (by decide) (by decide) (by decide) (by decide) g_011010000 g_011010001

theorem g_0110100 : Tree.Good D 596037 526400 :=
  Tree.good_node' D 596037 526400 18 858181 788544 (by decide) (by decide) (by decide) (by decide) g_01101000 g_01101001

theorem g_01101011 : Tree.Good D 858181 788548 :=
  Tree.good_node' D 858181 788548 21 2955333 2885700 (by decide) (by decide) (by decide) (by decide) g_011010110 g_011010111

theorem g_0110101 : Tree.Good D 596037 526404 :=
  Tree.good_node' D 596037 526404 18 858181 788548 (by decide) (by decide) (by decide) (by decide) g_01101010 g_01101011

theorem g_011010 : Tree.Good D 596033 526400 :=
  Tree.good_node' D 596033 526400 2 596037 526404 (by decide) (by decide) (by decide) (by decide) g_0110100 g_0110101

theorem g_01101100 : Tree.Good D 858181 530496 :=
  Tree.good_node' D 858181 530496 21 2955333 2627648 (by decide) (by decide) (by decide) (by decide) g_011011000 g_011011001

theorem g_01101101 : Tree.Good D 858181 792640 :=
  Tree.good_node' D 858181 792640 21 2955333 2889792 (by decide) (by decide) (by decide) (by decide) g_011011010 g_011011011

theorem g_0110110 : Tree.Good D 596037 530496 :=
  Tree.good_node' D 596037 530496 18 858181 792640 (by decide) (by decide) (by decide) (by decide) g_01101100 g_01101101

theorem g_01101110 : Tree.Good D 858181 530500 :=
  Tree.good_node' D 858181 530500 21 2955333 2627652 (by decide) (by decide) (by decide) (by decide) g_011011100 g_011011101

theorem g_0110111 : Tree.Good D 596037 530500 :=
  Tree.good_node' D 596037 530500 18 858181 792644 (by decide) (by decide) (by decide) (by decide) g_01101110 g_01101111

theorem g_011011 : Tree.Good D 596033 530496 :=
  Tree.good_node' D 596033 530496 2 596037 530500 (by decide) (by decide) (by decide) (by decide) g_0110110 g_0110111

theorem g_01101 : Tree.Good D 591937 526400 :=
  Tree.good_node' D 591937 526400 12 596033 530496 (by decide) (by decide) (by decide) (by decide) g_011010 g_011011

theorem g_0110 : Tree.Good D 589889 524352 :=
  Tree.good_node' D 589889 524352 11 591937 526400 (by decide) (by decide) (by decide) (by decide) g_01100 g_01101

theorem g_01110000 : Tree.Good D 858181 524353 :=
  Tree.good_node' D 858181 524353 21 2955333 2621505 (by decide) (by decide) (by decide) (by decide) g_011100000 g_011100001

theorem g_01110001 : Tree.Good D 858181 786497 :=
  Tree.good_node' D 858181 786497 21 2955333 2883649 (by decide) (by decide) (by decide) (by decide) g_011100010 g_011100011

theorem g_0111000 : Tree.Good D 596037 524353 :=
  Tree.good_node' D 596037 524353 18 858181 786497 (by decide) (by decide) (by decide) (by decide) g_01110000 g_01110001

theorem g_01110011 : Tree.Good D 858181 786501 :=
  Tree.good_node' D 858181 786501 21 2955333 2883653 (by decide) (by decide) (by decide) (by decide) g_011100110 g_011100111

theorem g_0111001 : Tree.Good D 596037 524357 :=
  Tree.good_node' D 596037 524357 18 858181 786501 (by decide) (by decide) (by decide) (by decide) g_01110010 g_01110011

theorem g_011100 : Tree.Good D 596033 524353 :=
  Tree.good_node' D 596033 524353 2 596037 524357 (by decide) (by decide) (by decide) (by decide) g_0111000 g_0111001

theorem g_01110100 : Tree.Good D 858181 528449 :=
  Tree.good_node' D 858181 528449 21 2955333 2625601 (by decide) (by decide) (by decide) (by decide) g_011101000 g_011101001

theorem g_01110101 : Tree.Good D 858181 790593 :=
  Tree.good_node' D 858181 790593 21 2955333 2887745 (by decide) (by decide) (by decide) (by decide) g_011101010 g_011101011

theorem g_0111010 : Tree.Good D 596037 528449 :=
  Tree.good_node' D 596037 528449 18 858181 790593 (by decide) (by decide) (by decide) (by decide) g_01110100 g_01110101

theorem g_0111011 : Tree.Good D 596037 528453 :=
  Tree.good_node' D 596037 528453 18 858181 790597 (by decide) (by decide) (by decide) (by decide) g_01110110 g_01110111

theorem g_011101 : Tree.Good D 596033 528449 :=
  Tree.good_node' D 596033 528449 2 596037 528453 (by decide) (by decide) (by decide) (by decide) g_0111010 g_0111011

theorem g_01110 : Tree.Good D 591937 524353 :=
  Tree.good_node' D 591937 524353 12 596033 528449 (by decide) (by decide) (by decide) (by decide) g_011100 g_011101

theorem g_01111000 : Tree.Good D 858181 526401 :=
  Tree.good_node' D 858181 526401 21 2955333 2623553 (by decide) (by decide) (by decide) (by decide) g_011110000 g_011110001

theorem g_01111001 : Tree.Good D 858181 788545 :=
  Tree.good_node' D 858181 788545 21 2955333 2885697 (by decide) (by decide) (by decide) (by decide) g_011110010 g_011110011

theorem g_0111100 : Tree.Good D 596037 526401 :=
  Tree.good_node' D 596037 526401 18 858181 788545 (by decide) (by decide) (by decide) (by decide) g_01111000 g_01111001

theorem g_0111101 : Tree.Good D 596037 526405 :=
  Tree.good_node' D 596037 526405 18 858181 788549 (by decide) (by decide) (by decide) (by decide) g_01111010 g_01111011

theorem g_011110 : Tree.Good D 596033 526401 :=
  Tree.good_node' D 596033 526401 2 596037 526405 (by decide) (by decide) (by decide) (by decide) g_0111100 g_0111101

theorem g_01111100 : Tree.Good D 858181 530497 :=
  Tree.good_node' D 858181 530497 21 2955333 2627649 (by decide) (by decide) (by decide) (by decide) g_011111000 g_011111001

theorem g_01111101 : Tree.Good D 858181 792641 :=
  Tree.good_node' D 858181 792641 21 2955333 2889793 (by decide) (by decide) (by decide) (by decide) g_011111010 g_011111011

theorem g_0111110 : Tree.Good D 596037 530497 :=
  Tree.good_node' D 596037 530497 18 858181 792641 (by decide) (by decide) (by decide) (by decide) g_01111100 g_01111101

theorem g_01111110 : Tree.Good D 858181 530501 :=
  Tree.good_node' D 858181 530501 21 2955333 2627653 (by decide) (by decide) (by decide) (by decide) g_011111100 g_011111101

theorem g_0111111 : Tree.Good D 596037 530501 :=
  Tree.good_node' D 596037 530501 18 858181 792645 (by decide) (by decide) (by decide) (by decide) g_01111110 g_01111111

theorem g_011111 : Tree.Good D 596033 530497 :=
  Tree.good_node' D 596033 530497 2 596037 530501 (by decide) (by decide) (by decide) (by decide) g_0111110 g_0111111

theorem g_01111 : Tree.Good D 591937 526401 :=
  Tree.good_node' D 591937 526401 12 596033 530497 (by decide) (by decide) (by decide) (by decide) g_011110 g_011111

theorem g_0111 : Tree.Good D 589889 524353 :=
  Tree.good_node' D 589889 524353 11 591937 526401 (by decide) (by decide) (by decide) (by decide) g_01110 g_01111

theorem g_011 : Tree.Good D 589888 524352 :=
  Tree.good_node' D 589888 524352 0 589889 524353 (by decide) (by decide) (by decide) (by decide) g_0110 g_0111

theorem g_01 : Tree.Good D 65600 64 :=
  Tree.good_node' D 65600 64 19 589888 524352 (by decide) (by decide) (by decide) (by decide) g_010 g_011

theorem g_0 : Tree.Good D 65536 0 :=
  Tree.good_node' D 65536 0 6 65600 64 (by decide) (by decide) (by decide) (by decide) g_00 g_01

theorem g_10000001 : Tree.Good D 858181 327680 :=
  Tree.good_node' D 858181 327680 21 2955333 2424832 (by decide) (by decide) (by decide) (by decide) g_100000010 g_100000011

theorem g_1000000 : Tree.Good D 596037 65536 :=
  Tree.good_node' D 596037 65536 18 858181 327680 (by decide) (by decide) (by decide) (by decide) g_10000000 g_10000001

theorem g_10000010 : Tree.Good D 858181 65540 :=
  Tree.good_node' D 858181 65540 21 2955333 2162692 (by decide) (by decide) (by decide) (by decide) g_100000100 g_100000101

theorem g_10000011 : Tree.Good D 858181 327684 :=
  Tree.good_node' D 858181 327684 21 2955333 2424836 (by decide) (by decide) (by decide) (by decide) g_100000110 g_100000111

theorem g_1000001 : Tree.Good D 596037 65540 :=
  Tree.good_node' D 596037 65540 18 858181 327684 (by decide) (by decide) (by decide) (by decide) g_10000010 g_10000011

theorem g_100000 : Tree.Good D 596033 65536 :=
  Tree.good_node' D 596033 65536 2 596037 65540 (by decide) (by decide) (by decide) (by decide) g_1000000 g_1000001

theorem g_1000010 : Tree.Good D 596037 69632 :=
  Tree.good_node' D 596037 69632 18 858181 331776 (by decide) (by decide) (by decide) (by decide) g_10000100 g_10000101

theorem g_10000110 : Tree.Good D 858181 69636 :=
  Tree.good_node' D 858181 69636 21 2955333 2166788 (by decide) (by decide) (by decide) (by decide) g_100001100 g_100001101

theorem g_10000111 : Tree.Good D 858181 331780 :=
  Tree.good_node' D 858181 331780 21 2955333 2428932 (by decide) (by decide) (by decide) (by decide) g_100001110 g_100001111

theorem g_1000011 : Tree.Good D 596037 69636 :=
  Tree.good_node' D 596037 69636 18 858181 331780 (by decide) (by decide) (by decide) (by decide) g_10000110 g_10000111

theorem g_100001 : Tree.Good D 596033 69632 :=
  Tree.good_node' D 596033 69632 2 596037 69636 (by decide) (by decide) (by decide) (by decide) g_1000010 g_1000011

theorem g_10000 : Tree.Good D 591937 65536 :=
  Tree.good_node' D 591937 65536 12 596033 69632 (by decide) (by decide) (by decide) (by decide) g_100000 g_100001

theorem g_1000100 : Tree.Good D 596037 67584 :=
  Tree.good_node' D 596037 67584 18 858181 329728 (by decide) (by decide) (by decide) (by decide) g_10001000 g_10001001

theorem g_10001010 : Tree.Good D 858181 67588 :=
  Tree.good_node' D 858181 67588 21 2955333 2164740 (by decide) (by decide) (by decide) (by decide) g_100010100 g_100010101

theorem g_10001011 : Tree.Good D 858181 329732 :=
  Tree.good_node' D 858181 329732 21 2955333 2426884 (by decide) (by decide) (by decide) (by decide) g_100010110 g_100010111

theorem g_1000101 : Tree.Good D 596037 67588 :=
  Tree.good_node' D 596037 67588 18 858181 329732 (by decide) (by decide) (by decide) (by decide) g_10001010 g_10001011

theorem g_100010 : Tree.Good D 596033 67584 :=
  Tree.good_node' D 596033 67584 2 596037 67588 (by decide) (by decide) (by decide) (by decide) g_1000100 g_1000101

theorem g_10001100 : Tree.Good D 858181 71680 :=
  Tree.good_node' D 858181 71680 21 2955333 2168832 (by decide) (by decide) (by decide) (by decide) g_100011000 g_100011001

theorem g_1000110 : Tree.Good D 596037 71680 :=
  Tree.good_node' D 596037 71680 18 858181 333824 (by decide) (by decide) (by decide) (by decide) g_10001100 g_10001101

theorem g_10001110 : Tree.Good D 858181 71684 :=
  Tree.good_node' D 858181 71684 21 2955333 2168836 (by decide) (by decide) (by decide) (by decide) g_100011100 g_100011101

theorem g_10001111 : Tree.Good D 858181 333828 :=
  Tree.good_node' D 858181 333828 21 2955333 2430980 (by decide) (by decide) (by decide) (by decide) g_100011110 g_100011111

theorem g_1000111 : Tree.Good D 596037 71684 :=
  Tree.good_node' D 596037 71684 18 858181 333828 (by decide) (by decide) (by decide) (by decide) g_10001110 g_10001111

theorem g_100011 : Tree.Good D 596033 71680 :=
  Tree.good_node' D 596033 71680 2 596037 71684 (by decide) (by decide) (by decide) (by decide) g_1000110 g_1000111

theorem g_10001 : Tree.Good D 591937 67584 :=
  Tree.good_node' D 591937 67584 12 596033 71680 (by decide) (by decide) (by decide) (by decide) g_100010 g_100011

theorem g_1000 : Tree.Good D 589889 65536 :=
  Tree.good_node' D 589889 65536 11 591937 67584 (by decide) (by decide) (by decide) (by decide) g_10000 g_10001

theorem g_10010000 : Tree.Good D 858181 65537 :=
  Tree.good_node' D 858181 65537 21 2955333 2162689 (by decide) (by decide) (by decide) (by decide) g_100100000 g_100100001

theorem g_10010001 : Tree.Good D 858181 327681 :=
  Tree.good_node' D 858181 327681 21 2955333 2424833 (by decide) (by decide) (by decide) (by decide) g_100100010 g_100100011

theorem g_1001000 : Tree.Good D 596037 65537 :=
  Tree.good_node' D 596037 65537 18 858181 327681 (by decide) (by decide) (by decide) (by decide) g_10010000 g_10010001

theorem g_10010011 : Tree.Good D 858181 327685 :=
  Tree.good_node' D 858181 327685 21 2955333 2424837 (by decide) (by decide) (by decide) (by decide) g_100100110 g_100100111

theorem g_1001001 : Tree.Good D 596037 65541 :=
  Tree.good_node' D 596037 65541 18 858181 327685 (by decide) (by decide) (by decide) (by decide) g_10010010 g_10010011

theorem g_100100 : Tree.Good D 596033 65537 :=
  Tree.good_node' D 596033 65537 2 596037 65541 (by decide) (by decide) (by decide) (by decide) g_1001000 g_1001001

theorem g_10010101 : Tree.Good D 858181 331777 :=
  Tree.good_node' D 858181 331777 21 2955333 2428929 (by decide) (by decide) (by decide) (by decide) g_100101010 g_100101011

theorem g_1001010 : Tree.Good D 596037 69633 :=
  Tree.good_node' D 596037 69633 18 858181 331777 (by decide) (by decide) (by decide) (by decide) g_10010100 g_10010101

theorem g_10010110 : Tree.Good D 858181 69637 :=
  Tree.good_node' D 858181 69637 21 2955333 2166789 (by decide) (by decide) (by decide) (by decide) g_100101100 g_100101101

theorem g_1001011 : Tree.Good D 596037 69637 :=
  Tree.good_node' D 596037 69637 18 858181 331781 (by decide) (by decide) (by decide) (by decide) g_10010110 g_10010111

theorem g_100101 : Tree.Good D 596033 69633 :=
  Tree.good_node' D 596033 69633 2 596037 69637 (by decide) (by decide) (by decide) (by decide) g_1001010 g_1001011

theorem g_10010 : Tree.Good D 591937 65537 :=
  Tree.good_node' D 591937 65537 12 596033 69633 (by decide) (by decide) (by decide) (by decide) g_100100 g_100101

theorem g_10011001 : Tree.Good D 858181 329729 :=
  Tree.good_node' D 858181 329729 21 2955333 2426881 (by decide) (by decide) (by decide) (by decide) g_100110010 g_100110011

theorem g_1001100 : Tree.Good D 596037 67585 :=
  Tree.good_node' D 596037 67585 18 858181 329729 (by decide) (by decide) (by decide) (by decide) g_10011000 g_10011001

theorem g_10011010 : Tree.Good D 858181 67589 :=
  Tree.good_node' D 858181 67589 21 2955333 2164741 (by decide) (by decide) (by decide) (by decide) g_100110100 g_100110101

theorem g_1001101 : Tree.Good D 596037 67589 :=
  Tree.good_node' D 596037 67589 18 858181 329733 (by decide) (by decide) (by decide) (by decide) g_10011010 g_10011011

theorem g_100110 : Tree.Good D 596033 67585 :=
  Tree.good_node' D 596033 67585 2 596037 67589 (by decide) (by decide) (by decide) (by decide) g_1001100 g_1001101

theorem g_10011100 : Tree.Good D 858181 71681 :=
  Tree.good_node' D 858181 71681 21 2955333 2168833 (by decide) (by decide) (by decide) (by decide) g_100111000 g_100111001

theorem g_1001110 : Tree.Good D 596037 71681 :=
  Tree.good_node' D 596037 71681 18 858181 333825 (by decide) (by decide) (by decide) (by decide) g_10011100 g_10011101

theorem g_10011110 : Tree.Good D 858181 71685 :=
  Tree.good_node' D 858181 71685 21 2955333 2168837 (by decide) (by decide) (by decide) (by decide) g_100111100 g_100111101

theorem g_10011111 : Tree.Good D 858181 333829 :=
  Tree.good_node' D 858181 333829 21 2955333 2430981 (by decide) (by decide) (by decide) (by decide) g_100111110 g_100111111

theorem g_1001111 : Tree.Good D 596037 71685 :=
  Tree.good_node' D 596037 71685 18 858181 333829 (by decide) (by decide) (by decide) (by decide) g_10011110 g_10011111

theorem g_100111 : Tree.Good D 596033 71681 :=
  Tree.good_node' D 596033 71681 2 596037 71685 (by decide) (by decide) (by decide) (by decide) g_1001110 g_1001111

theorem g_10011 : Tree.Good D 591937 67585 :=
  Tree.good_node' D 591937 67585 12 596033 71681 (by decide) (by decide) (by decide) (by decide) g_100110 g_100111

theorem g_1001 : Tree.Good D 589889 65537 :=
  Tree.good_node' D 589889 65537 11 591937 67585 (by decide) (by decide) (by decide) (by decide) g_10010 g_10011

theorem g_100 : Tree.Good D 589888 65536 :=
  Tree.good_node' D 589888 65536 0 589889 65537 (by decide) (by decide) (by decide) (by decide) g_1000 g_1001

theorem g_10100001 : Tree.Good D 858181 851968 :=
  Tree.good_node' D 858181 851968 21 2955333 2949120 (by decide) (by decide) (by decide) (by decide) g_101000010 g_101000011

theorem g_1010000 : Tree.Good D 596037 589824 :=
  Tree.good_node' D 596037 589824 18 858181 851968 (by decide) (by decide) (by decide) (by decide) g_10100000 g_10100001

theorem g_10100010 : Tree.Good D 858181 589828 :=
  Tree.good_node' D 858181 589828 21 2955333 2686980 (by decide) (by decide) (by decide) (by decide) g_101000100 g_101000101

theorem g_10100011 : Tree.Good D 858181 851972 :=
  Tree.good_node' D 858181 851972 21 2955333 2949124 (by decide) (by decide) (by decide) (by decide) g_101000110 g_101000111

theorem g_1010001 : Tree.Good D 596037 589828 :=
  Tree.good_node' D 596037 589828 18 858181 851972 (by decide) (by decide) (by decide) (by decide) g_10100010 g_10100011

theorem g_101000 : Tree.Good D 596033 589824 :=
  Tree.good_node' D 596033 589824 2 596037 589828 (by decide) (by decide) (by decide) (by decide) g_1010000 g_1010001

theorem g_10100100 : Tree.Good D 858181 593920 :=
  Tree.good_node' D 858181 593920 21 2955333 2691072 (by decide) (by decide) (by decide) (by decide) g_101001000 g_101001001

theorem g_1010010 : Tree.Good D 596037 593920 :=
  Tree.good_node' D 596037 593920 18 858181 856064 (by decide) (by decide) (by decide) (by decide) g_10100100 g_10100101

theorem g_10100110 : Tree.Good D 858181 593924 :=
  Tree.good_node' D 858181 593924 21 2955333 2691076 (by decide) (by decide) (by decide) (by decide) g_101001100 g_101001101

theorem g_10100111 : Tree.Good D 858181 856068 :=
  Tree.good_node' D 858181 856068 21 2955333 2953220 (by decide) (by decide) (by decide) (by decide) g_101001110 g_101001111

theorem g_1010011 : Tree.Good D 596037 593924 :=
  Tree.good_node' D 596037 593924 18 858181 856068 (by decide) (by decide) (by decide) (by decide) g_10100110 g_10100111

theorem g_101001 : Tree.Good D 596033 593920 :=
  Tree.good_node' D 596033 593920 2 596037 593924 (by decide) (by decide) (by decide) (by decide) g_1010010 g_1010011

theorem g_10100 : Tree.Good D 591937 589824 :=
  Tree.good_node' D 591937 589824 12 596033 593920 (by decide) (by decide) (by decide) (by decide) g_101000 g_101001

theorem g_10101000 : Tree.Good D 858181 591872 :=
  Tree.good_node' D 858181 591872 21 2955333 2689024 (by decide) (by decide) (by decide) (by decide) g_101010000 g_101010001

theorem g_1010100 : Tree.Good D 596037 591872 :=
  Tree.good_node' D 596037 591872 18 858181 854016 (by decide) (by decide) (by decide) (by decide) g_10101000 g_10101001

theorem g_10101010 : Tree.Good D 858181 591876 :=
  Tree.good_node' D 858181 591876 21 2955333 2689028 (by decide) (by decide) (by decide) (by decide) g_101010100 g_101010101

theorem g_10101011 : Tree.Good D 858181 854020 :=
  Tree.good_node' D 858181 854020 21 2955333 2951172 (by decide) (by decide) (by decide) (by decide) g_101010110 g_101010111

theorem g_1010101 : Tree.Good D 596037 591876 :=
  Tree.good_node' D 596037 591876 18 858181 854020 (by decide) (by decide) (by decide) (by decide) g_10101010 g_10101011

theorem g_101010 : Tree.Good D 596033 591872 :=
  Tree.good_node' D 596033 591872 2 596037 591876 (by decide) (by decide) (by decide) (by decide) g_1010100 g_1010101

theorem g_10101101 : Tree.Good D 858181 858112 :=
  Tree.good_node' D 858181 858112 21 2955333 2955264 (by decide) (by decide) (by decide) (by decide) g_101011010 g_101011011

theorem g_1010110 : Tree.Good D 596037 595968 :=
  Tree.good_node' D 596037 595968 18 858181 858112 (by decide) (by decide) (by decide) (by decide) g_10101100 g_10101101

theorem g_10101110 : Tree.Good D 858181 595972 :=
  Tree.good_node' D 858181 595972 21 2955333 2693124 (by decide) (by decide) (by decide) (by decide) g_101011100 g_101011101

theorem g_10101111 : Tree.Good D 858181 858116 :=
  Tree.good_node' D 858181 858116 21 2955333 2955268 (by decide) (by decide) (by decide) (by decide) g_101011110 g_101011111

theorem g_1010111 : Tree.Good D 596037 595972 :=
  Tree.good_node' D 596037 595972 18 858181 858116 (by decide) (by decide) (by decide) (by decide) g_10101110 g_10101111

theorem g_101011 : Tree.Good D 596033 595968 :=
  Tree.good_node' D 596033 595968 2 596037 595972 (by decide) (by decide) (by decide) (by decide) g_1010110 g_1010111

theorem g_10101 : Tree.Good D 591937 591872 :=
  Tree.good_node' D 591937 591872 12 596033 595968 (by decide) (by decide) (by decide) (by decide) g_101010 g_101011

theorem g_1010 : Tree.Good D 589889 589824 :=
  Tree.good_node' D 589889 589824 11 591937 591872 (by decide) (by decide) (by decide) (by decide) g_10100 g_10101

theorem g_10110000 : Tree.Good D 858181 589825 :=
  Tree.good_node' D 858181 589825 21 2955333 2686977 (by decide) (by decide) (by decide) (by decide) g_101100000 g_101100001

theorem g_10110001 : Tree.Good D 858181 851969 :=
  Tree.good_node' D 858181 851969 21 2955333 2949121 (by decide) (by decide) (by decide) (by decide) g_101100010 g_101100011

theorem g_1011000 : Tree.Good D 596037 589825 :=
  Tree.good_node' D 596037 589825 18 858181 851969 (by decide) (by decide) (by decide) (by decide) g_10110000 g_10110001

theorem g_10110011 : Tree.Good D 858181 851973 :=
  Tree.good_node' D 858181 851973 21 2955333 2949125 (by decide) (by decide) (by decide) (by decide) g_101100110 g_101100111

theorem g_1011001 : Tree.Good D 596037 589829 :=
  Tree.good_node' D 596037 589829 18 858181 851973 (by decide) (by decide) (by decide) (by decide) g_10110010 g_10110011

theorem g_101100 : Tree.Good D 596033 589825 :=
  Tree.good_node' D 596033 589825 2 596037 589829 (by decide) (by decide) (by decide) (by decide) g_1011000 g_1011001

theorem g_10110100 : Tree.Good D 858181 593921 :=
  Tree.good_node' D 858181 593921 21 2955333 2691073 (by decide) (by decide) (by decide) (by decide) g_101101000 g_101101001

theorem g_10110101 : Tree.Good D 858181 856065 :=
  Tree.good_node' D 858181 856065 21 2955333 2953217 (by decide) (by decide) (by decide) (by decide) g_101101010 g_101101011

theorem g_1011010 : Tree.Good D 596037 593921 :=
  Tree.good_node' D 596037 593921 18 858181 856065 (by decide) (by decide) (by decide) (by decide) g_10110100 g_10110101

theorem g_10110110 : Tree.Good D 858181 593925 :=
  Tree.good_node' D 858181 593925 21 2955333 2691077 (by decide) (by decide) (by decide) (by decide) g_101101100 g_101101101

theorem g_1011011 : Tree.Good D 596037 593925 :=
  Tree.good_node' D 596037 593925 18 858181 856069 (by decide) (by decide) (by decide) (by decide) g_10110110 g_10110111

theorem g_101101 : Tree.Good D 596033 593921 :=
  Tree.good_node' D 596033 593921 2 596037 593925 (by decide) (by decide) (by decide) (by decide) g_1011010 g_1011011

theorem g_10110 : Tree.Good D 591937 589825 :=
  Tree.good_node' D 591937 589825 12 596033 593921 (by decide) (by decide) (by decide) (by decide) g_101100 g_101101

theorem g_10111000 : Tree.Good D 858181 591873 :=
  Tree.good_node' D 858181 591873 21 2955333 2689025 (by decide) (by decide) (by decide) (by decide) g_101110000 g_101110001

theorem g_10111001 : Tree.Good D 858181 854017 :=
  Tree.good_node' D 858181 854017 21 2955333 2951169 (by decide) (by decide) (by decide) (by decide) g_101110010 g_101110011

theorem g_1011100 : Tree.Good D 596037 591873 :=
  Tree.good_node' D 596037 591873 18 858181 854017 (by decide) (by decide) (by decide) (by decide) g_10111000 g_10111001

theorem g_10111010 : Tree.Good D 858181 591877 :=
  Tree.good_node' D 858181 591877 21 2955333 2689029 (by decide) (by decide) (by decide) (by decide) g_101110100 g_101110101

theorem g_1011101 : Tree.Good D 596037 591877 :=
  Tree.good_node' D 596037 591877 18 858181 854021 (by decide) (by decide) (by decide) (by decide) g_10111010 g_10111011

theorem g_101110 : Tree.Good D 596033 591873 :=
  Tree.good_node' D 596033 591873 2 596037 591877 (by decide) (by decide) (by decide) (by decide) g_1011100 g_1011101

theorem g_10111101 : Tree.Good D 858181 858113 :=
  Tree.good_node' D 858181 858113 21 2955333 2955265 (by decide) (by decide) (by decide) (by decide) g_101111010 g_101111011

theorem g_1011110 : Tree.Good D 596037 595969 :=
  Tree.good_node' D 596037 595969 18 858181 858113 (by decide) (by decide) (by decide) (by decide) g_10111100 g_10111101

theorem g_10111110 : Tree.Good D 858181 595973 :=
  Tree.good_node' D 858181 595973 21 2955333 2693125 (by decide) (by decide) (by decide) (by decide) g_101111100 g_101111101

theorem g_10111111 : Tree.Good D 858181 858117 :=
  Tree.good_node' D 858181 858117 21 2955333 2955269 (by decide) (by decide) (by decide) (by decide) g_101111110 g_101111111

theorem g_1011111 : Tree.Good D 596037 595973 :=
  Tree.good_node' D 596037 595973 18 858181 858117 (by decide) (by decide) (by decide) (by decide) g_10111110 g_10111111

theorem g_101111 : Tree.Good D 596033 595969 :=
  Tree.good_node' D 596033 595969 2 596037 595973 (by decide) (by decide) (by decide) (by decide) g_1011110 g_1011111

theorem g_10111 : Tree.Good D 591937 591873 :=
  Tree.good_node' D 591937 591873 12 596033 595969 (by decide) (by decide) (by decide) (by decide) g_101110 g_101111

theorem g_1011 : Tree.Good D 589889 589825 :=
  Tree.good_node' D 589889 589825 11 591937 591873 (by decide) (by decide) (by decide) (by decide) g_10110 g_10111

theorem g_101 : Tree.Good D 589888 589824 :=
  Tree.good_node' D 589888 589824 0 589889 589825 (by decide) (by decide) (by decide) (by decide) g_1010 g_1011

theorem g_10 : Tree.Good D 65600 65536 :=
  Tree.good_node' D 65600 65536 19 589888 589824 (by decide) (by decide) (by decide) (by decide) g_100 g_101

theorem g_11000001 : Tree.Good D 858181 327744 :=
  Tree.good_node' D 858181 327744 21 2955333 2424896 (by decide) (by decide) (by decide) (by decide) g_110000010 g_110000011

theorem g_1100000 : Tree.Good D 596037 65600 :=
  Tree.good_node' D 596037 65600 18 858181 327744 (by decide) (by decide) (by decide) (by decide) g_11000000 g_11000001

theorem g_11000010 : Tree.Good D 858181 65604 :=
  Tree.good_node' D 858181 65604 21 2955333 2162756 (by decide) (by decide) (by decide) (by decide) g_110000100 g_110000101

theorem g_11000011 : Tree.Good D 858181 327748 :=
  Tree.good_node' D 858181 327748 21 2955333 2424900 (by decide) (by decide) (by decide) (by decide) g_110000110 g_110000111

theorem g_1100001 : Tree.Good D 596037 65604 :=
  Tree.good_node' D 596037 65604 18 858181 327748 (by decide) (by decide) (by decide) (by decide) g_11000010 g_11000011

theorem g_110000 : Tree.Good D 596033 65600 :=
  Tree.good_node' D 596033 65600 2 596037 65604 (by decide) (by decide) (by decide) (by decide) g_1100000 g_1100001

theorem g_11000100 : Tree.Good D 858181 69696 :=
  Tree.good_node' D 858181 69696 21 2955333 2166848 (by decide) (by decide) (by decide) (by decide) g_110001000 g_110001001

theorem g_1100010 : Tree.Good D 596037 69696 :=
  Tree.good_node' D 596037 69696 18 858181 331840 (by decide) (by decide) (by decide) (by decide) g_11000100 g_11000101

theorem g_11000111 : Tree.Good D 858181 331844 :=
  Tree.good_node' D 858181 331844 21 2955333 2428996 (by decide) (by decide) (by decide) (by decide) g_110001110 g_110001111

theorem g_1100011 : Tree.Good D 596037 69700 :=
  Tree.good_node' D 596037 69700 18 858181 331844 (by decide) (by decide) (by decide) (by decide) g_11000110 g_11000111

theorem g_110001 : Tree.Good D 596033 69696 :=
  Tree.good_node' D 596033 69696 2 596037 69700 (by decide) (by decide) (by decide) (by decide) g_1100010 g_1100011

theorem g_11000 : Tree.Good D 591937 65600 :=
  Tree.good_node' D 591937 65600 12 596033 69696 (by decide) (by decide) (by decide) (by decide) g_110000 g_110001

theorem g_11001000 : Tree.Good D 858181 67648 :=
  Tree.good_node' D 858181 67648 21 2955333 2164800 (by decide) (by decide) (by decide) (by decide) g_110010000 g_110010001

theorem g_1100100 : Tree.Good D 596037 67648 :=
  Tree.good_node' D 596037 67648 18 858181 329792 (by decide) (by decide) (by decide) (by decide) g_11001000 g_11001001

theorem g_11001011 : Tree.Good D 858181 329796 :=
  Tree.good_node' D 858181 329796 21 2955333 2426948 (by decide) (by decide) (by decide) (by decide) g_110010110 g_110010111

theorem g_1100101 : Tree.Good D 596037 67652 :=
  Tree.good_node' D 596037 67652 18 858181 329796 (by decide) (by decide) (by decide) (by decide) g_11001010 g_11001011

theorem g_110010 : Tree.Good D 596033 67648 :=
  Tree.good_node' D 596033 67648 2 596037 67652 (by decide) (by decide) (by decide) (by decide) g_1100100 g_1100101

theorem g_11001100 : Tree.Good D 858181 71744 :=
  Tree.good_node' D 858181 71744 21 2955333 2168896 (by decide) (by decide) (by decide) (by decide) g_110011000 g_110011001

theorem g_11001101 : Tree.Good D 858181 333888 :=
  Tree.good_node' D 858181 333888 21 2955333 2431040 (by decide) (by decide) (by decide) (by decide) g_110011010 g_110011011

theorem g_1100110 : Tree.Good D 596037 71744 :=
  Tree.good_node' D 596037 71744 18 858181 333888 (by decide) (by decide) (by decide) (by decide) g_11001100 g_11001101

theorem g_11001110 : Tree.Good D 858181 71748 :=
  Tree.good_node' D 858181 71748 21 2955333 2168900 (by decide) (by decide) (by decide) (by decide) g_110011100 g_110011101

theorem g_1100111 : Tree.Good D 596037 71748 :=
  Tree.good_node' D 596037 71748 18 858181 333892 (by decide) (by decide) (by decide) (by decide) g_11001110 g_11001111

theorem g_110011 : Tree.Good D 596033 71744 :=
  Tree.good_node' D 596033 71744 2 596037 71748 (by decide) (by decide) (by decide) (by decide) g_1100110 g_1100111

theorem g_11001 : Tree.Good D 591937 67648 :=
  Tree.good_node' D 591937 67648 12 596033 71744 (by decide) (by decide) (by decide) (by decide) g_110010 g_110011

theorem g_1100 : Tree.Good D 589889 65600 :=
  Tree.good_node' D 589889 65600 11 591937 67648 (by decide) (by decide) (by decide) (by decide) g_11000 g_11001

theorem g_11010000 : Tree.Good D 858181 65601 :=
  Tree.good_node' D 858181 65601 21 2955333 2162753 (by decide) (by decide) (by decide) (by decide) g_110100000 g_110100001

theorem g_11010001 : Tree.Good D 858181 327745 :=
  Tree.good_node' D 858181 327745 21 2955333 2424897 (by decide) (by decide) (by decide) (by decide) g_110100010 g_110100011

theorem g_1101000 : Tree.Good D 596037 65601 :=
  Tree.good_node' D 596037 65601 18 858181 327745 (by decide) (by decide) (by decide) (by decide) g_11010000 g_11010001

theorem g_11010011 : Tree.Good D 858181 327749 :=
  Tree.good_node' D 858181 327749 21 2955333 2424901 (by decide) (by decide) (by decide) (by decide) g_110100110 g_110100111

theorem g_1101001 : Tree.Good D 596037 65605 :=
  Tree.good_node' D 596037 65605 18 858181 327749 (by decide) (by decide) (by decide) (by decide) g_11010010 g_11010011

theorem g_110100 : Tree.Good D 596033 65601 :=
  Tree.good_node' D 596033 65601 2 596037 65605 (by decide) (by decide) (by decide) (by decide) g_1101000 g_1101001

theorem g_11010100 : Tree.Good D 858181 69697 :=
  Tree.good_node' D 858181 69697 21 2955333 2166849 (by decide) (by decide) (by decide) (by decide) g_110101000 g_110101001

theorem g_11010101 : Tree.Good D 858181 331841 :=
  Tree.good_node' D 858181 331841 21 2955333 2428993 (by decide) (by decide) (by decide) (by decide) g_110101010 g_110101011

theorem g_1101010 : Tree.Good D 596037 69697 :=
  Tree.good_node' D 596037 69697 18 858181 331841 (by decide) (by decide) (by decide) (by decide) g_11010100 g_11010101

theorem g_1101011 : Tree.Good D 596037 69701 :=
  Tree.good_node' D 596037 69701 18 858181 331845 (by decide) (by decide) (by decide) (by decide) g_11010110 g_11010111

theorem g_110101 : Tree.Good D 596033 69697 :=
  Tree.good_node' D 596033 69697 2 596037 69701 (by decide) (by decide) (by decide) (by decide) g_1101010 g_1101011

theorem g_11010 : Tree.Good D 591937 65601 :=
  Tree.good_node' D 591937 65601 12 596033 69697 (by decide) (by decide) (by decide) (by decide) g_110100 g_110101

theorem g_11011000 : Tree.Good D 858181 67649 :=
  Tree.good_node' D 858181 67649 21 2955333 2164801 (by decide) (by decide) (by decide) (by decide) g_110110000 g_110110001

theorem g_11011001 : Tree.Good D 858181 329793 :=
  Tree.good_node' D 858181 329793 21 2955333 2426945 (by decide) (by decide) (by decide) (by decide) g_110110010 g_110110011

theorem g_1101100 : Tree.Good D 596037 67649 :=
  Tree.good_node' D 596037 67649 18 858181 329793 (by decide) (by decide) (by decide) (by decide) g_11011000 g_11011001

theorem g_1101101 : Tree.Good D 596037 67653 :=
  Tree.good_node' D 596037 67653 18 858181 329797 (by decide) (by decide) (by decide) (by decide) g_11011010 g_11011011

theorem g_110110 : Tree.Good D 596033 67649 :=
  Tree.good_node' D 596033 67649 2 596037 67653 (by decide) (by decide) (by decide) (by decide) g_1101100 g_1101101

theorem g_11011100 : Tree.Good D 858181 71745 :=
  Tree.good_node' D 858181 71745 21 2955333 2168897 (by decide) (by decide) (by decide) (by decide) g_110111000 g_110111001

theorem g_11011101 : Tree.Good D 858181 333889 :=
  Tree.good_node' D 858181 333889 21 2955333 2431041 (by decide) (by decide) (by decide) (by decide) g_110111010 g_110111011

theorem g_1101110 : Tree.Good D 596037 71745 :=
  Tree.good_node' D 596037 71745 18 858181 333889 (by decide) (by decide) (by decide) (by decide) g_11011100 g_11011101

theorem g_11011110 : Tree.Good D 858181 71749 :=
  Tree.good_node' D 858181 71749 21 2955333 2168901 (by decide) (by decide) (by decide) (by decide) g_110111100 g_110111101

theorem g_1101111 : Tree.Good D 596037 71749 :=
  Tree.good_node' D 596037 71749 18 858181 333893 (by decide) (by decide) (by decide) (by decide) g_11011110 g_11011111

theorem g_110111 : Tree.Good D 596033 71745 :=
  Tree.good_node' D 596033 71745 2 596037 71749 (by decide) (by decide) (by decide) (by decide) g_1101110 g_1101111

theorem g_11011 : Tree.Good D 591937 67649 :=
  Tree.good_node' D 591937 67649 12 596033 71745 (by decide) (by decide) (by decide) (by decide) g_110110 g_110111

theorem g_1101 : Tree.Good D 589889 65601 :=
  Tree.good_node' D 589889 65601 11 591937 67649 (by decide) (by decide) (by decide) (by decide) g_11010 g_11011

theorem g_110 : Tree.Good D 589888 65600 :=
  Tree.good_node' D 589888 65600 0 589889 65601 (by decide) (by decide) (by decide) (by decide) g_1100 g_1101

theorem g_11100001 : Tree.Good D 858181 852032 :=
  Tree.good_node' D 858181 852032 21 2955333 2949184 (by decide) (by decide) (by decide) (by decide) g_111000010 g_111000011

theorem g_1110000 : Tree.Good D 596037 589888 :=
  Tree.good_node' D 596037 589888 18 858181 852032 (by decide) (by decide) (by decide) (by decide) g_11100000 g_11100001

theorem g_11100010 : Tree.Good D 858181 589892 :=
  Tree.good_node' D 858181 589892 21 2955333 2687044 (by decide) (by decide) (by decide) (by decide) g_111000100 g_111000101

theorem g_11100011 : Tree.Good D 858181 852036 :=
  Tree.good_node' D 858181 852036 21 2955333 2949188 (by decide) (by decide) (by decide) (by decide) g_111000110 g_111000111

theorem g_1110001 : Tree.Good D 596037 589892 :=
  Tree.good_node' D 596037 589892 18 858181 852036 (by decide) (by decide) (by decide) (by decide) g_11100010 g_11100011

theorem g_111000 : Tree.Good D 596033 589888 :=
  Tree.good_node' D 596033 589888 2 596037 589892 (by decide) (by decide) (by decide) (by decide) g_1110000 g_1110001

theorem g_11100100 : Tree.Good D 858181 593984 :=
  Tree.good_node' D 858181 593984 21 2955333 2691136 (by decide) (by decide) (by decide) (by decide) g_111001000 g_111001001

theorem g_1110010 : Tree.Good D 596037 593984 :=
  Tree.good_node' D 596037 593984 18 858181 856128 (by decide) (by decide) (by decide) (by decide) g_11100100 g_11100101

theorem g_11100110 : Tree.Good D 858181 593988 :=
  Tree.good_node' D 858181 593988 21 2955333 2691140 (by decide) (by decide) (by decide) (by decide) g_111001100 g_111001101

theorem g_11100111 : Tree.Good D 858181 856132 :=
  Tree.good_node' D 858181 856132 21 2955333 2953284 (by decide) (by decide) (by decide) (by decide) g_111001110 g_111001111

theorem g_1110011 : Tree.Good D 596037 593988 :=
  Tree.good_node' D 596037 593988 18 858181 856132 (by decide) (by decide) (by decide) (by decide) g_11100110 g_11100111

theorem g_111001 : Tree.Good D 596033 593984 :=
  Tree.good_node' D 596033 593984 2 596037 593988 (by decide) (by decide) (by decide) (by decide) g_1110010 g_1110011

theorem g_11100 : Tree.Good D 591937 589888 :=
  Tree.good_node' D 591937 589888 12 596033 593984 (by decide) (by decide) (by decide) (by decide) g_111000 g_111001

theorem g_11101000 : Tree.Good D 858181 591936 :=
  Tree.good_node' D 858181 591936 21 2955333 2689088 (by decide) (by decide) (by decide) (by decide) g_111010000 g_111010001

theorem g_1110100 : Tree.Good D 596037 591936 :=
  Tree.good_node' D 596037 591936 18 858181 854080 (by decide) (by decide) (by decide) (by decide) g_11101000 g_11101001

theorem g_11101010 : Tree.Good D 858181 591940 :=
  Tree.good_node' D 858181 591940 21 2955333 2689092 (by decide) (by decide) (by decide) (by decide) g_111010100 g_111010101

theorem g_11101011 : Tree.Good D 858181 854084 :=
  Tree.good_node' D 858181 854084 21 2955333 2951236 (by decide) (by decide) (by decide) (by decide) g_111010110 g_111010111

theorem g_1110101 : Tree.Good D 596037 591940 :=
  Tree.good_node' D 596037 591940 18 858181 854084 (by decide) (by decide) (by decide) (by decide) g_11101010 g_11101011

theorem g_111010 : Tree.Good D 596033 591936 :=
  Tree.good_node' D 596033 591936 2 596037 591940 (by decide) (by decide) (by decide) (by decide) g_1110100 g_1110101

theorem g_11101100 : Tree.Good D 858181 596032 :=
  Tree.good_node' D 858181 596032 21 2955333 2693184 (by decide) (by decide) (by decide) (by decide) g_111011000 g_111011001

theorem g_11101101 : Tree.Good D 858181 858176 :=
  Tree.good_node' D 858181 858176 21 2955333 2955328 (by decide) (by decide) (by decide) (by decide) g_111011010 g_111011011

theorem g_1110110 : Tree.Good D 596037 596032 :=
  Tree.good_node' D 596037 596032 18 858181 858176 (by decide) (by decide) (by decide) (by decide) g_11101100 g_11101101

theorem g_11101111 : Tree.Good D 858181 858180 :=
  Tree.good_node' D 858181 858180 21 2955333 2955332 (by decide) (by decide) (by decide) (by decide) g_111011110 g_111011111

theorem g_1110111 : Tree.Good D 596037 596036 :=
  Tree.good_node' D 596037 596036 18 858181 858180 (by decide) (by decide) (by decide) (by decide) g_11101110 g_11101111

theorem g_111011 : Tree.Good D 596033 596032 :=
  Tree.good_node' D 596033 596032 2 596037 596036 (by decide) (by decide) (by decide) (by decide) g_1110110 g_1110111

theorem g_11101 : Tree.Good D 591937 591936 :=
  Tree.good_node' D 591937 591936 12 596033 596032 (by decide) (by decide) (by decide) (by decide) g_111010 g_111011

theorem g_1110 : Tree.Good D 589889 589888 :=
  Tree.good_node' D 589889 589888 11 591937 591936 (by decide) (by decide) (by decide) (by decide) g_11100 g_11101

theorem g_11110000 : Tree.Good D 858181 589889 :=
  Tree.good_node' D 858181 589889 21 2955333 2687041 (by decide) (by decide) (by decide) (by decide) g_111100000 g_111100001

theorem g_11110001 : Tree.Good D 858181 852033 :=
  Tree.good_node' D 858181 852033 21 2955333 2949185 (by decide) (by decide) (by decide) (by decide) g_111100010 g_111100011

theorem g_1111000 : Tree.Good D 596037 589889 :=
  Tree.good_node' D 596037 589889 18 858181 852033 (by decide) (by decide) (by decide) (by decide) g_11110000 g_11110001

theorem g_11110011 : Tree.Good D 858181 852037 :=
  Tree.good_node' D 858181 852037 21 2955333 2949189 (by decide) (by decide) (by decide) (by decide) g_111100110 g_111100111

theorem g_1111001 : Tree.Good D 596037 589893 :=
  Tree.good_node' D 596037 589893 18 858181 852037 (by decide) (by decide) (by decide) (by decide) g_11110010 g_11110011

theorem g_111100 : Tree.Good D 596033 589889 :=
  Tree.good_node' D 596033 589889 2 596037 589893 (by decide) (by decide) (by decide) (by decide) g_1111000 g_1111001

theorem g_11110100 : Tree.Good D 858181 593985 :=
  Tree.good_node' D 858181 593985 21 2955333 2691137 (by decide) (by decide) (by decide) (by decide) g_111101000 g_111101001

theorem g_11110101 : Tree.Good D 858181 856129 :=
  Tree.good_node' D 858181 856129 21 2955333 2953281 (by decide) (by decide) (by decide) (by decide) g_111101010 g_111101011

theorem g_1111010 : Tree.Good D 596037 593985 :=
  Tree.good_node' D 596037 593985 18 858181 856129 (by decide) (by decide) (by decide) (by decide) g_11110100 g_11110101

theorem g_11110110 : Tree.Good D 858181 593989 :=
  Tree.good_node' D 858181 593989 21 2955333 2691141 (by decide) (by decide) (by decide) (by decide) g_111101100 g_111101101

theorem g_1111011 : Tree.Good D 596037 593989 :=
  Tree.good_node' D 596037 593989 18 858181 856133 (by decide) (by decide) (by decide) (by decide) g_11110110 g_11110111

theorem g_111101 : Tree.Good D 596033 593985 :=
  Tree.good_node' D 596033 593985 2 596037 593989 (by decide) (by decide) (by decide) (by decide) g_1111010 g_1111011

theorem g_11110 : Tree.Good D 591937 589889 :=
  Tree.good_node' D 591937 589889 12 596033 593985 (by decide) (by decide) (by decide) (by decide) g_111100 g_111101

theorem g_11111000 : Tree.Good D 858181 591937 :=
  Tree.good_node' D 858181 591937 21 2955333 2689089 (by decide) (by decide) (by decide) (by decide) g_111110000 g_111110001

theorem g_11111001 : Tree.Good D 858181 854081 :=
  Tree.good_node' D 858181 854081 21 2955333 2951233 (by decide) (by decide) (by decide) (by decide) g_111110010 g_111110011

theorem g_1111100 : Tree.Good D 596037 591937 :=
  Tree.good_node' D 596037 591937 18 858181 854081 (by decide) (by decide) (by decide) (by decide) g_11111000 g_11111001

theorem g_11111010 : Tree.Good D 858181 591941 :=
  Tree.good_node' D 858181 591941 21 2955333 2689093 (by decide) (by decide) (by decide) (by decide) g_111110100 g_111110101

theorem g_1111101 : Tree.Good D 596037 591941 :=
  Tree.good_node' D 596037 591941 18 858181 854085 (by decide) (by decide) (by decide) (by decide) g_11111010 g_11111011

theorem g_111110 : Tree.Good D 596033 591937 :=
  Tree.good_node' D 596033 591937 2 596037 591941 (by decide) (by decide) (by decide) (by decide) g_1111100 g_1111101

theorem g_11111100 : Tree.Good D 858181 596033 :=
  Tree.good_node' D 858181 596033 21 2955333 2693185 (by decide) (by decide) (by decide) (by decide) g_111111000 g_111111001

theorem g_11111101 : Tree.Good D 858181 858177 :=
  Tree.good_node' D 858181 858177 21 2955333 2955329 (by decide) (by decide) (by decide) (by decide) g_111111010 g_111111011

theorem g_1111110 : Tree.Good D 596037 596033 :=
  Tree.good_node' D 596037 596033 18 858181 858177 (by decide) (by decide) (by decide) (by decide) g_11111100 g_11111101

theorem g_11111111 : Tree.Good D 858181 858181 :=
  Tree.good_node' D 858181 858181 21 2955333 2955333 (by decide) (by decide) (by decide) (by decide) g_111111110 g_111111111

theorem g_1111111 : Tree.Good D 596037 596037 :=
  Tree.good_node' D 596037 596037 18 858181 858181 (by decide) (by decide) (by decide) (by decide) g_11111110 g_11111111

theorem g_111111 : Tree.Good D 596033 596033 :=
  Tree.good_node' D 596033 596033 2 596037 596037 (by decide) (by decide) (by decide) (by decide) g_1111110 g_1111111

theorem g_11111 : Tree.Good D 591937 591937 :=
  Tree.good_node' D 591937 591937 12 596033 596033 (by decide) (by decide) (by decide) (by decide) g_111110 g_111111

theorem g_1111 : Tree.Good D 589889 589889 :=
  Tree.good_node' D 589889 589889 11 591937 591937 (by decide) (by decide) (by decide) (by decide) g_11110 g_11111

theorem g_111 : Tree.Good D 589888 589888 :=
  Tree.good_node' D 589888 589888 0 589889 589889 (by decide) (by decide) (by decide) (by decide) g_1110 g_1111

theorem g_11 : Tree.Good D 65600 65600 :=
  Tree.good_node' D 65600 65600 19 589888 589888 (by decide) (by decide) (by decide) (by decide) g_110 g_111

theorem g_1 : Tree.Good D 65536 65536 :=
  Tree.good_node' D 65536 65536 6 65600 65600 (by decide) (by decide) (by decide) (by decide) g_10 g_11

theorem g_root : Tree.Good D 0 0 :=
  Tree.good_node' D 0 0 16 65536 65536 (by decide) (by decide) (by decide) (by decide) g_0 g_1

theorem dist_lt (x y : Fin 22) : G.dist x y < 4 := by
  rw [dist_eq]; exact D_lt x y

theorem not_isMResolving (W : Finset (Fin 22)) (hW : W ≠ Finset.univ) : ¬ IsMResolving G W := by
  obtain ⟨u, v, huv, h⟩ := g_root W (fun w hw => by simp at hw) hW
  exact not_isMResolving_of_counts G W u v huv 4 dist_lt (fun d _ => by simpa only [dist_eq] using h d)

theorem univ_counts : ∀ u v : Fin 22, u ≠ v → ∃ d, d < 4 ∧
    ((Finset.univ : Finset (Fin 22)).filter (fun w => D u w = d)).card ≠
    ((Finset.univ : Finset (Fin 22)).filter (fun w => D v w = d)).card := by
  decide +kernel

theorem isMResolving_univ : IsMResolving G Finset.univ := by
  apply isMResolving_of_counts
  intro u v huv
  obtain ⟨d, -, hd⟩ := univ_counts u v huv
  exact ⟨d, by simpa only [dist_eq] using hd⟩

theorem mdim_eq : mdim G = 22 := by
  apply le_antisymm
  · calc mdim G ≤ ((Finset.univ : Finset (Fin 22)).card : ℕ∞) :=
          iInf₂_le (f := fun (W : Finset (Fin 22)) (_ : IsMResolving G W) => (W.card : ℕ∞))
            Finset.univ isMResolving_univ
      _ = 22 := by simp
  · refine le_iInf₂ (fun W hW => ?_)
    by_cases h : W = Finset.univ
    · subst h; simp
    · exact absurd hW (not_isMResolving W h)

end MultisetDim.Graph22
