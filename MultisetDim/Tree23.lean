module

public import MultisetDim.Tree23Part0
public import MultisetDim.Tree23Part1
public import MultisetDim.Tree23Part2
public import MultisetDim.Tree23Part3
public import MultisetDim.Counting

@[expose] public section

/-!
# No proper subset of `V(G)` is m-resolving, so `mdim G = 23`

The decision-tree certificate (`MultisetDim.Tree`): the subtrees below depth 9 are checked in
`Tree23Part*`; here they are glued with `Tree.good_node`.
-/

set_option linter.unusedSectionVars false

namespace MultisetDim.Graph23

theorem g_00010010 : Tree.Good D 6883521 4194305 :=
  Tree.good_node' D 6883521 4194305 17 7014593 4325377 (by decide) (by decide) (by decide) (by decide) g_000100100 g_000100101

theorem g_00010011 : Tree.Good D 6883521 4196353 :=
  Tree.good_node' D 6883521 4196353 17 7014593 4327425 (by decide) (by decide) (by decide) (by decide) g_000100110 g_000100111

theorem g_0001001 : Tree.Good D 6881473 4194305 :=
  Tree.good_node' D 6881473 4194305 11 6883521 4196353 (by decide) (by decide) (by decide) (by decide) g_00010010 g_00010011

theorem g_000100 : Tree.Good D 2687169 1 :=
  Tree.good_node' D 2687169 1 22 6881473 4194305 (by decide) (by decide) (by decide) (by decide) g_0001000 g_0001001

theorem g_00010100 : Tree.Good D 6883521 2097153 :=
  Tree.good_node' D 6883521 2097153 17 7014593 2228225 (by decide) (by decide) (by decide) (by decide) g_000101000 g_000101001

theorem g_00010101 : Tree.Good D 6883521 2099201 :=
  Tree.good_node' D 6883521 2099201 17 7014593 2230273 (by decide) (by decide) (by decide) (by decide) g_000101010 g_000101011

theorem g_0001010 : Tree.Good D 6881473 2097153 :=
  Tree.good_node' D 6881473 2097153 11 6883521 2099201 (by decide) (by decide) (by decide) (by decide) g_00010100 g_00010101

theorem g_000101 : Tree.Good D 2687169 2097153 :=
  Tree.good_node' D 2687169 2097153 22 6881473 6291457 (by decide) (by decide) (by decide) (by decide) g_0001010 g_0001011

theorem g_00010 : Tree.Good D 590017 1 :=
  Tree.good_node' D 590017 1 21 2687169 2097153 (by decide) (by decide) (by decide) (by decide) g_000100 g_000101

theorem g_00011000 : Tree.Good D 6883521 129 :=
  Tree.good_node' D 6883521 129 17 7014593 131201 (by decide) (by decide) (by decide) (by decide) g_000110000 g_000110001

theorem g_00011001 : Tree.Good D 6883521 2177 :=
  Tree.good_node' D 6883521 2177 17 7014593 133249 (by decide) (by decide) (by decide) (by decide) g_000110010 g_000110011

theorem g_0001100 : Tree.Good D 6881473 129 :=
  Tree.good_node' D 6881473 129 11 6883521 2177 (by decide) (by decide) (by decide) (by decide) g_00011000 g_00011001

theorem g_00011010 : Tree.Good D 6883521 4194433 :=
  Tree.good_node' D 6883521 4194433 17 7014593 4325505 (by decide) (by decide) (by decide) (by decide) g_000110100 g_000110101

theorem g_00011011 : Tree.Good D 6883521 4196481 :=
  Tree.good_node' D 6883521 4196481 17 7014593 4327553 (by decide) (by decide) (by decide) (by decide) g_000110110 g_000110111

theorem g_0001101 : Tree.Good D 6881473 4194433 :=
  Tree.good_node' D 6881473 4194433 11 6883521 4196481 (by decide) (by decide) (by decide) (by decide) g_00011010 g_00011011

theorem g_000110 : Tree.Good D 2687169 129 :=
  Tree.good_node' D 2687169 129 22 6881473 4194433 (by decide) (by decide) (by decide) (by decide) g_0001100 g_0001101

theorem g_00011100 : Tree.Good D 6883521 2097281 :=
  Tree.good_node' D 6883521 2097281 17 7014593 2228353 (by decide) (by decide) (by decide) (by decide) g_000111000 g_000111001

theorem g_00011101 : Tree.Good D 6883521 2099329 :=
  Tree.good_node' D 6883521 2099329 17 7014593 2230401 (by decide) (by decide) (by decide) (by decide) g_000111010 g_000111011

theorem g_0001110 : Tree.Good D 6881473 2097281 :=
  Tree.good_node' D 6881473 2097281 11 6883521 2099329 (by decide) (by decide) (by decide) (by decide) g_00011100 g_00011101

theorem g_00011110 : Tree.Good D 6883521 6291585 :=
  Tree.good_node' D 6883521 6291585 17 7014593 6422657 (by decide) (by decide) (by decide) (by decide) g_000111100 g_000111101

theorem g_00011111 : Tree.Good D 6883521 6293633 :=
  Tree.good_node' D 6883521 6293633 17 7014593 6424705 (by decide) (by decide) (by decide) (by decide) g_000111110 g_000111111

theorem g_0001111 : Tree.Good D 6881473 6291585 :=
  Tree.good_node' D 6881473 6291585 11 6883521 6293633 (by decide) (by decide) (by decide) (by decide) g_00011110 g_00011111

theorem g_000111 : Tree.Good D 2687169 2097281 :=
  Tree.good_node' D 2687169 2097281 22 6881473 6291585 (by decide) (by decide) (by decide) (by decide) g_0001110 g_0001111

theorem g_00011 : Tree.Good D 590017 129 :=
  Tree.good_node' D 590017 129 21 2687169 2097281 (by decide) (by decide) (by decide) (by decide) g_000110 g_000111

theorem g_0001 : Tree.Good D 589889 1 :=
  Tree.good_node' D 589889 1 7 590017 129 (by decide) (by decide) (by decide) (by decide) g_00010 g_00011

theorem g_000 : Tree.Good D 589888 0 :=
  Tree.good_node' D 589888 0 0 589889 1 (by decide) (by decide) (by decide) (by decide) g_0000 g_0001

theorem g_00100010 : Tree.Good D 6883521 4194368 :=
  Tree.good_node' D 6883521 4194368 17 7014593 4325440 (by decide) (by decide) (by decide) (by decide) g_001000100 g_001000101

theorem g_00100011 : Tree.Good D 6883521 4196416 :=
  Tree.good_node' D 6883521 4196416 17 7014593 4327488 (by decide) (by decide) (by decide) (by decide) g_001000110 g_001000111

theorem g_0010001 : Tree.Good D 6881473 4194368 :=
  Tree.good_node' D 6881473 4194368 11 6883521 4196416 (by decide) (by decide) (by decide) (by decide) g_00100010 g_00100011

theorem g_001000 : Tree.Good D 2687169 64 :=
  Tree.good_node' D 2687169 64 22 6881473 4194368 (by decide) (by decide) (by decide) (by decide) g_0010000 g_0010001

theorem g_00100100 : Tree.Good D 6883521 2097216 :=
  Tree.good_node' D 6883521 2097216 17 7014593 2228288 (by decide) (by decide) (by decide) (by decide) g_001001000 g_001001001

theorem g_00100101 : Tree.Good D 6883521 2099264 :=
  Tree.good_node' D 6883521 2099264 17 7014593 2230336 (by decide) (by decide) (by decide) (by decide) g_001001010 g_001001011

theorem g_0010010 : Tree.Good D 6881473 2097216 :=
  Tree.good_node' D 6881473 2097216 11 6883521 2099264 (by decide) (by decide) (by decide) (by decide) g_00100100 g_00100101

theorem g_001001 : Tree.Good D 2687169 2097216 :=
  Tree.good_node' D 2687169 2097216 22 6881473 6291520 (by decide) (by decide) (by decide) (by decide) g_0010010 g_0010011

theorem g_00100 : Tree.Good D 590017 64 :=
  Tree.good_node' D 590017 64 21 2687169 2097216 (by decide) (by decide) (by decide) (by decide) g_001000 g_001001

theorem g_00101000 : Tree.Good D 6883521 192 :=
  Tree.good_node' D 6883521 192 17 7014593 131264 (by decide) (by decide) (by decide) (by decide) g_001010000 g_001010001

theorem g_00101001 : Tree.Good D 6883521 2240 :=
  Tree.good_node' D 6883521 2240 17 7014593 133312 (by decide) (by decide) (by decide) (by decide) g_001010010 g_001010011

theorem g_0010100 : Tree.Good D 6881473 192 :=
  Tree.good_node' D 6881473 192 11 6883521 2240 (by decide) (by decide) (by decide) (by decide) g_00101000 g_00101001

theorem g_00101010 : Tree.Good D 6883521 4194496 :=
  Tree.good_node' D 6883521 4194496 17 7014593 4325568 (by decide) (by decide) (by decide) (by decide) g_001010100 g_001010101

theorem g_00101011 : Tree.Good D 6883521 4196544 :=
  Tree.good_node' D 6883521 4196544 17 7014593 4327616 (by decide) (by decide) (by decide) (by decide) g_001010110 g_001010111

theorem g_0010101 : Tree.Good D 6881473 4194496 :=
  Tree.good_node' D 6881473 4194496 11 6883521 4196544 (by decide) (by decide) (by decide) (by decide) g_00101010 g_00101011

theorem g_001010 : Tree.Good D 2687169 192 :=
  Tree.good_node' D 2687169 192 22 6881473 4194496 (by decide) (by decide) (by decide) (by decide) g_0010100 g_0010101

theorem g_00101100 : Tree.Good D 6883521 2097344 :=
  Tree.good_node' D 6883521 2097344 17 7014593 2228416 (by decide) (by decide) (by decide) (by decide) g_001011000 g_001011001

theorem g_00101101 : Tree.Good D 6883521 2099392 :=
  Tree.good_node' D 6883521 2099392 17 7014593 2230464 (by decide) (by decide) (by decide) (by decide) g_001011010 g_001011011

theorem g_0010110 : Tree.Good D 6881473 2097344 :=
  Tree.good_node' D 6881473 2097344 11 6883521 2099392 (by decide) (by decide) (by decide) (by decide) g_00101100 g_00101101

theorem g_00101110 : Tree.Good D 6883521 6291648 :=
  Tree.good_node' D 6883521 6291648 17 7014593 6422720 (by decide) (by decide) (by decide) (by decide) g_001011100 g_001011101

theorem g_00101111 : Tree.Good D 6883521 6293696 :=
  Tree.good_node' D 6883521 6293696 17 7014593 6424768 (by decide) (by decide) (by decide) (by decide) g_001011110 g_001011111

theorem g_0010111 : Tree.Good D 6881473 6291648 :=
  Tree.good_node' D 6881473 6291648 11 6883521 6293696 (by decide) (by decide) (by decide) (by decide) g_00101110 g_00101111

theorem g_001011 : Tree.Good D 2687169 2097344 :=
  Tree.good_node' D 2687169 2097344 22 6881473 6291648 (by decide) (by decide) (by decide) (by decide) g_0010110 g_0010111

theorem g_00101 : Tree.Good D 590017 192 :=
  Tree.good_node' D 590017 192 21 2687169 2097344 (by decide) (by decide) (by decide) (by decide) g_001010 g_001011

theorem g_0010 : Tree.Good D 589889 64 :=
  Tree.good_node' D 589889 64 7 590017 192 (by decide) (by decide) (by decide) (by decide) g_00100 g_00101

theorem g_001 : Tree.Good D 589888 64 :=
  Tree.good_node' D 589888 64 0 589889 65 (by decide) (by decide) (by decide) (by decide) g_0010 g_0011

theorem g_00 : Tree.Good D 589824 0 :=
  Tree.good_node' D 589824 0 6 589888 64 (by decide) (by decide) (by decide) (by decide) g_000 g_001

theorem g_01000000 : Tree.Good D 6883521 524288 :=
  Tree.good_node' D 6883521 524288 17 7014593 655360 (by decide) (by decide) (by decide) (by decide) g_010000000 g_010000001

theorem g_01000001 : Tree.Good D 6883521 526336 :=
  Tree.good_node' D 6883521 526336 17 7014593 657408 (by decide) (by decide) (by decide) (by decide) g_010000010 g_010000011

theorem g_0100000 : Tree.Good D 6881473 524288 :=
  Tree.good_node' D 6881473 524288 11 6883521 526336 (by decide) (by decide) (by decide) (by decide) g_01000000 g_01000001

theorem g_01000010 : Tree.Good D 6883521 4718592 :=
  Tree.good_node' D 6883521 4718592 17 7014593 4849664 (by decide) (by decide) (by decide) (by decide) g_010000100 g_010000101

theorem g_01000011 : Tree.Good D 6883521 4720640 :=
  Tree.good_node' D 6883521 4720640 17 7014593 4851712 (by decide) (by decide) (by decide) (by decide) g_010000110 g_010000111

theorem g_0100001 : Tree.Good D 6881473 4718592 :=
  Tree.good_node' D 6881473 4718592 11 6883521 4720640 (by decide) (by decide) (by decide) (by decide) g_01000010 g_01000011

theorem g_010000 : Tree.Good D 2687169 524288 :=
  Tree.good_node' D 2687169 524288 22 6881473 4718592 (by decide) (by decide) (by decide) (by decide) g_0100000 g_0100001

theorem g_01000100 : Tree.Good D 6883521 2621440 :=
  Tree.good_node' D 6883521 2621440 17 7014593 2752512 (by decide) (by decide) (by decide) (by decide) g_010001000 g_010001001

theorem g_01000101 : Tree.Good D 6883521 2623488 :=
  Tree.good_node' D 6883521 2623488 17 7014593 2754560 (by decide) (by decide) (by decide) (by decide) g_010001010 g_010001011

theorem g_0100010 : Tree.Good D 6881473 2621440 :=
  Tree.good_node' D 6881473 2621440 11 6883521 2623488 (by decide) (by decide) (by decide) (by decide) g_01000100 g_01000101

theorem g_01000110 : Tree.Good D 6883521 6815744 :=
  Tree.good_node' D 6883521 6815744 17 7014593 6946816 (by decide) (by decide) (by decide) (by decide) g_010001100 g_010001101

theorem g_01000111 : Tree.Good D 6883521 6817792 :=
  Tree.good_node' D 6883521 6817792 17 7014593 6948864 (by decide) (by decide) (by decide) (by decide) g_010001110 g_010001111

theorem g_0100011 : Tree.Good D 6881473 6815744 :=
  Tree.good_node' D 6881473 6815744 11 6883521 6817792 (by decide) (by decide) (by decide) (by decide) g_01000110 g_01000111

theorem g_010001 : Tree.Good D 2687169 2621440 :=
  Tree.good_node' D 2687169 2621440 22 6881473 6815744 (by decide) (by decide) (by decide) (by decide) g_0100010 g_0100011

theorem g_01000 : Tree.Good D 590017 524288 :=
  Tree.good_node' D 590017 524288 21 2687169 2621440 (by decide) (by decide) (by decide) (by decide) g_010000 g_010001

theorem g_01001010 : Tree.Good D 6883521 4718720 :=
  Tree.good_node' D 6883521 4718720 17 7014593 4849792 (by decide) (by decide) (by decide) (by decide) g_010010100 g_010010101

theorem g_01001011 : Tree.Good D 6883521 4720768 :=
  Tree.good_node' D 6883521 4720768 17 7014593 4851840 (by decide) (by decide) (by decide) (by decide) g_010010110 g_010010111

theorem g_0100101 : Tree.Good D 6881473 4718720 :=
  Tree.good_node' D 6881473 4718720 11 6883521 4720768 (by decide) (by decide) (by decide) (by decide) g_01001010 g_01001011

theorem g_010010 : Tree.Good D 2687169 524416 :=
  Tree.good_node' D 2687169 524416 22 6881473 4718720 (by decide) (by decide) (by decide) (by decide) g_0100100 g_0100101

theorem g_01001100 : Tree.Good D 6883521 2621568 :=
  Tree.good_node' D 6883521 2621568 17 7014593 2752640 (by decide) (by decide) (by decide) (by decide) g_010011000 g_010011001

theorem g_01001101 : Tree.Good D 6883521 2623616 :=
  Tree.good_node' D 6883521 2623616 17 7014593 2754688 (by decide) (by decide) (by decide) (by decide) g_010011010 g_010011011

theorem g_0100110 : Tree.Good D 6881473 2621568 :=
  Tree.good_node' D 6881473 2621568 11 6883521 2623616 (by decide) (by decide) (by decide) (by decide) g_01001100 g_01001101

theorem g_010011 : Tree.Good D 2687169 2621568 :=
  Tree.good_node' D 2687169 2621568 22 6881473 6815872 (by decide) (by decide) (by decide) (by decide) g_0100110 g_0100111

theorem g_01001 : Tree.Good D 590017 524416 :=
  Tree.good_node' D 590017 524416 21 2687169 2621568 (by decide) (by decide) (by decide) (by decide) g_010010 g_010011

theorem g_0100 : Tree.Good D 589889 524288 :=
  Tree.good_node' D 589889 524288 7 590017 524416 (by decide) (by decide) (by decide) (by decide) g_01000 g_01001

theorem g_01010000 : Tree.Good D 6883521 524289 :=
  Tree.good_node' D 6883521 524289 17 7014593 655361 (by decide) (by decide) (by decide) (by decide) g_010100000 g_010100001

theorem g_01010001 : Tree.Good D 6883521 526337 :=
  Tree.good_node' D 6883521 526337 17 7014593 657409 (by decide) (by decide) (by decide) (by decide) g_010100010 g_010100011

theorem g_0101000 : Tree.Good D 6881473 524289 :=
  Tree.good_node' D 6881473 524289 11 6883521 526337 (by decide) (by decide) (by decide) (by decide) g_01010000 g_01010001

theorem g_01010010 : Tree.Good D 6883521 4718593 :=
  Tree.good_node' D 6883521 4718593 17 7014593 4849665 (by decide) (by decide) (by decide) (by decide) g_010100100 g_010100101

theorem g_01010011 : Tree.Good D 6883521 4720641 :=
  Tree.good_node' D 6883521 4720641 17 7014593 4851713 (by decide) (by decide) (by decide) (by decide) g_010100110 g_010100111

theorem g_0101001 : Tree.Good D 6881473 4718593 :=
  Tree.good_node' D 6881473 4718593 11 6883521 4720641 (by decide) (by decide) (by decide) (by decide) g_01010010 g_01010011

theorem g_010100 : Tree.Good D 2687169 524289 :=
  Tree.good_node' D 2687169 524289 22 6881473 4718593 (by decide) (by decide) (by decide) (by decide) g_0101000 g_0101001

theorem g_01010100 : Tree.Good D 6883521 2621441 :=
  Tree.good_node' D 6883521 2621441 17 7014593 2752513 (by decide) (by decide) (by decide) (by decide) g_010101000 g_010101001

theorem g_01010101 : Tree.Good D 6883521 2623489 :=
  Tree.good_node' D 6883521 2623489 17 7014593 2754561 (by decide) (by decide) (by decide) (by decide) g_010101010 g_010101011

theorem g_0101010 : Tree.Good D 6881473 2621441 :=
  Tree.good_node' D 6881473 2621441 11 6883521 2623489 (by decide) (by decide) (by decide) (by decide) g_01010100 g_01010101

theorem g_01010110 : Tree.Good D 6883521 6815745 :=
  Tree.good_node' D 6883521 6815745 17 7014593 6946817 (by decide) (by decide) (by decide) (by decide) g_010101100 g_010101101

theorem g_01010111 : Tree.Good D 6883521 6817793 :=
  Tree.good_node' D 6883521 6817793 17 7014593 6948865 (by decide) (by decide) (by decide) (by decide) g_010101110 g_010101111

theorem g_0101011 : Tree.Good D 6881473 6815745 :=
  Tree.good_node' D 6881473 6815745 11 6883521 6817793 (by decide) (by decide) (by decide) (by decide) g_01010110 g_01010111

theorem g_010101 : Tree.Good D 2687169 2621441 :=
  Tree.good_node' D 2687169 2621441 22 6881473 6815745 (by decide) (by decide) (by decide) (by decide) g_0101010 g_0101011

theorem g_01010 : Tree.Good D 590017 524289 :=
  Tree.good_node' D 590017 524289 21 2687169 2621441 (by decide) (by decide) (by decide) (by decide) g_010100 g_010101

theorem g_01011010 : Tree.Good D 6883521 4718721 :=
  Tree.good_node' D 6883521 4718721 17 7014593 4849793 (by decide) (by decide) (by decide) (by decide) g_010110100 g_010110101

theorem g_01011011 : Tree.Good D 6883521 4720769 :=
  Tree.good_node' D 6883521 4720769 17 7014593 4851841 (by decide) (by decide) (by decide) (by decide) g_010110110 g_010110111

theorem g_0101101 : Tree.Good D 6881473 4718721 :=
  Tree.good_node' D 6881473 4718721 11 6883521 4720769 (by decide) (by decide) (by decide) (by decide) g_01011010 g_01011011

theorem g_010110 : Tree.Good D 2687169 524417 :=
  Tree.good_node' D 2687169 524417 22 6881473 4718721 (by decide) (by decide) (by decide) (by decide) g_0101100 g_0101101

theorem g_01011100 : Tree.Good D 6883521 2621569 :=
  Tree.good_node' D 6883521 2621569 17 7014593 2752641 (by decide) (by decide) (by decide) (by decide) g_010111000 g_010111001

theorem g_01011101 : Tree.Good D 6883521 2623617 :=
  Tree.good_node' D 6883521 2623617 17 7014593 2754689 (by decide) (by decide) (by decide) (by decide) g_010111010 g_010111011

theorem g_0101110 : Tree.Good D 6881473 2621569 :=
  Tree.good_node' D 6881473 2621569 11 6883521 2623617 (by decide) (by decide) (by decide) (by decide) g_01011100 g_01011101

theorem g_010111 : Tree.Good D 2687169 2621569 :=
  Tree.good_node' D 2687169 2621569 22 6881473 6815873 (by decide) (by decide) (by decide) (by decide) g_0101110 g_0101111

theorem g_01011 : Tree.Good D 590017 524417 :=
  Tree.good_node' D 590017 524417 21 2687169 2621569 (by decide) (by decide) (by decide) (by decide) g_010110 g_010111

theorem g_0101 : Tree.Good D 589889 524289 :=
  Tree.good_node' D 589889 524289 7 590017 524417 (by decide) (by decide) (by decide) (by decide) g_01010 g_01011

theorem g_010 : Tree.Good D 589888 524288 :=
  Tree.good_node' D 589888 524288 0 589889 524289 (by decide) (by decide) (by decide) (by decide) g_0100 g_0101

theorem g_01100000 : Tree.Good D 6883521 524352 :=
  Tree.good_node' D 6883521 524352 17 7014593 655424 (by decide) (by decide) (by decide) (by decide) g_011000000 g_011000001

theorem g_01100001 : Tree.Good D 6883521 526400 :=
  Tree.good_node' D 6883521 526400 17 7014593 657472 (by decide) (by decide) (by decide) (by decide) g_011000010 g_011000011

theorem g_0110000 : Tree.Good D 6881473 524352 :=
  Tree.good_node' D 6881473 524352 11 6883521 526400 (by decide) (by decide) (by decide) (by decide) g_01100000 g_01100001

theorem g_01100010 : Tree.Good D 6883521 4718656 :=
  Tree.good_node' D 6883521 4718656 17 7014593 4849728 (by decide) (by decide) (by decide) (by decide) g_011000100 g_011000101

theorem g_01100011 : Tree.Good D 6883521 4720704 :=
  Tree.good_node' D 6883521 4720704 17 7014593 4851776 (by decide) (by decide) (by decide) (by decide) g_011000110 g_011000111

theorem g_0110001 : Tree.Good D 6881473 4718656 :=
  Tree.good_node' D 6881473 4718656 11 6883521 4720704 (by decide) (by decide) (by decide) (by decide) g_01100010 g_01100011

theorem g_011000 : Tree.Good D 2687169 524352 :=
  Tree.good_node' D 2687169 524352 22 6881473 4718656 (by decide) (by decide) (by decide) (by decide) g_0110000 g_0110001

theorem g_01100100 : Tree.Good D 6883521 2621504 :=
  Tree.good_node' D 6883521 2621504 17 7014593 2752576 (by decide) (by decide) (by decide) (by decide) g_011001000 g_011001001

theorem g_01100101 : Tree.Good D 6883521 2623552 :=
  Tree.good_node' D 6883521 2623552 17 7014593 2754624 (by decide) (by decide) (by decide) (by decide) g_011001010 g_011001011

theorem g_0110010 : Tree.Good D 6881473 2621504 :=
  Tree.good_node' D 6881473 2621504 11 6883521 2623552 (by decide) (by decide) (by decide) (by decide) g_01100100 g_01100101

theorem g_01100110 : Tree.Good D 6883521 6815808 :=
  Tree.good_node' D 6883521 6815808 17 7014593 6946880 (by decide) (by decide) (by decide) (by decide) g_011001100 g_011001101

theorem g_01100111 : Tree.Good D 6883521 6817856 :=
  Tree.good_node' D 6883521 6817856 17 7014593 6948928 (by decide) (by decide) (by decide) (by decide) g_011001110 g_011001111

theorem g_0110011 : Tree.Good D 6881473 6815808 :=
  Tree.good_node' D 6881473 6815808 11 6883521 6817856 (by decide) (by decide) (by decide) (by decide) g_01100110 g_01100111

theorem g_011001 : Tree.Good D 2687169 2621504 :=
  Tree.good_node' D 2687169 2621504 22 6881473 6815808 (by decide) (by decide) (by decide) (by decide) g_0110010 g_0110011

theorem g_01100 : Tree.Good D 590017 524352 :=
  Tree.good_node' D 590017 524352 21 2687169 2621504 (by decide) (by decide) (by decide) (by decide) g_011000 g_011001

theorem g_01101010 : Tree.Good D 6883521 4718784 :=
  Tree.good_node' D 6883521 4718784 17 7014593 4849856 (by decide) (by decide) (by decide) (by decide) g_011010100 g_011010101

theorem g_01101011 : Tree.Good D 6883521 4720832 :=
  Tree.good_node' D 6883521 4720832 17 7014593 4851904 (by decide) (by decide) (by decide) (by decide) g_011010110 g_011010111

theorem g_0110101 : Tree.Good D 6881473 4718784 :=
  Tree.good_node' D 6881473 4718784 11 6883521 4720832 (by decide) (by decide) (by decide) (by decide) g_01101010 g_01101011

theorem g_011010 : Tree.Good D 2687169 524480 :=
  Tree.good_node' D 2687169 524480 22 6881473 4718784 (by decide) (by decide) (by decide) (by decide) g_0110100 g_0110101

theorem g_01101100 : Tree.Good D 6883521 2621632 :=
  Tree.good_node' D 6883521 2621632 17 7014593 2752704 (by decide) (by decide) (by decide) (by decide) g_011011000 g_011011001

theorem g_01101101 : Tree.Good D 6883521 2623680 :=
  Tree.good_node' D 6883521 2623680 17 7014593 2754752 (by decide) (by decide) (by decide) (by decide) g_011011010 g_011011011

theorem g_0110110 : Tree.Good D 6881473 2621632 :=
  Tree.good_node' D 6881473 2621632 11 6883521 2623680 (by decide) (by decide) (by decide) (by decide) g_01101100 g_01101101

theorem g_011011 : Tree.Good D 2687169 2621632 :=
  Tree.good_node' D 2687169 2621632 22 6881473 6815936 (by decide) (by decide) (by decide) (by decide) g_0110110 g_0110111

theorem g_01101 : Tree.Good D 590017 524480 :=
  Tree.good_node' D 590017 524480 21 2687169 2621632 (by decide) (by decide) (by decide) (by decide) g_011010 g_011011

theorem g_0110 : Tree.Good D 589889 524352 :=
  Tree.good_node' D 589889 524352 7 590017 524480 (by decide) (by decide) (by decide) (by decide) g_01100 g_01101

theorem g_01110000 : Tree.Good D 6883521 524353 :=
  Tree.good_node' D 6883521 524353 17 7014593 655425 (by decide) (by decide) (by decide) (by decide) g_011100000 g_011100001

theorem g_01110001 : Tree.Good D 6883521 526401 :=
  Tree.good_node' D 6883521 526401 17 7014593 657473 (by decide) (by decide) (by decide) (by decide) g_011100010 g_011100011

theorem g_0111000 : Tree.Good D 6881473 524353 :=
  Tree.good_node' D 6881473 524353 11 6883521 526401 (by decide) (by decide) (by decide) (by decide) g_01110000 g_01110001

theorem g_01110010 : Tree.Good D 6883521 4718657 :=
  Tree.good_node' D 6883521 4718657 17 7014593 4849729 (by decide) (by decide) (by decide) (by decide) g_011100100 g_011100101

theorem g_01110011 : Tree.Good D 6883521 4720705 :=
  Tree.good_node' D 6883521 4720705 17 7014593 4851777 (by decide) (by decide) (by decide) (by decide) g_011100110 g_011100111

theorem g_0111001 : Tree.Good D 6881473 4718657 :=
  Tree.good_node' D 6881473 4718657 11 6883521 4720705 (by decide) (by decide) (by decide) (by decide) g_01110010 g_01110011

theorem g_011100 : Tree.Good D 2687169 524353 :=
  Tree.good_node' D 2687169 524353 22 6881473 4718657 (by decide) (by decide) (by decide) (by decide) g_0111000 g_0111001

theorem g_01110100 : Tree.Good D 6883521 2621505 :=
  Tree.good_node' D 6883521 2621505 17 7014593 2752577 (by decide) (by decide) (by decide) (by decide) g_011101000 g_011101001

theorem g_01110101 : Tree.Good D 6883521 2623553 :=
  Tree.good_node' D 6883521 2623553 17 7014593 2754625 (by decide) (by decide) (by decide) (by decide) g_011101010 g_011101011

theorem g_0111010 : Tree.Good D 6881473 2621505 :=
  Tree.good_node' D 6881473 2621505 11 6883521 2623553 (by decide) (by decide) (by decide) (by decide) g_01110100 g_01110101

theorem g_01110110 : Tree.Good D 6883521 6815809 :=
  Tree.good_node' D 6883521 6815809 17 7014593 6946881 (by decide) (by decide) (by decide) (by decide) g_011101100 g_011101101

theorem g_01110111 : Tree.Good D 6883521 6817857 :=
  Tree.good_node' D 6883521 6817857 17 7014593 6948929 (by decide) (by decide) (by decide) (by decide) g_011101110 g_011101111

theorem g_0111011 : Tree.Good D 6881473 6815809 :=
  Tree.good_node' D 6881473 6815809 11 6883521 6817857 (by decide) (by decide) (by decide) (by decide) g_01110110 g_01110111

theorem g_011101 : Tree.Good D 2687169 2621505 :=
  Tree.good_node' D 2687169 2621505 22 6881473 6815809 (by decide) (by decide) (by decide) (by decide) g_0111010 g_0111011

theorem g_01110 : Tree.Good D 590017 524353 :=
  Tree.good_node' D 590017 524353 21 2687169 2621505 (by decide) (by decide) (by decide) (by decide) g_011100 g_011101

theorem g_01111010 : Tree.Good D 6883521 4718785 :=
  Tree.good_node' D 6883521 4718785 17 7014593 4849857 (by decide) (by decide) (by decide) (by decide) g_011110100 g_011110101

theorem g_01111011 : Tree.Good D 6883521 4720833 :=
  Tree.good_node' D 6883521 4720833 17 7014593 4851905 (by decide) (by decide) (by decide) (by decide) g_011110110 g_011110111

theorem g_0111101 : Tree.Good D 6881473 4718785 :=
  Tree.good_node' D 6881473 4718785 11 6883521 4720833 (by decide) (by decide) (by decide) (by decide) g_01111010 g_01111011

theorem g_011110 : Tree.Good D 2687169 524481 :=
  Tree.good_node' D 2687169 524481 22 6881473 4718785 (by decide) (by decide) (by decide) (by decide) g_0111100 g_0111101

theorem g_01111100 : Tree.Good D 6883521 2621633 :=
  Tree.good_node' D 6883521 2621633 17 7014593 2752705 (by decide) (by decide) (by decide) (by decide) g_011111000 g_011111001

theorem g_01111101 : Tree.Good D 6883521 2623681 :=
  Tree.good_node' D 6883521 2623681 17 7014593 2754753 (by decide) (by decide) (by decide) (by decide) g_011111010 g_011111011

theorem g_0111110 : Tree.Good D 6881473 2621633 :=
  Tree.good_node' D 6881473 2621633 11 6883521 2623681 (by decide) (by decide) (by decide) (by decide) g_01111100 g_01111101

theorem g_011111 : Tree.Good D 2687169 2621633 :=
  Tree.good_node' D 2687169 2621633 22 6881473 6815937 (by decide) (by decide) (by decide) (by decide) g_0111110 g_0111111

theorem g_01111 : Tree.Good D 590017 524481 :=
  Tree.good_node' D 590017 524481 21 2687169 2621633 (by decide) (by decide) (by decide) (by decide) g_011110 g_011111

theorem g_0111 : Tree.Good D 589889 524353 :=
  Tree.good_node' D 589889 524353 7 590017 524481 (by decide) (by decide) (by decide) (by decide) g_01110 g_01111

theorem g_011 : Tree.Good D 589888 524352 :=
  Tree.good_node' D 589888 524352 0 589889 524353 (by decide) (by decide) (by decide) (by decide) g_0110 g_0111

theorem g_01 : Tree.Good D 589824 524288 :=
  Tree.good_node' D 589824 524288 6 589888 524352 (by decide) (by decide) (by decide) (by decide) g_010 g_011

theorem g_0 : Tree.Good D 65536 0 :=
  Tree.good_node' D 65536 0 19 589824 524288 (by decide) (by decide) (by decide) (by decide) g_00 g_01

theorem g_10000000 : Tree.Good D 6883521 65536 :=
  Tree.good_node' D 6883521 65536 17 7014593 196608 (by decide) (by decide) (by decide) (by decide) g_100000000 g_100000001

theorem g_10000001 : Tree.Good D 6883521 67584 :=
  Tree.good_node' D 6883521 67584 17 7014593 198656 (by decide) (by decide) (by decide) (by decide) g_100000010 g_100000011

theorem g_1000000 : Tree.Good D 6881473 65536 :=
  Tree.good_node' D 6881473 65536 11 6883521 67584 (by decide) (by decide) (by decide) (by decide) g_10000000 g_10000001

theorem g_10000010 : Tree.Good D 6883521 4259840 :=
  Tree.good_node' D 6883521 4259840 17 7014593 4390912 (by decide) (by decide) (by decide) (by decide) g_100000100 g_100000101

theorem g_10000011 : Tree.Good D 6883521 4261888 :=
  Tree.good_node' D 6883521 4261888 17 7014593 4392960 (by decide) (by decide) (by decide) (by decide) g_100000110 g_100000111

theorem g_1000001 : Tree.Good D 6881473 4259840 :=
  Tree.good_node' D 6881473 4259840 11 6883521 4261888 (by decide) (by decide) (by decide) (by decide) g_10000010 g_10000011

theorem g_100000 : Tree.Good D 2687169 65536 :=
  Tree.good_node' D 2687169 65536 22 6881473 4259840 (by decide) (by decide) (by decide) (by decide) g_1000000 g_1000001

theorem g_10000100 : Tree.Good D 6883521 2162688 :=
  Tree.good_node' D 6883521 2162688 17 7014593 2293760 (by decide) (by decide) (by decide) (by decide) g_100001000 g_100001001

theorem g_10000101 : Tree.Good D 6883521 2164736 :=
  Tree.good_node' D 6883521 2164736 17 7014593 2295808 (by decide) (by decide) (by decide) (by decide) g_100001010 g_100001011

theorem g_1000010 : Tree.Good D 6881473 2162688 :=
  Tree.good_node' D 6881473 2162688 11 6883521 2164736 (by decide) (by decide) (by decide) (by decide) g_10000100 g_10000101

theorem g_10000110 : Tree.Good D 6883521 6356992 :=
  Tree.good_node' D 6883521 6356992 17 7014593 6488064 (by decide) (by decide) (by decide) (by decide) g_100001100 g_100001101

theorem g_10000111 : Tree.Good D 6883521 6359040 :=
  Tree.good_node' D 6883521 6359040 17 7014593 6490112 (by decide) (by decide) (by decide) (by decide) g_100001110 g_100001111

theorem g_1000011 : Tree.Good D 6881473 6356992 :=
  Tree.good_node' D 6881473 6356992 11 6883521 6359040 (by decide) (by decide) (by decide) (by decide) g_10000110 g_10000111

theorem g_100001 : Tree.Good D 2687169 2162688 :=
  Tree.good_node' D 2687169 2162688 22 6881473 6356992 (by decide) (by decide) (by decide) (by decide) g_1000010 g_1000011

theorem g_10000 : Tree.Good D 590017 65536 :=
  Tree.good_node' D 590017 65536 21 2687169 2162688 (by decide) (by decide) (by decide) (by decide) g_100000 g_100001

theorem g_10001000 : Tree.Good D 6883521 65664 :=
  Tree.good_node' D 6883521 65664 17 7014593 196736 (by decide) (by decide) (by decide) (by decide) g_100010000 g_100010001

theorem g_10001001 : Tree.Good D 6883521 67712 :=
  Tree.good_node' D 6883521 67712 17 7014593 198784 (by decide) (by decide) (by decide) (by decide) g_100010010 g_100010011

theorem g_1000100 : Tree.Good D 6881473 65664 :=
  Tree.good_node' D 6881473 65664 11 6883521 67712 (by decide) (by decide) (by decide) (by decide) g_10001000 g_10001001

theorem g_10001010 : Tree.Good D 6883521 4259968 :=
  Tree.good_node' D 6883521 4259968 17 7014593 4391040 (by decide) (by decide) (by decide) (by decide) g_100010100 g_100010101

theorem g_10001011 : Tree.Good D 6883521 4262016 :=
  Tree.good_node' D 6883521 4262016 17 7014593 4393088 (by decide) (by decide) (by decide) (by decide) g_100010110 g_100010111

theorem g_1000101 : Tree.Good D 6881473 4259968 :=
  Tree.good_node' D 6881473 4259968 11 6883521 4262016 (by decide) (by decide) (by decide) (by decide) g_10001010 g_10001011

theorem g_100010 : Tree.Good D 2687169 65664 :=
  Tree.good_node' D 2687169 65664 22 6881473 4259968 (by decide) (by decide) (by decide) (by decide) g_1000100 g_1000101

theorem g_10001100 : Tree.Good D 6883521 2162816 :=
  Tree.good_node' D 6883521 2162816 17 7014593 2293888 (by decide) (by decide) (by decide) (by decide) g_100011000 g_100011001

theorem g_10001101 : Tree.Good D 6883521 2164864 :=
  Tree.good_node' D 6883521 2164864 17 7014593 2295936 (by decide) (by decide) (by decide) (by decide) g_100011010 g_100011011

theorem g_1000110 : Tree.Good D 6881473 2162816 :=
  Tree.good_node' D 6881473 2162816 11 6883521 2164864 (by decide) (by decide) (by decide) (by decide) g_10001100 g_10001101

theorem g_10001110 : Tree.Good D 6883521 6357120 :=
  Tree.good_node' D 6883521 6357120 17 7014593 6488192 (by decide) (by decide) (by decide) (by decide) g_100011100 g_100011101

theorem g_10001111 : Tree.Good D 6883521 6359168 :=
  Tree.good_node' D 6883521 6359168 17 7014593 6490240 (by decide) (by decide) (by decide) (by decide) g_100011110 g_100011111

theorem g_1000111 : Tree.Good D 6881473 6357120 :=
  Tree.good_node' D 6881473 6357120 11 6883521 6359168 (by decide) (by decide) (by decide) (by decide) g_10001110 g_10001111

theorem g_100011 : Tree.Good D 2687169 2162816 :=
  Tree.good_node' D 2687169 2162816 22 6881473 6357120 (by decide) (by decide) (by decide) (by decide) g_1000110 g_1000111

theorem g_10001 : Tree.Good D 590017 65664 :=
  Tree.good_node' D 590017 65664 21 2687169 2162816 (by decide) (by decide) (by decide) (by decide) g_100010 g_100011

theorem g_1000 : Tree.Good D 589889 65536 :=
  Tree.good_node' D 589889 65536 7 590017 65664 (by decide) (by decide) (by decide) (by decide) g_10000 g_10001

theorem g_10010000 : Tree.Good D 6883521 65537 :=
  Tree.good_node' D 6883521 65537 17 7014593 196609 (by decide) (by decide) (by decide) (by decide) g_100100000 g_100100001

theorem g_10010001 : Tree.Good D 6883521 67585 :=
  Tree.good_node' D 6883521 67585 17 7014593 198657 (by decide) (by decide) (by decide) (by decide) g_100100010 g_100100011

theorem g_1001000 : Tree.Good D 6881473 65537 :=
  Tree.good_node' D 6881473 65537 11 6883521 67585 (by decide) (by decide) (by decide) (by decide) g_10010000 g_10010001

theorem g_10010010 : Tree.Good D 6883521 4259841 :=
  Tree.good_node' D 6883521 4259841 17 7014593 4390913 (by decide) (by decide) (by decide) (by decide) g_100100100 g_100100101

theorem g_10010011 : Tree.Good D 6883521 4261889 :=
  Tree.good_node' D 6883521 4261889 17 7014593 4392961 (by decide) (by decide) (by decide) (by decide) g_100100110 g_100100111

theorem g_1001001 : Tree.Good D 6881473 4259841 :=
  Tree.good_node' D 6881473 4259841 11 6883521 4261889 (by decide) (by decide) (by decide) (by decide) g_10010010 g_10010011

theorem g_100100 : Tree.Good D 2687169 65537 :=
  Tree.good_node' D 2687169 65537 22 6881473 4259841 (by decide) (by decide) (by decide) (by decide) g_1001000 g_1001001

theorem g_10010100 : Tree.Good D 6883521 2162689 :=
  Tree.good_node' D 6883521 2162689 17 7014593 2293761 (by decide) (by decide) (by decide) (by decide) g_100101000 g_100101001

theorem g_10010101 : Tree.Good D 6883521 2164737 :=
  Tree.good_node' D 6883521 2164737 17 7014593 2295809 (by decide) (by decide) (by decide) (by decide) g_100101010 g_100101011

theorem g_1001010 : Tree.Good D 6881473 2162689 :=
  Tree.good_node' D 6881473 2162689 11 6883521 2164737 (by decide) (by decide) (by decide) (by decide) g_10010100 g_10010101

theorem g_10010110 : Tree.Good D 6883521 6356993 :=
  Tree.good_node' D 6883521 6356993 17 7014593 6488065 (by decide) (by decide) (by decide) (by decide) g_100101100 g_100101101

theorem g_10010111 : Tree.Good D 6883521 6359041 :=
  Tree.good_node' D 6883521 6359041 17 7014593 6490113 (by decide) (by decide) (by decide) (by decide) g_100101110 g_100101111

theorem g_1001011 : Tree.Good D 6881473 6356993 :=
  Tree.good_node' D 6881473 6356993 11 6883521 6359041 (by decide) (by decide) (by decide) (by decide) g_10010110 g_10010111

theorem g_100101 : Tree.Good D 2687169 2162689 :=
  Tree.good_node' D 2687169 2162689 22 6881473 6356993 (by decide) (by decide) (by decide) (by decide) g_1001010 g_1001011

theorem g_10010 : Tree.Good D 590017 65537 :=
  Tree.good_node' D 590017 65537 21 2687169 2162689 (by decide) (by decide) (by decide) (by decide) g_100100 g_100101

theorem g_10011000 : Tree.Good D 6883521 65665 :=
  Tree.good_node' D 6883521 65665 17 7014593 196737 (by decide) (by decide) (by decide) (by decide) g_100110000 g_100110001

theorem g_10011001 : Tree.Good D 6883521 67713 :=
  Tree.good_node' D 6883521 67713 17 7014593 198785 (by decide) (by decide) (by decide) (by decide) g_100110010 g_100110011

theorem g_1001100 : Tree.Good D 6881473 65665 :=
  Tree.good_node' D 6881473 65665 11 6883521 67713 (by decide) (by decide) (by decide) (by decide) g_10011000 g_10011001

theorem g_10011010 : Tree.Good D 6883521 4259969 :=
  Tree.good_node' D 6883521 4259969 17 7014593 4391041 (by decide) (by decide) (by decide) (by decide) g_100110100 g_100110101

theorem g_10011011 : Tree.Good D 6883521 4262017 :=
  Tree.good_node' D 6883521 4262017 17 7014593 4393089 (by decide) (by decide) (by decide) (by decide) g_100110110 g_100110111

theorem g_1001101 : Tree.Good D 6881473 4259969 :=
  Tree.good_node' D 6881473 4259969 11 6883521 4262017 (by decide) (by decide) (by decide) (by decide) g_10011010 g_10011011

theorem g_100110 : Tree.Good D 2687169 65665 :=
  Tree.good_node' D 2687169 65665 22 6881473 4259969 (by decide) (by decide) (by decide) (by decide) g_1001100 g_1001101

theorem g_10011100 : Tree.Good D 6883521 2162817 :=
  Tree.good_node' D 6883521 2162817 17 7014593 2293889 (by decide) (by decide) (by decide) (by decide) g_100111000 g_100111001

theorem g_10011101 : Tree.Good D 6883521 2164865 :=
  Tree.good_node' D 6883521 2164865 17 7014593 2295937 (by decide) (by decide) (by decide) (by decide) g_100111010 g_100111011

theorem g_1001110 : Tree.Good D 6881473 2162817 :=
  Tree.good_node' D 6881473 2162817 11 6883521 2164865 (by decide) (by decide) (by decide) (by decide) g_10011100 g_10011101

theorem g_10011110 : Tree.Good D 6883521 6357121 :=
  Tree.good_node' D 6883521 6357121 17 7014593 6488193 (by decide) (by decide) (by decide) (by decide) g_100111100 g_100111101

theorem g_10011111 : Tree.Good D 6883521 6359169 :=
  Tree.good_node' D 6883521 6359169 17 7014593 6490241 (by decide) (by decide) (by decide) (by decide) g_100111110 g_100111111

theorem g_1001111 : Tree.Good D 6881473 6357121 :=
  Tree.good_node' D 6881473 6357121 11 6883521 6359169 (by decide) (by decide) (by decide) (by decide) g_10011110 g_10011111

theorem g_100111 : Tree.Good D 2687169 2162817 :=
  Tree.good_node' D 2687169 2162817 22 6881473 6357121 (by decide) (by decide) (by decide) (by decide) g_1001110 g_1001111

theorem g_10011 : Tree.Good D 590017 65665 :=
  Tree.good_node' D 590017 65665 21 2687169 2162817 (by decide) (by decide) (by decide) (by decide) g_100110 g_100111

theorem g_1001 : Tree.Good D 589889 65537 :=
  Tree.good_node' D 589889 65537 7 590017 65665 (by decide) (by decide) (by decide) (by decide) g_10010 g_10011

theorem g_100 : Tree.Good D 589888 65536 :=
  Tree.good_node' D 589888 65536 0 589889 65537 (by decide) (by decide) (by decide) (by decide) g_1000 g_1001

theorem g_10100000 : Tree.Good D 6883521 65600 :=
  Tree.good_node' D 6883521 65600 17 7014593 196672 (by decide) (by decide) (by decide) (by decide) g_101000000 g_101000001

theorem g_10100001 : Tree.Good D 6883521 67648 :=
  Tree.good_node' D 6883521 67648 17 7014593 198720 (by decide) (by decide) (by decide) (by decide) g_101000010 g_101000011

theorem g_1010000 : Tree.Good D 6881473 65600 :=
  Tree.good_node' D 6881473 65600 11 6883521 67648 (by decide) (by decide) (by decide) (by decide) g_10100000 g_10100001

theorem g_10100010 : Tree.Good D 6883521 4259904 :=
  Tree.good_node' D 6883521 4259904 17 7014593 4390976 (by decide) (by decide) (by decide) (by decide) g_101000100 g_101000101

theorem g_10100011 : Tree.Good D 6883521 4261952 :=
  Tree.good_node' D 6883521 4261952 17 7014593 4393024 (by decide) (by decide) (by decide) (by decide) g_101000110 g_101000111

theorem g_1010001 : Tree.Good D 6881473 4259904 :=
  Tree.good_node' D 6881473 4259904 11 6883521 4261952 (by decide) (by decide) (by decide) (by decide) g_10100010 g_10100011

theorem g_101000 : Tree.Good D 2687169 65600 :=
  Tree.good_node' D 2687169 65600 22 6881473 4259904 (by decide) (by decide) (by decide) (by decide) g_1010000 g_1010001

theorem g_10100100 : Tree.Good D 6883521 2162752 :=
  Tree.good_node' D 6883521 2162752 17 7014593 2293824 (by decide) (by decide) (by decide) (by decide) g_101001000 g_101001001

theorem g_10100101 : Tree.Good D 6883521 2164800 :=
  Tree.good_node' D 6883521 2164800 17 7014593 2295872 (by decide) (by decide) (by decide) (by decide) g_101001010 g_101001011

theorem g_1010010 : Tree.Good D 6881473 2162752 :=
  Tree.good_node' D 6881473 2162752 11 6883521 2164800 (by decide) (by decide) (by decide) (by decide) g_10100100 g_10100101

theorem g_10100110 : Tree.Good D 6883521 6357056 :=
  Tree.good_node' D 6883521 6357056 17 7014593 6488128 (by decide) (by decide) (by decide) (by decide) g_101001100 g_101001101

theorem g_10100111 : Tree.Good D 6883521 6359104 :=
  Tree.good_node' D 6883521 6359104 17 7014593 6490176 (by decide) (by decide) (by decide) (by decide) g_101001110 g_101001111

theorem g_1010011 : Tree.Good D 6881473 6357056 :=
  Tree.good_node' D 6881473 6357056 11 6883521 6359104 (by decide) (by decide) (by decide) (by decide) g_10100110 g_10100111

theorem g_101001 : Tree.Good D 2687169 2162752 :=
  Tree.good_node' D 2687169 2162752 22 6881473 6357056 (by decide) (by decide) (by decide) (by decide) g_1010010 g_1010011

theorem g_10100 : Tree.Good D 590017 65600 :=
  Tree.good_node' D 590017 65600 21 2687169 2162752 (by decide) (by decide) (by decide) (by decide) g_101000 g_101001

theorem g_10101000 : Tree.Good D 6883521 65728 :=
  Tree.good_node' D 6883521 65728 17 7014593 196800 (by decide) (by decide) (by decide) (by decide) g_101010000 g_101010001

theorem g_10101001 : Tree.Good D 6883521 67776 :=
  Tree.good_node' D 6883521 67776 17 7014593 198848 (by decide) (by decide) (by decide) (by decide) g_101010010 g_101010011

theorem g_1010100 : Tree.Good D 6881473 65728 :=
  Tree.good_node' D 6881473 65728 11 6883521 67776 (by decide) (by decide) (by decide) (by decide) g_10101000 g_10101001

theorem g_10101010 : Tree.Good D 6883521 4260032 :=
  Tree.good_node' D 6883521 4260032 17 7014593 4391104 (by decide) (by decide) (by decide) (by decide) g_101010100 g_101010101

theorem g_10101011 : Tree.Good D 6883521 4262080 :=
  Tree.good_node' D 6883521 4262080 17 7014593 4393152 (by decide) (by decide) (by decide) (by decide) g_101010110 g_101010111

theorem g_1010101 : Tree.Good D 6881473 4260032 :=
  Tree.good_node' D 6881473 4260032 11 6883521 4262080 (by decide) (by decide) (by decide) (by decide) g_10101010 g_10101011

theorem g_101010 : Tree.Good D 2687169 65728 :=
  Tree.good_node' D 2687169 65728 22 6881473 4260032 (by decide) (by decide) (by decide) (by decide) g_1010100 g_1010101

theorem g_10101100 : Tree.Good D 6883521 2162880 :=
  Tree.good_node' D 6883521 2162880 17 7014593 2293952 (by decide) (by decide) (by decide) (by decide) g_101011000 g_101011001

theorem g_10101101 : Tree.Good D 6883521 2164928 :=
  Tree.good_node' D 6883521 2164928 17 7014593 2296000 (by decide) (by decide) (by decide) (by decide) g_101011010 g_101011011

theorem g_1010110 : Tree.Good D 6881473 2162880 :=
  Tree.good_node' D 6881473 2162880 11 6883521 2164928 (by decide) (by decide) (by decide) (by decide) g_10101100 g_10101101

theorem g_10101110 : Tree.Good D 6883521 6357184 :=
  Tree.good_node' D 6883521 6357184 17 7014593 6488256 (by decide) (by decide) (by decide) (by decide) g_101011100 g_101011101

theorem g_10101111 : Tree.Good D 6883521 6359232 :=
  Tree.good_node' D 6883521 6359232 17 7014593 6490304 (by decide) (by decide) (by decide) (by decide) g_101011110 g_101011111

theorem g_1010111 : Tree.Good D 6881473 6357184 :=
  Tree.good_node' D 6881473 6357184 11 6883521 6359232 (by decide) (by decide) (by decide) (by decide) g_10101110 g_10101111

theorem g_101011 : Tree.Good D 2687169 2162880 :=
  Tree.good_node' D 2687169 2162880 22 6881473 6357184 (by decide) (by decide) (by decide) (by decide) g_1010110 g_1010111

theorem g_10101 : Tree.Good D 590017 65728 :=
  Tree.good_node' D 590017 65728 21 2687169 2162880 (by decide) (by decide) (by decide) (by decide) g_101010 g_101011

theorem g_1010 : Tree.Good D 589889 65600 :=
  Tree.good_node' D 589889 65600 7 590017 65728 (by decide) (by decide) (by decide) (by decide) g_10100 g_10101

theorem g_10110000 : Tree.Good D 6883521 65601 :=
  Tree.good_node' D 6883521 65601 17 7014593 196673 (by decide) (by decide) (by decide) (by decide) g_101100000 g_101100001

theorem g_10110001 : Tree.Good D 6883521 67649 :=
  Tree.good_node' D 6883521 67649 17 7014593 198721 (by decide) (by decide) (by decide) (by decide) g_101100010 g_101100011

theorem g_1011000 : Tree.Good D 6881473 65601 :=
  Tree.good_node' D 6881473 65601 11 6883521 67649 (by decide) (by decide) (by decide) (by decide) g_10110000 g_10110001

theorem g_10110010 : Tree.Good D 6883521 4259905 :=
  Tree.good_node' D 6883521 4259905 17 7014593 4390977 (by decide) (by decide) (by decide) (by decide) g_101100100 g_101100101

theorem g_10110011 : Tree.Good D 6883521 4261953 :=
  Tree.good_node' D 6883521 4261953 17 7014593 4393025 (by decide) (by decide) (by decide) (by decide) g_101100110 g_101100111

theorem g_1011001 : Tree.Good D 6881473 4259905 :=
  Tree.good_node' D 6881473 4259905 11 6883521 4261953 (by decide) (by decide) (by decide) (by decide) g_10110010 g_10110011

theorem g_101100 : Tree.Good D 2687169 65601 :=
  Tree.good_node' D 2687169 65601 22 6881473 4259905 (by decide) (by decide) (by decide) (by decide) g_1011000 g_1011001

theorem g_10110100 : Tree.Good D 6883521 2162753 :=
  Tree.good_node' D 6883521 2162753 17 7014593 2293825 (by decide) (by decide) (by decide) (by decide) g_101101000 g_101101001

theorem g_10110101 : Tree.Good D 6883521 2164801 :=
  Tree.good_node' D 6883521 2164801 17 7014593 2295873 (by decide) (by decide) (by decide) (by decide) g_101101010 g_101101011

theorem g_1011010 : Tree.Good D 6881473 2162753 :=
  Tree.good_node' D 6881473 2162753 11 6883521 2164801 (by decide) (by decide) (by decide) (by decide) g_10110100 g_10110101

theorem g_10110110 : Tree.Good D 6883521 6357057 :=
  Tree.good_node' D 6883521 6357057 17 7014593 6488129 (by decide) (by decide) (by decide) (by decide) g_101101100 g_101101101

theorem g_10110111 : Tree.Good D 6883521 6359105 :=
  Tree.good_node' D 6883521 6359105 17 7014593 6490177 (by decide) (by decide) (by decide) (by decide) g_101101110 g_101101111

theorem g_1011011 : Tree.Good D 6881473 6357057 :=
  Tree.good_node' D 6881473 6357057 11 6883521 6359105 (by decide) (by decide) (by decide) (by decide) g_10110110 g_10110111

theorem g_101101 : Tree.Good D 2687169 2162753 :=
  Tree.good_node' D 2687169 2162753 22 6881473 6357057 (by decide) (by decide) (by decide) (by decide) g_1011010 g_1011011

theorem g_10110 : Tree.Good D 590017 65601 :=
  Tree.good_node' D 590017 65601 21 2687169 2162753 (by decide) (by decide) (by decide) (by decide) g_101100 g_101101

theorem g_10111000 : Tree.Good D 6883521 65729 :=
  Tree.good_node' D 6883521 65729 17 7014593 196801 (by decide) (by decide) (by decide) (by decide) g_101110000 g_101110001

theorem g_10111001 : Tree.Good D 6883521 67777 :=
  Tree.good_node' D 6883521 67777 17 7014593 198849 (by decide) (by decide) (by decide) (by decide) g_101110010 g_101110011

theorem g_1011100 : Tree.Good D 6881473 65729 :=
  Tree.good_node' D 6881473 65729 11 6883521 67777 (by decide) (by decide) (by decide) (by decide) g_10111000 g_10111001

theorem g_10111010 : Tree.Good D 6883521 4260033 :=
  Tree.good_node' D 6883521 4260033 17 7014593 4391105 (by decide) (by decide) (by decide) (by decide) g_101110100 g_101110101

theorem g_10111011 : Tree.Good D 6883521 4262081 :=
  Tree.good_node' D 6883521 4262081 17 7014593 4393153 (by decide) (by decide) (by decide) (by decide) g_101110110 g_101110111

theorem g_1011101 : Tree.Good D 6881473 4260033 :=
  Tree.good_node' D 6881473 4260033 11 6883521 4262081 (by decide) (by decide) (by decide) (by decide) g_10111010 g_10111011

theorem g_101110 : Tree.Good D 2687169 65729 :=
  Tree.good_node' D 2687169 65729 22 6881473 4260033 (by decide) (by decide) (by decide) (by decide) g_1011100 g_1011101

theorem g_10111100 : Tree.Good D 6883521 2162881 :=
  Tree.good_node' D 6883521 2162881 17 7014593 2293953 (by decide) (by decide) (by decide) (by decide) g_101111000 g_101111001

theorem g_10111101 : Tree.Good D 6883521 2164929 :=
  Tree.good_node' D 6883521 2164929 17 7014593 2296001 (by decide) (by decide) (by decide) (by decide) g_101111010 g_101111011

theorem g_1011110 : Tree.Good D 6881473 2162881 :=
  Tree.good_node' D 6881473 2162881 11 6883521 2164929 (by decide) (by decide) (by decide) (by decide) g_10111100 g_10111101

theorem g_10111110 : Tree.Good D 6883521 6357185 :=
  Tree.good_node' D 6883521 6357185 17 7014593 6488257 (by decide) (by decide) (by decide) (by decide) g_101111100 g_101111101

theorem g_10111111 : Tree.Good D 6883521 6359233 :=
  Tree.good_node' D 6883521 6359233 17 7014593 6490305 (by decide) (by decide) (by decide) (by decide) g_101111110 g_101111111

theorem g_1011111 : Tree.Good D 6881473 6357185 :=
  Tree.good_node' D 6881473 6357185 11 6883521 6359233 (by decide) (by decide) (by decide) (by decide) g_10111110 g_10111111

theorem g_101111 : Tree.Good D 2687169 2162881 :=
  Tree.good_node' D 2687169 2162881 22 6881473 6357185 (by decide) (by decide) (by decide) (by decide) g_1011110 g_1011111

theorem g_10111 : Tree.Good D 590017 65729 :=
  Tree.good_node' D 590017 65729 21 2687169 2162881 (by decide) (by decide) (by decide) (by decide) g_101110 g_101111

theorem g_1011 : Tree.Good D 589889 65601 :=
  Tree.good_node' D 589889 65601 7 590017 65729 (by decide) (by decide) (by decide) (by decide) g_10110 g_10111

theorem g_101 : Tree.Good D 589888 65600 :=
  Tree.good_node' D 589888 65600 0 589889 65601 (by decide) (by decide) (by decide) (by decide) g_1010 g_1011

theorem g_10 : Tree.Good D 589824 65536 :=
  Tree.good_node' D 589824 65536 6 589888 65600 (by decide) (by decide) (by decide) (by decide) g_100 g_101

theorem g_11000010 : Tree.Good D 6883521 4784128 :=
  Tree.good_node' D 6883521 4784128 17 7014593 4915200 (by decide) (by decide) (by decide) (by decide) g_110000100 g_110000101

theorem g_11000011 : Tree.Good D 6883521 4786176 :=
  Tree.good_node' D 6883521 4786176 17 7014593 4917248 (by decide) (by decide) (by decide) (by decide) g_110000110 g_110000111

theorem g_1100001 : Tree.Good D 6881473 4784128 :=
  Tree.good_node' D 6881473 4784128 11 6883521 4786176 (by decide) (by decide) (by decide) (by decide) g_11000010 g_11000011

theorem g_110000 : Tree.Good D 2687169 589824 :=
  Tree.good_node' D 2687169 589824 22 6881473 4784128 (by decide) (by decide) (by decide) (by decide) g_1100000 g_1100001

theorem g_11000100 : Tree.Good D 6883521 2686976 :=
  Tree.good_node' D 6883521 2686976 17 7014593 2818048 (by decide) (by decide) (by decide) (by decide) g_110001000 g_110001001

theorem g_11000101 : Tree.Good D 6883521 2689024 :=
  Tree.good_node' D 6883521 2689024 17 7014593 2820096 (by decide) (by decide) (by decide) (by decide) g_110001010 g_110001011

theorem g_1100010 : Tree.Good D 6881473 2686976 :=
  Tree.good_node' D 6881473 2686976 11 6883521 2689024 (by decide) (by decide) (by decide) (by decide) g_11000100 g_11000101

theorem g_110001 : Tree.Good D 2687169 2686976 :=
  Tree.good_node' D 2687169 2686976 22 6881473 6881280 (by decide) (by decide) (by decide) (by decide) g_1100010 g_1100011

theorem g_11000 : Tree.Good D 590017 589824 :=
  Tree.good_node' D 590017 589824 21 2687169 2686976 (by decide) (by decide) (by decide) (by decide) g_110000 g_110001

theorem g_11001000 : Tree.Good D 6883521 589952 :=
  Tree.good_node' D 6883521 589952 17 7014593 721024 (by decide) (by decide) (by decide) (by decide) g_110010000 g_110010001

theorem g_11001001 : Tree.Good D 6883521 592000 :=
  Tree.good_node' D 6883521 592000 17 7014593 723072 (by decide) (by decide) (by decide) (by decide) g_110010010 g_110010011

theorem g_1100100 : Tree.Good D 6881473 589952 :=
  Tree.good_node' D 6881473 589952 11 6883521 592000 (by decide) (by decide) (by decide) (by decide) g_11001000 g_11001001

theorem g_11001010 : Tree.Good D 6883521 4784256 :=
  Tree.good_node' D 6883521 4784256 17 7014593 4915328 (by decide) (by decide) (by decide) (by decide) g_110010100 g_110010101

theorem g_11001011 : Tree.Good D 6883521 4786304 :=
  Tree.good_node' D 6883521 4786304 17 7014593 4917376 (by decide) (by decide) (by decide) (by decide) g_110010110 g_110010111

theorem g_1100101 : Tree.Good D 6881473 4784256 :=
  Tree.good_node' D 6881473 4784256 11 6883521 4786304 (by decide) (by decide) (by decide) (by decide) g_11001010 g_11001011

theorem g_110010 : Tree.Good D 2687169 589952 :=
  Tree.good_node' D 2687169 589952 22 6881473 4784256 (by decide) (by decide) (by decide) (by decide) g_1100100 g_1100101

theorem g_11001100 : Tree.Good D 6883521 2687104 :=
  Tree.good_node' D 6883521 2687104 17 7014593 2818176 (by decide) (by decide) (by decide) (by decide) g_110011000 g_110011001

theorem g_11001101 : Tree.Good D 6883521 2689152 :=
  Tree.good_node' D 6883521 2689152 17 7014593 2820224 (by decide) (by decide) (by decide) (by decide) g_110011010 g_110011011

theorem g_1100110 : Tree.Good D 6881473 2687104 :=
  Tree.good_node' D 6881473 2687104 11 6883521 2689152 (by decide) (by decide) (by decide) (by decide) g_11001100 g_11001101

theorem g_11001110 : Tree.Good D 6883521 6881408 :=
  Tree.good_node' D 6883521 6881408 17 7014593 7012480 (by decide) (by decide) (by decide) (by decide) g_110011100 g_110011101

theorem g_11001111 : Tree.Good D 6883521 6883456 :=
  Tree.good_node' D 6883521 6883456 17 7014593 7014528 (by decide) (by decide) (by decide) (by decide) g_110011110 g_110011111

theorem g_1100111 : Tree.Good D 6881473 6881408 :=
  Tree.good_node' D 6881473 6881408 11 6883521 6883456 (by decide) (by decide) (by decide) (by decide) g_11001110 g_11001111

theorem g_110011 : Tree.Good D 2687169 2687104 :=
  Tree.good_node' D 2687169 2687104 22 6881473 6881408 (by decide) (by decide) (by decide) (by decide) g_1100110 g_1100111

theorem g_11001 : Tree.Good D 590017 589952 :=
  Tree.good_node' D 590017 589952 21 2687169 2687104 (by decide) (by decide) (by decide) (by decide) g_110010 g_110011

theorem g_1100 : Tree.Good D 589889 589824 :=
  Tree.good_node' D 589889 589824 7 590017 589952 (by decide) (by decide) (by decide) (by decide) g_11000 g_11001

theorem g_11010010 : Tree.Good D 6883521 4784129 :=
  Tree.good_node' D 6883521 4784129 17 7014593 4915201 (by decide) (by decide) (by decide) (by decide) g_110100100 g_110100101

theorem g_11010011 : Tree.Good D 6883521 4786177 :=
  Tree.good_node' D 6883521 4786177 17 7014593 4917249 (by decide) (by decide) (by decide) (by decide) g_110100110 g_110100111

theorem g_1101001 : Tree.Good D 6881473 4784129 :=
  Tree.good_node' D 6881473 4784129 11 6883521 4786177 (by decide) (by decide) (by decide) (by decide) g_11010010 g_11010011

theorem g_110100 : Tree.Good D 2687169 589825 :=
  Tree.good_node' D 2687169 589825 22 6881473 4784129 (by decide) (by decide) (by decide) (by decide) g_1101000 g_1101001

theorem g_11010100 : Tree.Good D 6883521 2686977 :=
  Tree.good_node' D 6883521 2686977 17 7014593 2818049 (by decide) (by decide) (by decide) (by decide) g_110101000 g_110101001

theorem g_11010101 : Tree.Good D 6883521 2689025 :=
  Tree.good_node' D 6883521 2689025 17 7014593 2820097 (by decide) (by decide) (by decide) (by decide) g_110101010 g_110101011

theorem g_1101010 : Tree.Good D 6881473 2686977 :=
  Tree.good_node' D 6881473 2686977 11 6883521 2689025 (by decide) (by decide) (by decide) (by decide) g_11010100 g_11010101

theorem g_110101 : Tree.Good D 2687169 2686977 :=
  Tree.good_node' D 2687169 2686977 22 6881473 6881281 (by decide) (by decide) (by decide) (by decide) g_1101010 g_1101011

theorem g_11010 : Tree.Good D 590017 589825 :=
  Tree.good_node' D 590017 589825 21 2687169 2686977 (by decide) (by decide) (by decide) (by decide) g_110100 g_110101

theorem g_11011000 : Tree.Good D 6883521 589953 :=
  Tree.good_node' D 6883521 589953 17 7014593 721025 (by decide) (by decide) (by decide) (by decide) g_110110000 g_110110001

theorem g_11011001 : Tree.Good D 6883521 592001 :=
  Tree.good_node' D 6883521 592001 17 7014593 723073 (by decide) (by decide) (by decide) (by decide) g_110110010 g_110110011

theorem g_1101100 : Tree.Good D 6881473 589953 :=
  Tree.good_node' D 6881473 589953 11 6883521 592001 (by decide) (by decide) (by decide) (by decide) g_11011000 g_11011001

theorem g_11011010 : Tree.Good D 6883521 4784257 :=
  Tree.good_node' D 6883521 4784257 17 7014593 4915329 (by decide) (by decide) (by decide) (by decide) g_110110100 g_110110101

theorem g_11011011 : Tree.Good D 6883521 4786305 :=
  Tree.good_node' D 6883521 4786305 17 7014593 4917377 (by decide) (by decide) (by decide) (by decide) g_110110110 g_110110111

theorem g_1101101 : Tree.Good D 6881473 4784257 :=
  Tree.good_node' D 6881473 4784257 11 6883521 4786305 (by decide) (by decide) (by decide) (by decide) g_11011010 g_11011011

theorem g_110110 : Tree.Good D 2687169 589953 :=
  Tree.good_node' D 2687169 589953 22 6881473 4784257 (by decide) (by decide) (by decide) (by decide) g_1101100 g_1101101

theorem g_11011100 : Tree.Good D 6883521 2687105 :=
  Tree.good_node' D 6883521 2687105 17 7014593 2818177 (by decide) (by decide) (by decide) (by decide) g_110111000 g_110111001

theorem g_11011101 : Tree.Good D 6883521 2689153 :=
  Tree.good_node' D 6883521 2689153 17 7014593 2820225 (by decide) (by decide) (by decide) (by decide) g_110111010 g_110111011

theorem g_1101110 : Tree.Good D 6881473 2687105 :=
  Tree.good_node' D 6881473 2687105 11 6883521 2689153 (by decide) (by decide) (by decide) (by decide) g_11011100 g_11011101

theorem g_11011110 : Tree.Good D 6883521 6881409 :=
  Tree.good_node' D 6883521 6881409 17 7014593 7012481 (by decide) (by decide) (by decide) (by decide) g_110111100 g_110111101

theorem g_11011111 : Tree.Good D 6883521 6883457 :=
  Tree.good_node' D 6883521 6883457 17 7014593 7014529 (by decide) (by decide) (by decide) (by decide) g_110111110 g_110111111

theorem g_1101111 : Tree.Good D 6881473 6881409 :=
  Tree.good_node' D 6881473 6881409 11 6883521 6883457 (by decide) (by decide) (by decide) (by decide) g_11011110 g_11011111

theorem g_110111 : Tree.Good D 2687169 2687105 :=
  Tree.good_node' D 2687169 2687105 22 6881473 6881409 (by decide) (by decide) (by decide) (by decide) g_1101110 g_1101111

theorem g_11011 : Tree.Good D 590017 589953 :=
  Tree.good_node' D 590017 589953 21 2687169 2687105 (by decide) (by decide) (by decide) (by decide) g_110110 g_110111

theorem g_1101 : Tree.Good D 589889 589825 :=
  Tree.good_node' D 589889 589825 7 590017 589953 (by decide) (by decide) (by decide) (by decide) g_11010 g_11011

theorem g_110 : Tree.Good D 589888 589824 :=
  Tree.good_node' D 589888 589824 0 589889 589825 (by decide) (by decide) (by decide) (by decide) g_1100 g_1101

theorem g_11100010 : Tree.Good D 6883521 4784192 :=
  Tree.good_node' D 6883521 4784192 17 7014593 4915264 (by decide) (by decide) (by decide) (by decide) g_111000100 g_111000101

theorem g_11100011 : Tree.Good D 6883521 4786240 :=
  Tree.good_node' D 6883521 4786240 17 7014593 4917312 (by decide) (by decide) (by decide) (by decide) g_111000110 g_111000111

theorem g_1110001 : Tree.Good D 6881473 4784192 :=
  Tree.good_node' D 6881473 4784192 11 6883521 4786240 (by decide) (by decide) (by decide) (by decide) g_11100010 g_11100011

theorem g_111000 : Tree.Good D 2687169 589888 :=
  Tree.good_node' D 2687169 589888 22 6881473 4784192 (by decide) (by decide) (by decide) (by decide) g_1110000 g_1110001

theorem g_11100100 : Tree.Good D 6883521 2687040 :=
  Tree.good_node' D 6883521 2687040 17 7014593 2818112 (by decide) (by decide) (by decide) (by decide) g_111001000 g_111001001

theorem g_11100101 : Tree.Good D 6883521 2689088 :=
  Tree.good_node' D 6883521 2689088 17 7014593 2820160 (by decide) (by decide) (by decide) (by decide) g_111001010 g_111001011

theorem g_1110010 : Tree.Good D 6881473 2687040 :=
  Tree.good_node' D 6881473 2687040 11 6883521 2689088 (by decide) (by decide) (by decide) (by decide) g_11100100 g_11100101

theorem g_111001 : Tree.Good D 2687169 2687040 :=
  Tree.good_node' D 2687169 2687040 22 6881473 6881344 (by decide) (by decide) (by decide) (by decide) g_1110010 g_1110011

theorem g_11100 : Tree.Good D 590017 589888 :=
  Tree.good_node' D 590017 589888 21 2687169 2687040 (by decide) (by decide) (by decide) (by decide) g_111000 g_111001

theorem g_11101000 : Tree.Good D 6883521 590016 :=
  Tree.good_node' D 6883521 590016 17 7014593 721088 (by decide) (by decide) (by decide) (by decide) g_111010000 g_111010001

theorem g_11101001 : Tree.Good D 6883521 592064 :=
  Tree.good_node' D 6883521 592064 17 7014593 723136 (by decide) (by decide) (by decide) (by decide) g_111010010 g_111010011

theorem g_1110100 : Tree.Good D 6881473 590016 :=
  Tree.good_node' D 6881473 590016 11 6883521 592064 (by decide) (by decide) (by decide) (by decide) g_11101000 g_11101001

theorem g_11101010 : Tree.Good D 6883521 4784320 :=
  Tree.good_node' D 6883521 4784320 17 7014593 4915392 (by decide) (by decide) (by decide) (by decide) g_111010100 g_111010101

theorem g_11101011 : Tree.Good D 6883521 4786368 :=
  Tree.good_node' D 6883521 4786368 17 7014593 4917440 (by decide) (by decide) (by decide) (by decide) g_111010110 g_111010111

theorem g_1110101 : Tree.Good D 6881473 4784320 :=
  Tree.good_node' D 6881473 4784320 11 6883521 4786368 (by decide) (by decide) (by decide) (by decide) g_11101010 g_11101011

theorem g_111010 : Tree.Good D 2687169 590016 :=
  Tree.good_node' D 2687169 590016 22 6881473 4784320 (by decide) (by decide) (by decide) (by decide) g_1110100 g_1110101

theorem g_11101100 : Tree.Good D 6883521 2687168 :=
  Tree.good_node' D 6883521 2687168 17 7014593 2818240 (by decide) (by decide) (by decide) (by decide) g_111011000 g_111011001

theorem g_11101101 : Tree.Good D 6883521 2689216 :=
  Tree.good_node' D 6883521 2689216 17 7014593 2820288 (by decide) (by decide) (by decide) (by decide) g_111011010 g_111011011

theorem g_1110110 : Tree.Good D 6881473 2687168 :=
  Tree.good_node' D 6881473 2687168 11 6883521 2689216 (by decide) (by decide) (by decide) (by decide) g_11101100 g_11101101

theorem g_11101110 : Tree.Good D 6883521 6881472 :=
  Tree.good_node' D 6883521 6881472 17 7014593 7012544 (by decide) (by decide) (by decide) (by decide) g_111011100 g_111011101

theorem g_11101111 : Tree.Good D 6883521 6883520 :=
  Tree.good_node' D 6883521 6883520 17 7014593 7014592 (by decide) (by decide) (by decide) (by decide) g_111011110 g_111011111

theorem g_1110111 : Tree.Good D 6881473 6881472 :=
  Tree.good_node' D 6881473 6881472 11 6883521 6883520 (by decide) (by decide) (by decide) (by decide) g_11101110 g_11101111

theorem g_111011 : Tree.Good D 2687169 2687168 :=
  Tree.good_node' D 2687169 2687168 22 6881473 6881472 (by decide) (by decide) (by decide) (by decide) g_1110110 g_1110111

theorem g_11101 : Tree.Good D 590017 590016 :=
  Tree.good_node' D 590017 590016 21 2687169 2687168 (by decide) (by decide) (by decide) (by decide) g_111010 g_111011

theorem g_1110 : Tree.Good D 589889 589888 :=
  Tree.good_node' D 589889 589888 7 590017 590016 (by decide) (by decide) (by decide) (by decide) g_11100 g_11101

theorem g_11110010 : Tree.Good D 6883521 4784193 :=
  Tree.good_node' D 6883521 4784193 17 7014593 4915265 (by decide) (by decide) (by decide) (by decide) g_111100100 g_111100101

theorem g_11110011 : Tree.Good D 6883521 4786241 :=
  Tree.good_node' D 6883521 4786241 17 7014593 4917313 (by decide) (by decide) (by decide) (by decide) g_111100110 g_111100111

theorem g_1111001 : Tree.Good D 6881473 4784193 :=
  Tree.good_node' D 6881473 4784193 11 6883521 4786241 (by decide) (by decide) (by decide) (by decide) g_11110010 g_11110011

theorem g_111100 : Tree.Good D 2687169 589889 :=
  Tree.good_node' D 2687169 589889 22 6881473 4784193 (by decide) (by decide) (by decide) (by decide) g_1111000 g_1111001

theorem g_11110100 : Tree.Good D 6883521 2687041 :=
  Tree.good_node' D 6883521 2687041 17 7014593 2818113 (by decide) (by decide) (by decide) (by decide) g_111101000 g_111101001

theorem g_11110101 : Tree.Good D 6883521 2689089 :=
  Tree.good_node' D 6883521 2689089 17 7014593 2820161 (by decide) (by decide) (by decide) (by decide) g_111101010 g_111101011

theorem g_1111010 : Tree.Good D 6881473 2687041 :=
  Tree.good_node' D 6881473 2687041 11 6883521 2689089 (by decide) (by decide) (by decide) (by decide) g_11110100 g_11110101

theorem g_111101 : Tree.Good D 2687169 2687041 :=
  Tree.good_node' D 2687169 2687041 22 6881473 6881345 (by decide) (by decide) (by decide) (by decide) g_1111010 g_1111011

theorem g_11110 : Tree.Good D 590017 589889 :=
  Tree.good_node' D 590017 589889 21 2687169 2687041 (by decide) (by decide) (by decide) (by decide) g_111100 g_111101

theorem g_11111000 : Tree.Good D 6883521 590017 :=
  Tree.good_node' D 6883521 590017 17 7014593 721089 (by decide) (by decide) (by decide) (by decide) g_111110000 g_111110001

theorem g_11111001 : Tree.Good D 6883521 592065 :=
  Tree.good_node' D 6883521 592065 17 7014593 723137 (by decide) (by decide) (by decide) (by decide) g_111110010 g_111110011

theorem g_1111100 : Tree.Good D 6881473 590017 :=
  Tree.good_node' D 6881473 590017 11 6883521 592065 (by decide) (by decide) (by decide) (by decide) g_11111000 g_11111001

theorem g_11111010 : Tree.Good D 6883521 4784321 :=
  Tree.good_node' D 6883521 4784321 17 7014593 4915393 (by decide) (by decide) (by decide) (by decide) g_111110100 g_111110101

theorem g_11111011 : Tree.Good D 6883521 4786369 :=
  Tree.good_node' D 6883521 4786369 17 7014593 4917441 (by decide) (by decide) (by decide) (by decide) g_111110110 g_111110111

theorem g_1111101 : Tree.Good D 6881473 4784321 :=
  Tree.good_node' D 6881473 4784321 11 6883521 4786369 (by decide) (by decide) (by decide) (by decide) g_11111010 g_11111011

theorem g_111110 : Tree.Good D 2687169 590017 :=
  Tree.good_node' D 2687169 590017 22 6881473 4784321 (by decide) (by decide) (by decide) (by decide) g_1111100 g_1111101

theorem g_11111100 : Tree.Good D 6883521 2687169 :=
  Tree.good_node' D 6883521 2687169 17 7014593 2818241 (by decide) (by decide) (by decide) (by decide) g_111111000 g_111111001

theorem g_11111101 : Tree.Good D 6883521 2689217 :=
  Tree.good_node' D 6883521 2689217 17 7014593 2820289 (by decide) (by decide) (by decide) (by decide) g_111111010 g_111111011

theorem g_1111110 : Tree.Good D 6881473 2687169 :=
  Tree.good_node' D 6881473 2687169 11 6883521 2689217 (by decide) (by decide) (by decide) (by decide) g_11111100 g_11111101

theorem g_11111110 : Tree.Good D 6883521 6881473 :=
  Tree.good_node' D 6883521 6881473 17 7014593 7012545 (by decide) (by decide) (by decide) (by decide) g_111111100 g_111111101

theorem g_11111111 : Tree.Good D 6883521 6883521 :=
  Tree.good_node' D 6883521 6883521 17 7014593 7014593 (by decide) (by decide) (by decide) (by decide) g_111111110 g_111111111

theorem g_1111111 : Tree.Good D 6881473 6881473 :=
  Tree.good_node' D 6881473 6881473 11 6883521 6883521 (by decide) (by decide) (by decide) (by decide) g_11111110 g_11111111

theorem g_111111 : Tree.Good D 2687169 2687169 :=
  Tree.good_node' D 2687169 2687169 22 6881473 6881473 (by decide) (by decide) (by decide) (by decide) g_1111110 g_1111111

theorem g_11111 : Tree.Good D 590017 590017 :=
  Tree.good_node' D 590017 590017 21 2687169 2687169 (by decide) (by decide) (by decide) (by decide) g_111110 g_111111

theorem g_1111 : Tree.Good D 589889 589889 :=
  Tree.good_node' D 589889 589889 7 590017 590017 (by decide) (by decide) (by decide) (by decide) g_11110 g_11111

theorem g_111 : Tree.Good D 589888 589888 :=
  Tree.good_node' D 589888 589888 0 589889 589889 (by decide) (by decide) (by decide) (by decide) g_1110 g_1111

theorem g_11 : Tree.Good D 589824 589824 :=
  Tree.good_node' D 589824 589824 6 589888 589888 (by decide) (by decide) (by decide) (by decide) g_110 g_111

theorem g_1 : Tree.Good D 65536 65536 :=
  Tree.good_node' D 65536 65536 19 589824 589824 (by decide) (by decide) (by decide) (by decide) g_10 g_11

theorem g_root : Tree.Good D 0 0 :=
  Tree.good_node' D 0 0 16 65536 65536 (by decide) (by decide) (by decide) (by decide) g_0 g_1

theorem dist_lt (x y : Fin 23) : G.dist x y < 4 := by
  rw [dist_eq]; exact D_lt x y

theorem not_isMResolving (W : Finset (Fin 23)) (hW : W ≠ Finset.univ) : ¬ IsMResolving G W := by
  obtain ⟨u, v, huv, h⟩ := g_root W (fun w hw => by simp at hw) hW
  exact not_isMResolving_of_counts G W u v huv 4 dist_lt (fun d _ => by simpa only [dist_eq] using h d)

theorem univ_counts : ∀ u v : Fin 23, u ≠ v → ∃ d, d < 4 ∧
    ((Finset.univ : Finset (Fin 23)).filter (fun w => D u w = d)).card ≠
    ((Finset.univ : Finset (Fin 23)).filter (fun w => D v w = d)).card := by
  decide +kernel

theorem isMResolving_univ : IsMResolving G Finset.univ := by
  apply isMResolving_of_counts
  intro u v huv
  obtain ⟨d, -, hd⟩ := univ_counts u v huv
  exact ⟨d, by simpa only [dist_eq] using hd⟩

theorem mdim_eq : mdim G = 23 := by
  apply le_antisymm
  · calc mdim G ≤ ((Finset.univ : Finset (Fin 23)).card : ℕ∞) :=
          iInf₂_le (f := fun (W : Finset (Fin 23)) (_ : IsMResolving G W) => (W.card : ℕ∞))
            Finset.univ isMResolving_univ
      _ = 23 := by simp
  · refine le_iInf₂ (fun W hW => ?_)
    by_cases h : W = Finset.univ
    · subst h; simp
    · exact absurd hW (not_isMResolving W h)

end MultisetDim.Graph23
