module

public import MultisetDim.Tree24Part0
public import MultisetDim.Tree24Part1
public import MultisetDim.Tree24Part2
public import MultisetDim.Tree24Part3
public import MultisetDim.Counting

@[expose] public section

/-!
# No proper subset of `V(G)` is m-resolving, so `mdim G = 24`

The decision-tree certificate (`MultisetDim.Tree`): the subtrees below depth 9 are checked in
`Tree24Part*`; here they are glued with `Tree.good_node`.
-/

set_option linter.unusedSectionVars false

namespace MultisetDim.Graph24

theorem g_00100010 : Tree.Good D 15276160 8388736 :=
  Tree.good_node' D 15276160 8388736 10 15277184 8389760 (by decide) (by decide) (by decide) (by decide) g_001000100 g_001000101

theorem g_00100011 : Tree.Good D 15276160 8390784 :=
  Tree.good_node' D 15276160 8390784 10 15277184 8391808 (by decide) (by decide) (by decide) (by decide) g_001000110 g_001000111

theorem g_0010001 : Tree.Good D 15274112 8388736 :=
  Tree.good_node' D 15274112 8388736 11 15276160 8390784 (by decide) (by decide) (by decide) (by decide) g_00100010 g_00100011

theorem g_001000 : Tree.Good D 15273984 8388608 :=
  Tree.good_node' D 15273984 8388608 7 15274112 8388736 (by decide) (by decide) (by decide) (by decide) g_0010000 g_0010001

theorem g_00100110 : Tree.Good D 15276160 10485888 :=
  Tree.good_node' D 15276160 10485888 10 15277184 10486912 (by decide) (by decide) (by decide) (by decide) g_001001100 g_001001101

theorem g_00100111 : Tree.Good D 15276160 10487936 :=
  Tree.good_node' D 15276160 10487936 10 15277184 10488960 (by decide) (by decide) (by decide) (by decide) g_001001110 g_001001111

theorem g_0010011 : Tree.Good D 15274112 10485888 :=
  Tree.good_node' D 15274112 10485888 11 15276160 10487936 (by decide) (by decide) (by decide) (by decide) g_00100110 g_00100111

theorem g_001001 : Tree.Good D 15273984 10485760 :=
  Tree.good_node' D 15273984 10485760 7 15274112 10485888 (by decide) (by decide) (by decide) (by decide) g_0010010 g_0010011

theorem g_00100 : Tree.Good D 13176832 8388608 :=
  Tree.good_node' D 13176832 8388608 21 15273984 10485760 (by decide) (by decide) (by decide) (by decide) g_001000 g_001001

theorem g_00101000 : Tree.Good D 15276160 8912896 :=
  Tree.good_node' D 15276160 8912896 10 15277184 8913920 (by decide) (by decide) (by decide) (by decide) g_001010000 g_001010001

theorem g_00101001 : Tree.Good D 15276160 8914944 :=
  Tree.good_node' D 15276160 8914944 10 15277184 8915968 (by decide) (by decide) (by decide) (by decide) g_001010010 g_001010011

theorem g_0010100 : Tree.Good D 15274112 8912896 :=
  Tree.good_node' D 15274112 8912896 11 15276160 8914944 (by decide) (by decide) (by decide) (by decide) g_00101000 g_00101001

theorem g_001010 : Tree.Good D 15273984 8912896 :=
  Tree.good_node' D 15273984 8912896 7 15274112 8913024 (by decide) (by decide) (by decide) (by decide) g_0010100 g_0010101

theorem g_00101100 : Tree.Good D 15276160 11010048 :=
  Tree.good_node' D 15276160 11010048 10 15277184 11011072 (by decide) (by decide) (by decide) (by decide) g_001011000 g_001011001

theorem g_00101101 : Tree.Good D 15276160 11012096 :=
  Tree.good_node' D 15276160 11012096 10 15277184 11013120 (by decide) (by decide) (by decide) (by decide) g_001011010 g_001011011

theorem g_0010110 : Tree.Good D 15274112 11010048 :=
  Tree.good_node' D 15274112 11010048 11 15276160 11012096 (by decide) (by decide) (by decide) (by decide) g_00101100 g_00101101

theorem g_001011 : Tree.Good D 15273984 11010048 :=
  Tree.good_node' D 15273984 11010048 7 15274112 11010176 (by decide) (by decide) (by decide) (by decide) g_0010110 g_0010111

theorem g_00101 : Tree.Good D 13176832 8912896 :=
  Tree.good_node' D 13176832 8912896 21 15273984 11010048 (by decide) (by decide) (by decide) (by decide) g_001010 g_001011

theorem g_0010 : Tree.Good D 12652544 8388608 :=
  Tree.good_node' D 12652544 8388608 19 13176832 8912896 (by decide) (by decide) (by decide) (by decide) g_00100 g_00101

theorem g_00110000 : Tree.Good D 15276160 8454144 :=
  Tree.good_node' D 15276160 8454144 10 15277184 8455168 (by decide) (by decide) (by decide) (by decide) g_001100000 g_001100001

theorem g_00110001 : Tree.Good D 15276160 8456192 :=
  Tree.good_node' D 15276160 8456192 10 15277184 8457216 (by decide) (by decide) (by decide) (by decide) g_001100010 g_001100011

theorem g_0011000 : Tree.Good D 15274112 8454144 :=
  Tree.good_node' D 15274112 8454144 11 15276160 8456192 (by decide) (by decide) (by decide) (by decide) g_00110000 g_00110001

theorem g_00110010 : Tree.Good D 15276160 8454272 :=
  Tree.good_node' D 15276160 8454272 10 15277184 8455296 (by decide) (by decide) (by decide) (by decide) g_001100100 g_001100101

theorem g_00110011 : Tree.Good D 15276160 8456320 :=
  Tree.good_node' D 15276160 8456320 10 15277184 8457344 (by decide) (by decide) (by decide) (by decide) g_001100110 g_001100111

theorem g_0011001 : Tree.Good D 15274112 8454272 :=
  Tree.good_node' D 15274112 8454272 11 15276160 8456320 (by decide) (by decide) (by decide) (by decide) g_00110010 g_00110011

theorem g_001100 : Tree.Good D 15273984 8454144 :=
  Tree.good_node' D 15273984 8454144 7 15274112 8454272 (by decide) (by decide) (by decide) (by decide) g_0011000 g_0011001

theorem g_00110100 : Tree.Good D 15276160 10551296 :=
  Tree.good_node' D 15276160 10551296 10 15277184 10552320 (by decide) (by decide) (by decide) (by decide) g_001101000 g_001101001

theorem g_00110101 : Tree.Good D 15276160 10553344 :=
  Tree.good_node' D 15276160 10553344 10 15277184 10554368 (by decide) (by decide) (by decide) (by decide) g_001101010 g_001101011

theorem g_0011010 : Tree.Good D 15274112 10551296 :=
  Tree.good_node' D 15274112 10551296 11 15276160 10553344 (by decide) (by decide) (by decide) (by decide) g_00110100 g_00110101

theorem g_00110110 : Tree.Good D 15276160 10551424 :=
  Tree.good_node' D 15276160 10551424 10 15277184 10552448 (by decide) (by decide) (by decide) (by decide) g_001101100 g_001101101

theorem g_00110111 : Tree.Good D 15276160 10553472 :=
  Tree.good_node' D 15276160 10553472 10 15277184 10554496 (by decide) (by decide) (by decide) (by decide) g_001101110 g_001101111

theorem g_0011011 : Tree.Good D 15274112 10551424 :=
  Tree.good_node' D 15274112 10551424 11 15276160 10553472 (by decide) (by decide) (by decide) (by decide) g_00110110 g_00110111

theorem g_001101 : Tree.Good D 15273984 10551296 :=
  Tree.good_node' D 15273984 10551296 7 15274112 10551424 (by decide) (by decide) (by decide) (by decide) g_0011010 g_0011011

theorem g_00110 : Tree.Good D 13176832 8454144 :=
  Tree.good_node' D 13176832 8454144 21 15273984 10551296 (by decide) (by decide) (by decide) (by decide) g_001100 g_001101

theorem g_00111010 : Tree.Good D 15276160 8978560 :=
  Tree.good_node' D 15276160 8978560 10 15277184 8979584 (by decide) (by decide) (by decide) (by decide) g_001110100 g_001110101

theorem g_00111011 : Tree.Good D 15276160 8980608 :=
  Tree.good_node' D 15276160 8980608 10 15277184 8981632 (by decide) (by decide) (by decide) (by decide) g_001110110 g_001110111

theorem g_0011101 : Tree.Good D 15274112 8978560 :=
  Tree.good_node' D 15274112 8978560 11 15276160 8980608 (by decide) (by decide) (by decide) (by decide) g_00111010 g_00111011

theorem g_001110 : Tree.Good D 15273984 8978432 :=
  Tree.good_node' D 15273984 8978432 7 15274112 8978560 (by decide) (by decide) (by decide) (by decide) g_0011100 g_0011101

theorem g_00111110 : Tree.Good D 15276160 11075712 :=
  Tree.good_node' D 15276160 11075712 10 15277184 11076736 (by decide) (by decide) (by decide) (by decide) g_001111100 g_001111101

theorem g_00111111 : Tree.Good D 15276160 11077760 :=
  Tree.good_node' D 15276160 11077760 10 15277184 11078784 (by decide) (by decide) (by decide) (by decide) g_001111110 g_001111111

theorem g_0011111 : Tree.Good D 15274112 11075712 :=
  Tree.good_node' D 15274112 11075712 11 15276160 11077760 (by decide) (by decide) (by decide) (by decide) g_00111110 g_00111111

theorem g_001111 : Tree.Good D 15273984 11075584 :=
  Tree.good_node' D 15273984 11075584 7 15274112 11075712 (by decide) (by decide) (by decide) (by decide) g_0011110 g_0011111

theorem g_00111 : Tree.Good D 13176832 8978432 :=
  Tree.good_node' D 13176832 8978432 21 15273984 11075584 (by decide) (by decide) (by decide) (by decide) g_001110 g_001111

theorem g_0011 : Tree.Good D 12652544 8454144 :=
  Tree.good_node' D 12652544 8454144 19 13176832 8978432 (by decide) (by decide) (by decide) (by decide) g_00110 g_00111

theorem g_001 : Tree.Good D 12587008 8388608 :=
  Tree.good_node' D 12587008 8388608 16 12652544 8454144 (by decide) (by decide) (by decide) (by decide) g_0010 g_0011

theorem g_00 : Tree.Good D 4198400 0 :=
  Tree.good_node' D 4198400 0 23 12587008 8388608 (by decide) (by decide) (by decide) (by decide) g_000 g_001

theorem g_01000010 : Tree.Good D 15276160 4194432 :=
  Tree.good_node' D 15276160 4194432 10 15277184 4195456 (by decide) (by decide) (by decide) (by decide) g_010000100 g_010000101

theorem g_01000011 : Tree.Good D 15276160 4196480 :=
  Tree.good_node' D 15276160 4196480 10 15277184 4197504 (by decide) (by decide) (by decide) (by decide) g_010000110 g_010000111

theorem g_0100001 : Tree.Good D 15274112 4194432 :=
  Tree.good_node' D 15274112 4194432 11 15276160 4196480 (by decide) (by decide) (by decide) (by decide) g_01000010 g_01000011

theorem g_010000 : Tree.Good D 15273984 4194304 :=
  Tree.good_node' D 15273984 4194304 7 15274112 4194432 (by decide) (by decide) (by decide) (by decide) g_0100000 g_0100001

theorem g_01000110 : Tree.Good D 15276160 6291584 :=
  Tree.good_node' D 15276160 6291584 10 15277184 6292608 (by decide) (by decide) (by decide) (by decide) g_010001100 g_010001101

theorem g_01000111 : Tree.Good D 15276160 6293632 :=
  Tree.good_node' D 15276160 6293632 10 15277184 6294656 (by decide) (by decide) (by decide) (by decide) g_010001110 g_010001111

theorem g_0100011 : Tree.Good D 15274112 6291584 :=
  Tree.good_node' D 15274112 6291584 11 15276160 6293632 (by decide) (by decide) (by decide) (by decide) g_01000110 g_01000111

theorem g_010001 : Tree.Good D 15273984 6291456 :=
  Tree.good_node' D 15273984 6291456 7 15274112 6291584 (by decide) (by decide) (by decide) (by decide) g_0100010 g_0100011

theorem g_01000 : Tree.Good D 13176832 4194304 :=
  Tree.good_node' D 13176832 4194304 21 15273984 6291456 (by decide) (by decide) (by decide) (by decide) g_010000 g_010001

theorem g_01001000 : Tree.Good D 15276160 4718592 :=
  Tree.good_node' D 15276160 4718592 10 15277184 4719616 (by decide) (by decide) (by decide) (by decide) g_010010000 g_010010001

theorem g_01001001 : Tree.Good D 15276160 4720640 :=
  Tree.good_node' D 15276160 4720640 10 15277184 4721664 (by decide) (by decide) (by decide) (by decide) g_010010010 g_010010011

theorem g_0100100 : Tree.Good D 15274112 4718592 :=
  Tree.good_node' D 15274112 4718592 11 15276160 4720640 (by decide) (by decide) (by decide) (by decide) g_01001000 g_01001001

theorem g_010010 : Tree.Good D 15273984 4718592 :=
  Tree.good_node' D 15273984 4718592 7 15274112 4718720 (by decide) (by decide) (by decide) (by decide) g_0100100 g_0100101

theorem g_01001100 : Tree.Good D 15276160 6815744 :=
  Tree.good_node' D 15276160 6815744 10 15277184 6816768 (by decide) (by decide) (by decide) (by decide) g_010011000 g_010011001

theorem g_01001101 : Tree.Good D 15276160 6817792 :=
  Tree.good_node' D 15276160 6817792 10 15277184 6818816 (by decide) (by decide) (by decide) (by decide) g_010011010 g_010011011

theorem g_0100110 : Tree.Good D 15274112 6815744 :=
  Tree.good_node' D 15274112 6815744 11 15276160 6817792 (by decide) (by decide) (by decide) (by decide) g_01001100 g_01001101

theorem g_010011 : Tree.Good D 15273984 6815744 :=
  Tree.good_node' D 15273984 6815744 7 15274112 6815872 (by decide) (by decide) (by decide) (by decide) g_0100110 g_0100111

theorem g_01001 : Tree.Good D 13176832 4718592 :=
  Tree.good_node' D 13176832 4718592 21 15273984 6815744 (by decide) (by decide) (by decide) (by decide) g_010010 g_010011

theorem g_0100 : Tree.Good D 12652544 4194304 :=
  Tree.good_node' D 12652544 4194304 19 13176832 4718592 (by decide) (by decide) (by decide) (by decide) g_01000 g_01001

theorem g_01010000 : Tree.Good D 15276160 4259840 :=
  Tree.good_node' D 15276160 4259840 10 15277184 4260864 (by decide) (by decide) (by decide) (by decide) g_010100000 g_010100001

theorem g_01010001 : Tree.Good D 15276160 4261888 :=
  Tree.good_node' D 15276160 4261888 10 15277184 4262912 (by decide) (by decide) (by decide) (by decide) g_010100010 g_010100011

theorem g_0101000 : Tree.Good D 15274112 4259840 :=
  Tree.good_node' D 15274112 4259840 11 15276160 4261888 (by decide) (by decide) (by decide) (by decide) g_01010000 g_01010001

theorem g_01010010 : Tree.Good D 15276160 4259968 :=
  Tree.good_node' D 15276160 4259968 10 15277184 4260992 (by decide) (by decide) (by decide) (by decide) g_010100100 g_010100101

theorem g_01010011 : Tree.Good D 15276160 4262016 :=
  Tree.good_node' D 15276160 4262016 10 15277184 4263040 (by decide) (by decide) (by decide) (by decide) g_010100110 g_010100111

theorem g_0101001 : Tree.Good D 15274112 4259968 :=
  Tree.good_node' D 15274112 4259968 11 15276160 4262016 (by decide) (by decide) (by decide) (by decide) g_01010010 g_01010011

theorem g_010100 : Tree.Good D 15273984 4259840 :=
  Tree.good_node' D 15273984 4259840 7 15274112 4259968 (by decide) (by decide) (by decide) (by decide) g_0101000 g_0101001

theorem g_01010100 : Tree.Good D 15276160 6356992 :=
  Tree.good_node' D 15276160 6356992 10 15277184 6358016 (by decide) (by decide) (by decide) (by decide) g_010101000 g_010101001

theorem g_01010101 : Tree.Good D 15276160 6359040 :=
  Tree.good_node' D 15276160 6359040 10 15277184 6360064 (by decide) (by decide) (by decide) (by decide) g_010101010 g_010101011

theorem g_0101010 : Tree.Good D 15274112 6356992 :=
  Tree.good_node' D 15274112 6356992 11 15276160 6359040 (by decide) (by decide) (by decide) (by decide) g_01010100 g_01010101

theorem g_01010110 : Tree.Good D 15276160 6357120 :=
  Tree.good_node' D 15276160 6357120 10 15277184 6358144 (by decide) (by decide) (by decide) (by decide) g_010101100 g_010101101

theorem g_01010111 : Tree.Good D 15276160 6359168 :=
  Tree.good_node' D 15276160 6359168 10 15277184 6360192 (by decide) (by decide) (by decide) (by decide) g_010101110 g_010101111

theorem g_0101011 : Tree.Good D 15274112 6357120 :=
  Tree.good_node' D 15274112 6357120 11 15276160 6359168 (by decide) (by decide) (by decide) (by decide) g_01010110 g_01010111

theorem g_010101 : Tree.Good D 15273984 6356992 :=
  Tree.good_node' D 15273984 6356992 7 15274112 6357120 (by decide) (by decide) (by decide) (by decide) g_0101010 g_0101011

theorem g_01010 : Tree.Good D 13176832 4259840 :=
  Tree.good_node' D 13176832 4259840 21 15273984 6356992 (by decide) (by decide) (by decide) (by decide) g_010100 g_010101

theorem g_01011010 : Tree.Good D 15276160 4784256 :=
  Tree.good_node' D 15276160 4784256 10 15277184 4785280 (by decide) (by decide) (by decide) (by decide) g_010110100 g_010110101

theorem g_01011011 : Tree.Good D 15276160 4786304 :=
  Tree.good_node' D 15276160 4786304 10 15277184 4787328 (by decide) (by decide) (by decide) (by decide) g_010110110 g_010110111

theorem g_0101101 : Tree.Good D 15274112 4784256 :=
  Tree.good_node' D 15274112 4784256 11 15276160 4786304 (by decide) (by decide) (by decide) (by decide) g_01011010 g_01011011

theorem g_010110 : Tree.Good D 15273984 4784128 :=
  Tree.good_node' D 15273984 4784128 7 15274112 4784256 (by decide) (by decide) (by decide) (by decide) g_0101100 g_0101101

theorem g_01011110 : Tree.Good D 15276160 6881408 :=
  Tree.good_node' D 15276160 6881408 10 15277184 6882432 (by decide) (by decide) (by decide) (by decide) g_010111100 g_010111101

theorem g_01011111 : Tree.Good D 15276160 6883456 :=
  Tree.good_node' D 15276160 6883456 10 15277184 6884480 (by decide) (by decide) (by decide) (by decide) g_010111110 g_010111111

theorem g_0101111 : Tree.Good D 15274112 6881408 :=
  Tree.good_node' D 15274112 6881408 11 15276160 6883456 (by decide) (by decide) (by decide) (by decide) g_01011110 g_01011111

theorem g_010111 : Tree.Good D 15273984 6881280 :=
  Tree.good_node' D 15273984 6881280 7 15274112 6881408 (by decide) (by decide) (by decide) (by decide) g_0101110 g_0101111

theorem g_01011 : Tree.Good D 13176832 4784128 :=
  Tree.good_node' D 13176832 4784128 21 15273984 6881280 (by decide) (by decide) (by decide) (by decide) g_010110 g_010111

theorem g_0101 : Tree.Good D 12652544 4259840 :=
  Tree.good_node' D 12652544 4259840 19 13176832 4784128 (by decide) (by decide) (by decide) (by decide) g_01010 g_01011

theorem g_010 : Tree.Good D 12587008 4194304 :=
  Tree.good_node' D 12587008 4194304 16 12652544 4259840 (by decide) (by decide) (by decide) (by decide) g_0100 g_0101

theorem g_01 : Tree.Good D 4198400 4194304 :=
  Tree.good_node' D 4198400 4194304 23 12587008 12582912 (by decide) (by decide) (by decide) (by decide) g_010 g_011

theorem g_0 : Tree.Good D 4096 0 :=
  Tree.good_node' D 4096 0 22 4198400 4194304 (by decide) (by decide) (by decide) (by decide) g_00 g_01

theorem g_10000010 : Tree.Good D 15276160 4224 :=
  Tree.good_node' D 15276160 4224 10 15277184 5248 (by decide) (by decide) (by decide) (by decide) g_100000100 g_100000101

theorem g_10000011 : Tree.Good D 15276160 6272 :=
  Tree.good_node' D 15276160 6272 10 15277184 7296 (by decide) (by decide) (by decide) (by decide) g_100000110 g_100000111

theorem g_1000001 : Tree.Good D 15274112 4224 :=
  Tree.good_node' D 15274112 4224 11 15276160 6272 (by decide) (by decide) (by decide) (by decide) g_10000010 g_10000011

theorem g_100000 : Tree.Good D 15273984 4096 :=
  Tree.good_node' D 15273984 4096 7 15274112 4224 (by decide) (by decide) (by decide) (by decide) g_1000000 g_1000001

theorem g_10000100 : Tree.Good D 15276160 2101248 :=
  Tree.good_node' D 15276160 2101248 10 15277184 2102272 (by decide) (by decide) (by decide) (by decide) g_100001000 g_100001001

theorem g_10000101 : Tree.Good D 15276160 2103296 :=
  Tree.good_node' D 15276160 2103296 10 15277184 2104320 (by decide) (by decide) (by decide) (by decide) g_100001010 g_100001011

theorem g_1000010 : Tree.Good D 15274112 2101248 :=
  Tree.good_node' D 15274112 2101248 11 15276160 2103296 (by decide) (by decide) (by decide) (by decide) g_10000100 g_10000101

theorem g_10000110 : Tree.Good D 15276160 2101376 :=
  Tree.good_node' D 15276160 2101376 10 15277184 2102400 (by decide) (by decide) (by decide) (by decide) g_100001100 g_100001101

theorem g_10000111 : Tree.Good D 15276160 2103424 :=
  Tree.good_node' D 15276160 2103424 10 15277184 2104448 (by decide) (by decide) (by decide) (by decide) g_100001110 g_100001111

theorem g_1000011 : Tree.Good D 15274112 2101376 :=
  Tree.good_node' D 15274112 2101376 11 15276160 2103424 (by decide) (by decide) (by decide) (by decide) g_10000110 g_10000111

theorem g_100001 : Tree.Good D 15273984 2101248 :=
  Tree.good_node' D 15273984 2101248 7 15274112 2101376 (by decide) (by decide) (by decide) (by decide) g_1000010 g_1000011

theorem g_10000 : Tree.Good D 13176832 4096 :=
  Tree.good_node' D 13176832 4096 21 15273984 2101248 (by decide) (by decide) (by decide) (by decide) g_100000 g_100001

theorem g_100010 : Tree.Good D 15273984 528384 :=
  Tree.good_node' D 15273984 528384 7 15274112 528512 (by decide) (by decide) (by decide) (by decide) g_1000100 g_1000101

theorem g_10001100 : Tree.Good D 15276160 2625536 :=
  Tree.good_node' D 15276160 2625536 10 15277184 2626560 (by decide) (by decide) (by decide) (by decide) g_100011000 g_100011001

theorem g_10001101 : Tree.Good D 15276160 2627584 :=
  Tree.good_node' D 15276160 2627584 10 15277184 2628608 (by decide) (by decide) (by decide) (by decide) g_100011010 g_100011011

theorem g_1000110 : Tree.Good D 15274112 2625536 :=
  Tree.good_node' D 15274112 2625536 11 15276160 2627584 (by decide) (by decide) (by decide) (by decide) g_10001100 g_10001101

theorem g_10001110 : Tree.Good D 15276160 2625664 :=
  Tree.good_node' D 15276160 2625664 10 15277184 2626688 (by decide) (by decide) (by decide) (by decide) g_100011100 g_100011101

theorem g_10001111 : Tree.Good D 15276160 2627712 :=
  Tree.good_node' D 15276160 2627712 10 15277184 2628736 (by decide) (by decide) (by decide) (by decide) g_100011110 g_100011111

theorem g_1000111 : Tree.Good D 15274112 2625664 :=
  Tree.good_node' D 15274112 2625664 11 15276160 2627712 (by decide) (by decide) (by decide) (by decide) g_10001110 g_10001111

theorem g_100011 : Tree.Good D 15273984 2625536 :=
  Tree.good_node' D 15273984 2625536 7 15274112 2625664 (by decide) (by decide) (by decide) (by decide) g_1000110 g_1000111

theorem g_10001 : Tree.Good D 13176832 528384 :=
  Tree.good_node' D 13176832 528384 21 15273984 2625536 (by decide) (by decide) (by decide) (by decide) g_100010 g_100011

theorem g_1000 : Tree.Good D 12652544 4096 :=
  Tree.good_node' D 12652544 4096 19 13176832 528384 (by decide) (by decide) (by decide) (by decide) g_10000 g_10001

theorem g_10010000 : Tree.Good D 15276160 69632 :=
  Tree.good_node' D 15276160 69632 10 15277184 70656 (by decide) (by decide) (by decide) (by decide) g_100100000 g_100100001

theorem g_10010001 : Tree.Good D 15276160 71680 :=
  Tree.good_node' D 15276160 71680 10 15277184 72704 (by decide) (by decide) (by decide) (by decide) g_100100010 g_100100011

theorem g_1001000 : Tree.Good D 15274112 69632 :=
  Tree.good_node' D 15274112 69632 11 15276160 71680 (by decide) (by decide) (by decide) (by decide) g_10010000 g_10010001

theorem g_10010010 : Tree.Good D 15276160 69760 :=
  Tree.good_node' D 15276160 69760 10 15277184 70784 (by decide) (by decide) (by decide) (by decide) g_100100100 g_100100101

theorem g_10010011 : Tree.Good D 15276160 71808 :=
  Tree.good_node' D 15276160 71808 10 15277184 72832 (by decide) (by decide) (by decide) (by decide) g_100100110 g_100100111

theorem g_1001001 : Tree.Good D 15274112 69760 :=
  Tree.good_node' D 15274112 69760 11 15276160 71808 (by decide) (by decide) (by decide) (by decide) g_10010010 g_10010011

theorem g_100100 : Tree.Good D 15273984 69632 :=
  Tree.good_node' D 15273984 69632 7 15274112 69760 (by decide) (by decide) (by decide) (by decide) g_1001000 g_1001001

theorem g_10010100 : Tree.Good D 15276160 2166784 :=
  Tree.good_node' D 15276160 2166784 10 15277184 2167808 (by decide) (by decide) (by decide) (by decide) g_100101000 g_100101001

theorem g_10010101 : Tree.Good D 15276160 2168832 :=
  Tree.good_node' D 15276160 2168832 10 15277184 2169856 (by decide) (by decide) (by decide) (by decide) g_100101010 g_100101011

theorem g_1001010 : Tree.Good D 15274112 2166784 :=
  Tree.good_node' D 15274112 2166784 11 15276160 2168832 (by decide) (by decide) (by decide) (by decide) g_10010100 g_10010101

theorem g_10010110 : Tree.Good D 15276160 2166912 :=
  Tree.good_node' D 15276160 2166912 10 15277184 2167936 (by decide) (by decide) (by decide) (by decide) g_100101100 g_100101101

theorem g_10010111 : Tree.Good D 15276160 2168960 :=
  Tree.good_node' D 15276160 2168960 10 15277184 2169984 (by decide) (by decide) (by decide) (by decide) g_100101110 g_100101111

theorem g_1001011 : Tree.Good D 15274112 2166912 :=
  Tree.good_node' D 15274112 2166912 11 15276160 2168960 (by decide) (by decide) (by decide) (by decide) g_10010110 g_10010111

theorem g_100101 : Tree.Good D 15273984 2166784 :=
  Tree.good_node' D 15273984 2166784 7 15274112 2166912 (by decide) (by decide) (by decide) (by decide) g_1001010 g_1001011

theorem g_10010 : Tree.Good D 13176832 69632 :=
  Tree.good_node' D 13176832 69632 21 15273984 2166784 (by decide) (by decide) (by decide) (by decide) g_100100 g_100101

theorem g_10011010 : Tree.Good D 15276160 594048 :=
  Tree.good_node' D 15276160 594048 10 15277184 595072 (by decide) (by decide) (by decide) (by decide) g_100110100 g_100110101

theorem g_10011011 : Tree.Good D 15276160 596096 :=
  Tree.good_node' D 15276160 596096 10 15277184 597120 (by decide) (by decide) (by decide) (by decide) g_100110110 g_100110111

theorem g_1001101 : Tree.Good D 15274112 594048 :=
  Tree.good_node' D 15274112 594048 11 15276160 596096 (by decide) (by decide) (by decide) (by decide) g_10011010 g_10011011

theorem g_100110 : Tree.Good D 15273984 593920 :=
  Tree.good_node' D 15273984 593920 7 15274112 594048 (by decide) (by decide) (by decide) (by decide) g_1001100 g_1001101

theorem g_10011100 : Tree.Good D 15276160 2691072 :=
  Tree.good_node' D 15276160 2691072 10 15277184 2692096 (by decide) (by decide) (by decide) (by decide) g_100111000 g_100111001

theorem g_10011101 : Tree.Good D 15276160 2693120 :=
  Tree.good_node' D 15276160 2693120 10 15277184 2694144 (by decide) (by decide) (by decide) (by decide) g_100111010 g_100111011

theorem g_1001110 : Tree.Good D 15274112 2691072 :=
  Tree.good_node' D 15274112 2691072 11 15276160 2693120 (by decide) (by decide) (by decide) (by decide) g_10011100 g_10011101

theorem g_10011110 : Tree.Good D 15276160 2691200 :=
  Tree.good_node' D 15276160 2691200 10 15277184 2692224 (by decide) (by decide) (by decide) (by decide) g_100111100 g_100111101

theorem g_10011111 : Tree.Good D 15276160 2693248 :=
  Tree.good_node' D 15276160 2693248 10 15277184 2694272 (by decide) (by decide) (by decide) (by decide) g_100111110 g_100111111

theorem g_1001111 : Tree.Good D 15274112 2691200 :=
  Tree.good_node' D 15274112 2691200 11 15276160 2693248 (by decide) (by decide) (by decide) (by decide) g_10011110 g_10011111

theorem g_100111 : Tree.Good D 15273984 2691072 :=
  Tree.good_node' D 15273984 2691072 7 15274112 2691200 (by decide) (by decide) (by decide) (by decide) g_1001110 g_1001111

theorem g_10011 : Tree.Good D 13176832 593920 :=
  Tree.good_node' D 13176832 593920 21 15273984 2691072 (by decide) (by decide) (by decide) (by decide) g_100110 g_100111

theorem g_1001 : Tree.Good D 12652544 69632 :=
  Tree.good_node' D 12652544 69632 19 13176832 593920 (by decide) (by decide) (by decide) (by decide) g_10010 g_10011

theorem g_100 : Tree.Good D 12587008 4096 :=
  Tree.good_node' D 12587008 4096 16 12652544 69632 (by decide) (by decide) (by decide) (by decide) g_1000 g_1001

theorem g_10100010 : Tree.Good D 15276160 8392832 :=
  Tree.good_node' D 15276160 8392832 10 15277184 8393856 (by decide) (by decide) (by decide) (by decide) g_101000100 g_101000101

theorem g_10100011 : Tree.Good D 15276160 8394880 :=
  Tree.good_node' D 15276160 8394880 10 15277184 8395904 (by decide) (by decide) (by decide) (by decide) g_101000110 g_101000111

theorem g_1010001 : Tree.Good D 15274112 8392832 :=
  Tree.good_node' D 15274112 8392832 11 15276160 8394880 (by decide) (by decide) (by decide) (by decide) g_10100010 g_10100011

theorem g_101000 : Tree.Good D 15273984 8392704 :=
  Tree.good_node' D 15273984 8392704 7 15274112 8392832 (by decide) (by decide) (by decide) (by decide) g_1010000 g_1010001

theorem g_10100100 : Tree.Good D 15276160 10489856 :=
  Tree.good_node' D 15276160 10489856 10 15277184 10490880 (by decide) (by decide) (by decide) (by decide) g_101001000 g_101001001

theorem g_10100101 : Tree.Good D 15276160 10491904 :=
  Tree.good_node' D 15276160 10491904 10 15277184 10492928 (by decide) (by decide) (by decide) (by decide) g_101001010 g_101001011

theorem g_1010010 : Tree.Good D 15274112 10489856 :=
  Tree.good_node' D 15274112 10489856 11 15276160 10491904 (by decide) (by decide) (by decide) (by decide) g_10100100 g_10100101

theorem g_10100110 : Tree.Good D 15276160 10489984 :=
  Tree.good_node' D 15276160 10489984 10 15277184 10491008 (by decide) (by decide) (by decide) (by decide) g_101001100 g_101001101

theorem g_10100111 : Tree.Good D 15276160 10492032 :=
  Tree.good_node' D 15276160 10492032 10 15277184 10493056 (by decide) (by decide) (by decide) (by decide) g_101001110 g_101001111

theorem g_1010011 : Tree.Good D 15274112 10489984 :=
  Tree.good_node' D 15274112 10489984 11 15276160 10492032 (by decide) (by decide) (by decide) (by decide) g_10100110 g_10100111

theorem g_101001 : Tree.Good D 15273984 10489856 :=
  Tree.good_node' D 15273984 10489856 7 15274112 10489984 (by decide) (by decide) (by decide) (by decide) g_1010010 g_1010011

theorem g_10100 : Tree.Good D 13176832 8392704 :=
  Tree.good_node' D 13176832 8392704 21 15273984 10489856 (by decide) (by decide) (by decide) (by decide) g_101000 g_101001

theorem g_10101000 : Tree.Good D 15276160 8916992 :=
  Tree.good_node' D 15276160 8916992 10 15277184 8918016 (by decide) (by decide) (by decide) (by decide) g_101010000 g_101010001

theorem g_10101001 : Tree.Good D 15276160 8919040 :=
  Tree.good_node' D 15276160 8919040 10 15277184 8920064 (by decide) (by decide) (by decide) (by decide) g_101010010 g_101010011

theorem g_1010100 : Tree.Good D 15274112 8916992 :=
  Tree.good_node' D 15274112 8916992 11 15276160 8919040 (by decide) (by decide) (by decide) (by decide) g_10101000 g_10101001

theorem g_101010 : Tree.Good D 15273984 8916992 :=
  Tree.good_node' D 15273984 8916992 7 15274112 8917120 (by decide) (by decide) (by decide) (by decide) g_1010100 g_1010101

theorem g_10101110 : Tree.Good D 15276160 11014272 :=
  Tree.good_node' D 15276160 11014272 10 15277184 11015296 (by decide) (by decide) (by decide) (by decide) g_101011100 g_101011101

theorem g_10101111 : Tree.Good D 15276160 11016320 :=
  Tree.good_node' D 15276160 11016320 10 15277184 11017344 (by decide) (by decide) (by decide) (by decide) g_101011110 g_101011111

theorem g_1010111 : Tree.Good D 15274112 11014272 :=
  Tree.good_node' D 15274112 11014272 11 15276160 11016320 (by decide) (by decide) (by decide) (by decide) g_10101110 g_10101111

theorem g_101011 : Tree.Good D 15273984 11014144 :=
  Tree.good_node' D 15273984 11014144 7 15274112 11014272 (by decide) (by decide) (by decide) (by decide) g_1010110 g_1010111

theorem g_10101 : Tree.Good D 13176832 8916992 :=
  Tree.good_node' D 13176832 8916992 21 15273984 11014144 (by decide) (by decide) (by decide) (by decide) g_101010 g_101011

theorem g_1010 : Tree.Good D 12652544 8392704 :=
  Tree.good_node' D 12652544 8392704 19 13176832 8916992 (by decide) (by decide) (by decide) (by decide) g_10100 g_10101

theorem g_10110000 : Tree.Good D 15276160 8458240 :=
  Tree.good_node' D 15276160 8458240 10 15277184 8459264 (by decide) (by decide) (by decide) (by decide) g_101100000 g_101100001

theorem g_10110001 : Tree.Good D 15276160 8460288 :=
  Tree.good_node' D 15276160 8460288 10 15277184 8461312 (by decide) (by decide) (by decide) (by decide) g_101100010 g_101100011

theorem g_1011000 : Tree.Good D 15274112 8458240 :=
  Tree.good_node' D 15274112 8458240 11 15276160 8460288 (by decide) (by decide) (by decide) (by decide) g_10110000 g_10110001

theorem g_10110010 : Tree.Good D 15276160 8458368 :=
  Tree.good_node' D 15276160 8458368 10 15277184 8459392 (by decide) (by decide) (by decide) (by decide) g_101100100 g_101100101

theorem g_10110011 : Tree.Good D 15276160 8460416 :=
  Tree.good_node' D 15276160 8460416 10 15277184 8461440 (by decide) (by decide) (by decide) (by decide) g_101100110 g_101100111

theorem g_1011001 : Tree.Good D 15274112 8458368 :=
  Tree.good_node' D 15274112 8458368 11 15276160 8460416 (by decide) (by decide) (by decide) (by decide) g_10110010 g_10110011

theorem g_101100 : Tree.Good D 15273984 8458240 :=
  Tree.good_node' D 15273984 8458240 7 15274112 8458368 (by decide) (by decide) (by decide) (by decide) g_1011000 g_1011001

theorem g_10110100 : Tree.Good D 15276160 10555392 :=
  Tree.good_node' D 15276160 10555392 10 15277184 10556416 (by decide) (by decide) (by decide) (by decide) g_101101000 g_101101001

theorem g_10110101 : Tree.Good D 15276160 10557440 :=
  Tree.good_node' D 15276160 10557440 10 15277184 10558464 (by decide) (by decide) (by decide) (by decide) g_101101010 g_101101011

theorem g_1011010 : Tree.Good D 15274112 10555392 :=
  Tree.good_node' D 15274112 10555392 11 15276160 10557440 (by decide) (by decide) (by decide) (by decide) g_10110100 g_10110101

theorem g_10110110 : Tree.Good D 15276160 10555520 :=
  Tree.good_node' D 15276160 10555520 10 15277184 10556544 (by decide) (by decide) (by decide) (by decide) g_101101100 g_101101101

theorem g_10110111 : Tree.Good D 15276160 10557568 :=
  Tree.good_node' D 15276160 10557568 10 15277184 10558592 (by decide) (by decide) (by decide) (by decide) g_101101110 g_101101111

theorem g_1011011 : Tree.Good D 15274112 10555520 :=
  Tree.good_node' D 15274112 10555520 11 15276160 10557568 (by decide) (by decide) (by decide) (by decide) g_10110110 g_10110111

theorem g_101101 : Tree.Good D 15273984 10555392 :=
  Tree.good_node' D 15273984 10555392 7 15274112 10555520 (by decide) (by decide) (by decide) (by decide) g_1011010 g_1011011

theorem g_10110 : Tree.Good D 13176832 8458240 :=
  Tree.good_node' D 13176832 8458240 21 15273984 10555392 (by decide) (by decide) (by decide) (by decide) g_101100 g_101101

theorem g_10111010 : Tree.Good D 15276160 8982656 :=
  Tree.good_node' D 15276160 8982656 10 15277184 8983680 (by decide) (by decide) (by decide) (by decide) g_101110100 g_101110101

theorem g_10111011 : Tree.Good D 15276160 8984704 :=
  Tree.good_node' D 15276160 8984704 10 15277184 8985728 (by decide) (by decide) (by decide) (by decide) g_101110110 g_101110111

theorem g_1011101 : Tree.Good D 15274112 8982656 :=
  Tree.good_node' D 15274112 8982656 11 15276160 8984704 (by decide) (by decide) (by decide) (by decide) g_10111010 g_10111011

theorem g_101110 : Tree.Good D 15273984 8982528 :=
  Tree.good_node' D 15273984 8982528 7 15274112 8982656 (by decide) (by decide) (by decide) (by decide) g_1011100 g_1011101

theorem g_10111100 : Tree.Good D 15276160 11079680 :=
  Tree.good_node' D 15276160 11079680 10 15277184 11080704 (by decide) (by decide) (by decide) (by decide) g_101111000 g_101111001

theorem g_10111101 : Tree.Good D 15276160 11081728 :=
  Tree.good_node' D 15276160 11081728 10 15277184 11082752 (by decide) (by decide) (by decide) (by decide) g_101111010 g_101111011

theorem g_1011110 : Tree.Good D 15274112 11079680 :=
  Tree.good_node' D 15274112 11079680 11 15276160 11081728 (by decide) (by decide) (by decide) (by decide) g_10111100 g_10111101

theorem g_10111110 : Tree.Good D 15276160 11079808 :=
  Tree.good_node' D 15276160 11079808 10 15277184 11080832 (by decide) (by decide) (by decide) (by decide) g_101111100 g_101111101

theorem g_10111111 : Tree.Good D 15276160 11081856 :=
  Tree.good_node' D 15276160 11081856 10 15277184 11082880 (by decide) (by decide) (by decide) (by decide) g_101111110 g_101111111

theorem g_1011111 : Tree.Good D 15274112 11079808 :=
  Tree.good_node' D 15274112 11079808 11 15276160 11081856 (by decide) (by decide) (by decide) (by decide) g_10111110 g_10111111

theorem g_101111 : Tree.Good D 15273984 11079680 :=
  Tree.good_node' D 15273984 11079680 7 15274112 11079808 (by decide) (by decide) (by decide) (by decide) g_1011110 g_1011111

theorem g_10111 : Tree.Good D 13176832 8982528 :=
  Tree.good_node' D 13176832 8982528 21 15273984 11079680 (by decide) (by decide) (by decide) (by decide) g_101110 g_101111

theorem g_1011 : Tree.Good D 12652544 8458240 :=
  Tree.good_node' D 12652544 8458240 19 13176832 8982528 (by decide) (by decide) (by decide) (by decide) g_10110 g_10111

theorem g_101 : Tree.Good D 12587008 8392704 :=
  Tree.good_node' D 12587008 8392704 16 12652544 8458240 (by decide) (by decide) (by decide) (by decide) g_1010 g_1011

theorem g_10 : Tree.Good D 4198400 4096 :=
  Tree.good_node' D 4198400 4096 23 12587008 8392704 (by decide) (by decide) (by decide) (by decide) g_100 g_101

theorem g_11000000 : Tree.Good D 15276160 4198400 :=
  Tree.good_node' D 15276160 4198400 10 15277184 4199424 (by decide) (by decide) (by decide) (by decide) g_110000000 g_110000001

theorem g_11000001 : Tree.Good D 15276160 4200448 :=
  Tree.good_node' D 15276160 4200448 10 15277184 4201472 (by decide) (by decide) (by decide) (by decide) g_110000010 g_110000011

theorem g_1100000 : Tree.Good D 15274112 4198400 :=
  Tree.good_node' D 15274112 4198400 11 15276160 4200448 (by decide) (by decide) (by decide) (by decide) g_11000000 g_11000001

theorem g_11000010 : Tree.Good D 15276160 4198528 :=
  Tree.good_node' D 15276160 4198528 10 15277184 4199552 (by decide) (by decide) (by decide) (by decide) g_110000100 g_110000101

theorem g_11000011 : Tree.Good D 15276160 4200576 :=
  Tree.good_node' D 15276160 4200576 10 15277184 4201600 (by decide) (by decide) (by decide) (by decide) g_110000110 g_110000111

theorem g_1100001 : Tree.Good D 15274112 4198528 :=
  Tree.good_node' D 15274112 4198528 11 15276160 4200576 (by decide) (by decide) (by decide) (by decide) g_11000010 g_11000011

theorem g_110000 : Tree.Good D 15273984 4198400 :=
  Tree.good_node' D 15273984 4198400 7 15274112 4198528 (by decide) (by decide) (by decide) (by decide) g_1100000 g_1100001

theorem g_11000110 : Tree.Good D 15276160 6295680 :=
  Tree.good_node' D 15276160 6295680 10 15277184 6296704 (by decide) (by decide) (by decide) (by decide) g_110001100 g_110001101

theorem g_11000111 : Tree.Good D 15276160 6297728 :=
  Tree.good_node' D 15276160 6297728 10 15277184 6298752 (by decide) (by decide) (by decide) (by decide) g_110001110 g_110001111

theorem g_1100011 : Tree.Good D 15274112 6295680 :=
  Tree.good_node' D 15274112 6295680 11 15276160 6297728 (by decide) (by decide) (by decide) (by decide) g_11000110 g_11000111

theorem g_110001 : Tree.Good D 15273984 6295552 :=
  Tree.good_node' D 15273984 6295552 7 15274112 6295680 (by decide) (by decide) (by decide) (by decide) g_1100010 g_1100011

theorem g_11000 : Tree.Good D 13176832 4198400 :=
  Tree.good_node' D 13176832 4198400 21 15273984 6295552 (by decide) (by decide) (by decide) (by decide) g_110000 g_110001

theorem g_11001010 : Tree.Good D 15276160 4722816 :=
  Tree.good_node' D 15276160 4722816 10 15277184 4723840 (by decide) (by decide) (by decide) (by decide) g_110010100 g_110010101

theorem g_11001011 : Tree.Good D 15276160 4724864 :=
  Tree.good_node' D 15276160 4724864 10 15277184 4725888 (by decide) (by decide) (by decide) (by decide) g_110010110 g_110010111

theorem g_1100101 : Tree.Good D 15274112 4722816 :=
  Tree.good_node' D 15274112 4722816 11 15276160 4724864 (by decide) (by decide) (by decide) (by decide) g_11001010 g_11001011

theorem g_110010 : Tree.Good D 15273984 4722688 :=
  Tree.good_node' D 15273984 4722688 7 15274112 4722816 (by decide) (by decide) (by decide) (by decide) g_1100100 g_1100101

theorem g_11001100 : Tree.Good D 15276160 6819840 :=
  Tree.good_node' D 15276160 6819840 10 15277184 6820864 (by decide) (by decide) (by decide) (by decide) g_110011000 g_110011001

theorem g_11001101 : Tree.Good D 15276160 6821888 :=
  Tree.good_node' D 15276160 6821888 10 15277184 6822912 (by decide) (by decide) (by decide) (by decide) g_110011010 g_110011011

theorem g_1100110 : Tree.Good D 15274112 6819840 :=
  Tree.good_node' D 15274112 6819840 11 15276160 6821888 (by decide) (by decide) (by decide) (by decide) g_11001100 g_11001101

theorem g_110011 : Tree.Good D 15273984 6819840 :=
  Tree.good_node' D 15273984 6819840 7 15274112 6819968 (by decide) (by decide) (by decide) (by decide) g_1100110 g_1100111

theorem g_11001 : Tree.Good D 13176832 4722688 :=
  Tree.good_node' D 13176832 4722688 21 15273984 6819840 (by decide) (by decide) (by decide) (by decide) g_110010 g_110011

theorem g_1100 : Tree.Good D 12652544 4198400 :=
  Tree.good_node' D 12652544 4198400 19 13176832 4722688 (by decide) (by decide) (by decide) (by decide) g_11000 g_11001

theorem g_11010000 : Tree.Good D 15276160 4263936 :=
  Tree.good_node' D 15276160 4263936 10 15277184 4264960 (by decide) (by decide) (by decide) (by decide) g_110100000 g_110100001

theorem g_11010001 : Tree.Good D 15276160 4265984 :=
  Tree.good_node' D 15276160 4265984 10 15277184 4267008 (by decide) (by decide) (by decide) (by decide) g_110100010 g_110100011

theorem g_1101000 : Tree.Good D 15274112 4263936 :=
  Tree.good_node' D 15274112 4263936 11 15276160 4265984 (by decide) (by decide) (by decide) (by decide) g_11010000 g_11010001

theorem g_11010010 : Tree.Good D 15276160 4264064 :=
  Tree.good_node' D 15276160 4264064 10 15277184 4265088 (by decide) (by decide) (by decide) (by decide) g_110100100 g_110100101

theorem g_11010011 : Tree.Good D 15276160 4266112 :=
  Tree.good_node' D 15276160 4266112 10 15277184 4267136 (by decide) (by decide) (by decide) (by decide) g_110100110 g_110100111

theorem g_1101001 : Tree.Good D 15274112 4264064 :=
  Tree.good_node' D 15274112 4264064 11 15276160 4266112 (by decide) (by decide) (by decide) (by decide) g_11010010 g_11010011

theorem g_110100 : Tree.Good D 15273984 4263936 :=
  Tree.good_node' D 15273984 4263936 7 15274112 4264064 (by decide) (by decide) (by decide) (by decide) g_1101000 g_1101001

theorem g_11010100 : Tree.Good D 15276160 6361088 :=
  Tree.good_node' D 15276160 6361088 10 15277184 6362112 (by decide) (by decide) (by decide) (by decide) g_110101000 g_110101001

theorem g_11010101 : Tree.Good D 15276160 6363136 :=
  Tree.good_node' D 15276160 6363136 10 15277184 6364160 (by decide) (by decide) (by decide) (by decide) g_110101010 g_110101011

theorem g_1101010 : Tree.Good D 15274112 6361088 :=
  Tree.good_node' D 15274112 6361088 11 15276160 6363136 (by decide) (by decide) (by decide) (by decide) g_11010100 g_11010101

theorem g_11010110 : Tree.Good D 15276160 6361216 :=
  Tree.good_node' D 15276160 6361216 10 15277184 6362240 (by decide) (by decide) (by decide) (by decide) g_110101100 g_110101101

theorem g_11010111 : Tree.Good D 15276160 6363264 :=
  Tree.good_node' D 15276160 6363264 10 15277184 6364288 (by decide) (by decide) (by decide) (by decide) g_110101110 g_110101111

theorem g_1101011 : Tree.Good D 15274112 6361216 :=
  Tree.good_node' D 15274112 6361216 11 15276160 6363264 (by decide) (by decide) (by decide) (by decide) g_11010110 g_11010111

theorem g_110101 : Tree.Good D 15273984 6361088 :=
  Tree.good_node' D 15273984 6361088 7 15274112 6361216 (by decide) (by decide) (by decide) (by decide) g_1101010 g_1101011

theorem g_11010 : Tree.Good D 13176832 4263936 :=
  Tree.good_node' D 13176832 4263936 21 15273984 6361088 (by decide) (by decide) (by decide) (by decide) g_110100 g_110101

theorem g_11011000 : Tree.Good D 15276160 4788224 :=
  Tree.good_node' D 15276160 4788224 10 15277184 4789248 (by decide) (by decide) (by decide) (by decide) g_110110000 g_110110001

theorem g_11011001 : Tree.Good D 15276160 4790272 :=
  Tree.good_node' D 15276160 4790272 10 15277184 4791296 (by decide) (by decide) (by decide) (by decide) g_110110010 g_110110011

theorem g_1101100 : Tree.Good D 15274112 4788224 :=
  Tree.good_node' D 15274112 4788224 11 15276160 4790272 (by decide) (by decide) (by decide) (by decide) g_11011000 g_11011001

theorem g_11011010 : Tree.Good D 15276160 4788352 :=
  Tree.good_node' D 15276160 4788352 10 15277184 4789376 (by decide) (by decide) (by decide) (by decide) g_110110100 g_110110101

theorem g_11011011 : Tree.Good D 15276160 4790400 :=
  Tree.good_node' D 15276160 4790400 10 15277184 4791424 (by decide) (by decide) (by decide) (by decide) g_110110110 g_110110111

theorem g_1101101 : Tree.Good D 15274112 4788352 :=
  Tree.good_node' D 15274112 4788352 11 15276160 4790400 (by decide) (by decide) (by decide) (by decide) g_11011010 g_11011011

theorem g_110110 : Tree.Good D 15273984 4788224 :=
  Tree.good_node' D 15273984 4788224 7 15274112 4788352 (by decide) (by decide) (by decide) (by decide) g_1101100 g_1101101

theorem g_11011110 : Tree.Good D 15276160 6885504 :=
  Tree.good_node' D 15276160 6885504 10 15277184 6886528 (by decide) (by decide) (by decide) (by decide) g_110111100 g_110111101

theorem g_11011111 : Tree.Good D 15276160 6887552 :=
  Tree.good_node' D 15276160 6887552 10 15277184 6888576 (by decide) (by decide) (by decide) (by decide) g_110111110 g_110111111

theorem g_1101111 : Tree.Good D 15274112 6885504 :=
  Tree.good_node' D 15274112 6885504 11 15276160 6887552 (by decide) (by decide) (by decide) (by decide) g_11011110 g_11011111

theorem g_110111 : Tree.Good D 15273984 6885376 :=
  Tree.good_node' D 15273984 6885376 7 15274112 6885504 (by decide) (by decide) (by decide) (by decide) g_1101110 g_1101111

theorem g_11011 : Tree.Good D 13176832 4788224 :=
  Tree.good_node' D 13176832 4788224 21 15273984 6885376 (by decide) (by decide) (by decide) (by decide) g_110110 g_110111

theorem g_1101 : Tree.Good D 12652544 4263936 :=
  Tree.good_node' D 12652544 4263936 19 13176832 4788224 (by decide) (by decide) (by decide) (by decide) g_11010 g_11011

theorem g_110 : Tree.Good D 12587008 4198400 :=
  Tree.good_node' D 12587008 4198400 16 12652544 4263936 (by decide) (by decide) (by decide) (by decide) g_1100 g_1101

theorem g_11100000 : Tree.Good D 15276160 12587008 :=
  Tree.good_node' D 15276160 12587008 10 15277184 12588032 (by decide) (by decide) (by decide) (by decide) g_111000000 g_111000001

theorem g_11100001 : Tree.Good D 15276160 12589056 :=
  Tree.good_node' D 15276160 12589056 10 15277184 12590080 (by decide) (by decide) (by decide) (by decide) g_111000010 g_111000011

theorem g_1110000 : Tree.Good D 15274112 12587008 :=
  Tree.good_node' D 15274112 12587008 11 15276160 12589056 (by decide) (by decide) (by decide) (by decide) g_11100000 g_11100001

theorem g_11100010 : Tree.Good D 15276160 12587136 :=
  Tree.good_node' D 15276160 12587136 10 15277184 12588160 (by decide) (by decide) (by decide) (by decide) g_111000100 g_111000101

theorem g_11100011 : Tree.Good D 15276160 12589184 :=
  Tree.good_node' D 15276160 12589184 10 15277184 12590208 (by decide) (by decide) (by decide) (by decide) g_111000110 g_111000111

theorem g_1110001 : Tree.Good D 15274112 12587136 :=
  Tree.good_node' D 15274112 12587136 11 15276160 12589184 (by decide) (by decide) (by decide) (by decide) g_11100010 g_11100011

theorem g_111000 : Tree.Good D 15273984 12587008 :=
  Tree.good_node' D 15273984 12587008 7 15274112 12587136 (by decide) (by decide) (by decide) (by decide) g_1110000 g_1110001

theorem g_11100110 : Tree.Good D 15276160 14684288 :=
  Tree.good_node' D 15276160 14684288 10 15277184 14685312 (by decide) (by decide) (by decide) (by decide) g_111001100 g_111001101

theorem g_11100111 : Tree.Good D 15276160 14686336 :=
  Tree.good_node' D 15276160 14686336 10 15277184 14687360 (by decide) (by decide) (by decide) (by decide) g_111001110 g_111001111

theorem g_1110011 : Tree.Good D 15274112 14684288 :=
  Tree.good_node' D 15274112 14684288 11 15276160 14686336 (by decide) (by decide) (by decide) (by decide) g_11100110 g_11100111

theorem g_111001 : Tree.Good D 15273984 14684160 :=
  Tree.good_node' D 15273984 14684160 7 15274112 14684288 (by decide) (by decide) (by decide) (by decide) g_1110010 g_1110011

theorem g_11100 : Tree.Good D 13176832 12587008 :=
  Tree.good_node' D 13176832 12587008 21 15273984 14684160 (by decide) (by decide) (by decide) (by decide) g_111000 g_111001

theorem g_11101000 : Tree.Good D 15276160 13111296 :=
  Tree.good_node' D 15276160 13111296 10 15277184 13112320 (by decide) (by decide) (by decide) (by decide) g_111010000 g_111010001

theorem g_11101001 : Tree.Good D 15276160 13113344 :=
  Tree.good_node' D 15276160 13113344 10 15277184 13114368 (by decide) (by decide) (by decide) (by decide) g_111010010 g_111010011

theorem g_1110100 : Tree.Good D 15274112 13111296 :=
  Tree.good_node' D 15274112 13111296 11 15276160 13113344 (by decide) (by decide) (by decide) (by decide) g_11101000 g_11101001

theorem g_11101010 : Tree.Good D 15276160 13111424 :=
  Tree.good_node' D 15276160 13111424 10 15277184 13112448 (by decide) (by decide) (by decide) (by decide) g_111010100 g_111010101

theorem g_11101011 : Tree.Good D 15276160 13113472 :=
  Tree.good_node' D 15276160 13113472 10 15277184 13114496 (by decide) (by decide) (by decide) (by decide) g_111010110 g_111010111

theorem g_1110101 : Tree.Good D 15274112 13111424 :=
  Tree.good_node' D 15274112 13111424 11 15276160 13113472 (by decide) (by decide) (by decide) (by decide) g_11101010 g_11101011

theorem g_111010 : Tree.Good D 15273984 13111296 :=
  Tree.good_node' D 15273984 13111296 7 15274112 13111424 (by decide) (by decide) (by decide) (by decide) g_1110100 g_1110101

theorem g_111011 : Tree.Good D 15273984 15208448 :=
  Tree.good_node' D 15273984 15208448 7 15274112 15208576 (by decide) (by decide) (by decide) (by decide) g_1110110 g_1110111

theorem g_11101 : Tree.Good D 13176832 13111296 :=
  Tree.good_node' D 13176832 13111296 21 15273984 15208448 (by decide) (by decide) (by decide) (by decide) g_111010 g_111011

theorem g_1110 : Tree.Good D 12652544 12587008 :=
  Tree.good_node' D 12652544 12587008 19 13176832 13111296 (by decide) (by decide) (by decide) (by decide) g_11100 g_11101

theorem g_11110000 : Tree.Good D 15276160 12652544 :=
  Tree.good_node' D 15276160 12652544 10 15277184 12653568 (by decide) (by decide) (by decide) (by decide) g_111100000 g_111100001

theorem g_11110001 : Tree.Good D 15276160 12654592 :=
  Tree.good_node' D 15276160 12654592 10 15277184 12655616 (by decide) (by decide) (by decide) (by decide) g_111100010 g_111100011

theorem g_1111000 : Tree.Good D 15274112 12652544 :=
  Tree.good_node' D 15274112 12652544 11 15276160 12654592 (by decide) (by decide) (by decide) (by decide) g_11110000 g_11110001

theorem g_11110010 : Tree.Good D 15276160 12652672 :=
  Tree.good_node' D 15276160 12652672 10 15277184 12653696 (by decide) (by decide) (by decide) (by decide) g_111100100 g_111100101

theorem g_11110011 : Tree.Good D 15276160 12654720 :=
  Tree.good_node' D 15276160 12654720 10 15277184 12655744 (by decide) (by decide) (by decide) (by decide) g_111100110 g_111100111

theorem g_1111001 : Tree.Good D 15274112 12652672 :=
  Tree.good_node' D 15274112 12652672 11 15276160 12654720 (by decide) (by decide) (by decide) (by decide) g_11110010 g_11110011

theorem g_111100 : Tree.Good D 15273984 12652544 :=
  Tree.good_node' D 15273984 12652544 7 15274112 12652672 (by decide) (by decide) (by decide) (by decide) g_1111000 g_1111001

theorem g_11110100 : Tree.Good D 15276160 14749696 :=
  Tree.good_node' D 15276160 14749696 10 15277184 14750720 (by decide) (by decide) (by decide) (by decide) g_111101000 g_111101001

theorem g_11110101 : Tree.Good D 15276160 14751744 :=
  Tree.good_node' D 15276160 14751744 10 15277184 14752768 (by decide) (by decide) (by decide) (by decide) g_111101010 g_111101011

theorem g_1111010 : Tree.Good D 15274112 14749696 :=
  Tree.good_node' D 15274112 14749696 11 15276160 14751744 (by decide) (by decide) (by decide) (by decide) g_11110100 g_11110101

theorem g_11110110 : Tree.Good D 15276160 14749824 :=
  Tree.good_node' D 15276160 14749824 10 15277184 14750848 (by decide) (by decide) (by decide) (by decide) g_111101100 g_111101101

theorem g_11110111 : Tree.Good D 15276160 14751872 :=
  Tree.good_node' D 15276160 14751872 10 15277184 14752896 (by decide) (by decide) (by decide) (by decide) g_111101110 g_111101111

theorem g_1111011 : Tree.Good D 15274112 14749824 :=
  Tree.good_node' D 15274112 14749824 11 15276160 14751872 (by decide) (by decide) (by decide) (by decide) g_11110110 g_11110111

theorem g_111101 : Tree.Good D 15273984 14749696 :=
  Tree.good_node' D 15273984 14749696 7 15274112 14749824 (by decide) (by decide) (by decide) (by decide) g_1111010 g_1111011

theorem g_11110 : Tree.Good D 13176832 12652544 :=
  Tree.good_node' D 13176832 12652544 21 15273984 14749696 (by decide) (by decide) (by decide) (by decide) g_111100 g_111101

theorem g_11111000 : Tree.Good D 15276160 13176832 :=
  Tree.good_node' D 15276160 13176832 10 15277184 13177856 (by decide) (by decide) (by decide) (by decide) g_111110000 g_111110001

theorem g_11111001 : Tree.Good D 15276160 13178880 :=
  Tree.good_node' D 15276160 13178880 10 15277184 13179904 (by decide) (by decide) (by decide) (by decide) g_111110010 g_111110011

theorem g_1111100 : Tree.Good D 15274112 13176832 :=
  Tree.good_node' D 15274112 13176832 11 15276160 13178880 (by decide) (by decide) (by decide) (by decide) g_11111000 g_11111001

theorem g_11111010 : Tree.Good D 15276160 13176960 :=
  Tree.good_node' D 15276160 13176960 10 15277184 13177984 (by decide) (by decide) (by decide) (by decide) g_111110100 g_111110101

theorem g_11111011 : Tree.Good D 15276160 13179008 :=
  Tree.good_node' D 15276160 13179008 10 15277184 13180032 (by decide) (by decide) (by decide) (by decide) g_111110110 g_111110111

theorem g_1111101 : Tree.Good D 15274112 13176960 :=
  Tree.good_node' D 15274112 13176960 11 15276160 13179008 (by decide) (by decide) (by decide) (by decide) g_11111010 g_11111011

theorem g_111110 : Tree.Good D 15273984 13176832 :=
  Tree.good_node' D 15273984 13176832 7 15274112 13176960 (by decide) (by decide) (by decide) (by decide) g_1111100 g_1111101

theorem g_11111110 : Tree.Good D 15276160 15274112 :=
  Tree.good_node' D 15276160 15274112 10 15277184 15275136 (by decide) (by decide) (by decide) (by decide) g_111111100 g_111111101

theorem g_11111111 : Tree.Good D 15276160 15276160 :=
  Tree.good_node' D 15276160 15276160 10 15277184 15277184 (by decide) (by decide) (by decide) (by decide) g_111111110 g_111111111

theorem g_1111111 : Tree.Good D 15274112 15274112 :=
  Tree.good_node' D 15274112 15274112 11 15276160 15276160 (by decide) (by decide) (by decide) (by decide) g_11111110 g_11111111

theorem g_111111 : Tree.Good D 15273984 15273984 :=
  Tree.good_node' D 15273984 15273984 7 15274112 15274112 (by decide) (by decide) (by decide) (by decide) g_1111110 g_1111111

theorem g_11111 : Tree.Good D 13176832 13176832 :=
  Tree.good_node' D 13176832 13176832 21 15273984 15273984 (by decide) (by decide) (by decide) (by decide) g_111110 g_111111

theorem g_1111 : Tree.Good D 12652544 12652544 :=
  Tree.good_node' D 12652544 12652544 19 13176832 13176832 (by decide) (by decide) (by decide) (by decide) g_11110 g_11111

theorem g_111 : Tree.Good D 12587008 12587008 :=
  Tree.good_node' D 12587008 12587008 16 12652544 12652544 (by decide) (by decide) (by decide) (by decide) g_1110 g_1111

theorem g_11 : Tree.Good D 4198400 4198400 :=
  Tree.good_node' D 4198400 4198400 23 12587008 12587008 (by decide) (by decide) (by decide) (by decide) g_110 g_111

theorem g_1 : Tree.Good D 4096 4096 :=
  Tree.good_node' D 4096 4096 22 4198400 4198400 (by decide) (by decide) (by decide) (by decide) g_10 g_11

theorem g_root : Tree.Good D 0 0 :=
  Tree.good_node' D 0 0 12 4096 4096 (by decide) (by decide) (by decide) (by decide) g_0 g_1

theorem dist_lt (x y : Fin 24) : G.dist x y < 4 := by
  rw [dist_eq]; exact D_lt x y

theorem not_isMResolving (W : Finset (Fin 24)) (hW : W ≠ Finset.univ) : ¬ IsMResolving G W := by
  obtain ⟨u, v, huv, h⟩ := g_root W (fun w hw => by simp at hw) hW
  exact not_isMResolving_of_counts G W u v huv 4 dist_lt (fun d _ => by simpa only [dist_eq] using h d)

theorem univ_counts : ∀ u v : Fin 24, u ≠ v → ∃ d, d < 4 ∧
    ((Finset.univ : Finset (Fin 24)).filter (fun w => D u w = d)).card ≠
    ((Finset.univ : Finset (Fin 24)).filter (fun w => D v w = d)).card := by
  decide +kernel

theorem isMResolving_univ : IsMResolving G Finset.univ := by
  apply isMResolving_of_counts
  intro u v huv
  obtain ⟨d, -, hd⟩ := univ_counts u v huv
  exact ⟨d, by simpa only [dist_eq] using hd⟩

theorem mdim_eq : mdim G = 24 := by
  apply le_antisymm
  · calc mdim G ≤ ((Finset.univ : Finset (Fin 24)).card : ℕ∞) :=
          iInf₂_le (f := fun (W : Finset (Fin 24)) (_ : IsMResolving G W) => (W.card : ℕ∞))
            Finset.univ isMResolving_univ
      _ = 24 := by simp
  · refine le_iInf₂ (fun W hW => ?_)
    by_cases h : W = Finset.univ
    · subst h; simp
    · exact absurd hW (not_isMResolving W h)

end MultisetDim.Graph24
