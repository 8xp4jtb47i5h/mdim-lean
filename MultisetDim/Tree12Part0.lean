module

public import MultisetDim.Tree12Defs

@[expose] public section

/-! # Subtrees 0 to 73 of the decision-tree certificate for the graph on 12 vertices -/

set_option linter.unusedSectionVars false

namespace MultisetDim.Graph12

def t_000 : Tree.T := (.leaf 1 11 2562 0)

theorem g_000 : Tree.Good D 2562 0 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_000 _ _ (by decide +kernel)

def t_00100 : Tree.T := (.leaf 4 11 2642 2)

theorem g_00100 : Tree.Good D 2642 2 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_00100 _ _ (by decide +kernel)

def t_00101 : Tree.T := (.leaf 1 4 2642 18)

theorem g_00101 : Tree.Good D 2642 18 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_00101 _ _ (by decide +kernel)

def t_0011000 : Tree.T := (.leaf 0 4 2675 66)

theorem g_0011000 : Tree.Good D 2675 66 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0011000 _ _ (by decide +kernel)

def t_0011001 : Tree.T := (.node 7 (.leaf 4 5 2803 67) (.node 8 (.node 3 (.leaf 3 4 3067 195) (.leaf 0 3 3067 203)) (.node 3 (.node 10 (.leaf 5 10 4091 451) (.leaf 0 10 4091 1475)) (.node 10 (.node 2 (.leaf 2 10 4095 459) (.leaf 2 8 4095 463)) (.leaf 8 10 4091 1483)))))

theorem g_0011001 : Tree.Good D 2675 67 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0011001 _ _ (by decide +kernel)

def t_0011010 : Tree.T := (.node 7 (.node 8 (.leaf 4 8 3059 98) (.leaf 5 8 3059 354)) (.node 8 (.node 3 (.leaf 0 3 3067 226) (.node 10 (.leaf 8 10 4091 234) (.leaf 5 10 4091 1258))) (.leaf 5 8 3059 482)))

theorem g_0011010 : Tree.Good D 2675 98 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0011010 _ _ (by decide +kernel)

def t_0011011 : Tree.T := (.node 7 (.leaf 0 5 2803 99) (.node 8 (.node 3 (.node 10 (.node 2 (.leaf 2 10 4095 227) (.leaf 2 5 4095 231)) (.leaf 5 10 4091 1251)) (.leaf 0 3 3067 235)) (.node 3 (.node 10 (.node 2 (.leaf 2 10 4095 483) (.leaf 2 5 4095 487)) (.leaf 5 10 4091 1507)) (.node 10 (.node 2 (.leaf 2 10 4095 491) (.leaf 2 8 4095 495)) (.leaf 8 10 4091 1515)))))

theorem g_0011011 : Tree.Good D 2675 99 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0011011 _ _ (by decide +kernel)

def t_0011100 : Tree.T := (.node 7 (.node 8 (.leaf 5 8 3059 82) (.leaf 4 8 3059 338)) (.node 8 (.leaf 5 8 3059 210) (.node 3 (.node 10 (.node 2 (.leaf 2 10 4095 466) (.leaf 2 4 4095 470)) (.leaf 4 10 4091 1490)) (.node 10 (.leaf 5 10 4091 474) (.leaf 8 10 4091 1498)))))

theorem g_0011100 : Tree.Good D 2675 82 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0011100 _ _ (by decide +kernel)

def t_0011101 : Tree.T := (.leaf 0 4 2675 83)

theorem g_0011101 : Tree.Good D 2675 83 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0011101 _ _ (by decide +kernel)

def t_0011110 : Tree.T := (.node 7 (.leaf 4 5 2803 114) (.node 8 (.node 3 (.leaf 0 3 3067 242) (.node 10 (.leaf 8 10 4091 250) (.leaf 5 10 4091 1274))) (.leaf 5 8 3059 498)))

theorem g_0011110 : Tree.Good D 2675 114 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0011110 _ _ (by decide +kernel)

def t_0011111 : Tree.T := (.node 7 (.leaf 4 5 2803 115) (.node 8 (.node 3 (.node 10 (.node 2 (.leaf 2 10 4095 243) (.leaf 2 5 4095 247)) (.leaf 5 10 4091 1267)) (.leaf 0 3 3067 251)) (.node 3 (.node 10 (.node 2 (.leaf 2 10 4095 499) (.leaf 2 5 4095 503)) (.leaf 5 10 4091 1523)) (.node 10 (.node 2 (.leaf 2 10 4095 507) (.leaf 2 8 4095 511)) (.leaf 8 10 4091 1531)))))

theorem g_0011111 : Tree.Good D 2675 115 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0011111 _ _ (by decide +kernel)

def t_01000 : Tree.T := (.leaf 1 4 2642 2048)

theorem g_01000 : Tree.Good D 2642 2048 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_01000 _ _ (by decide +kernel)

def t_01001 : Tree.T := (.leaf 4 11 2642 2064)

theorem g_01001 : Tree.Good D 2642 2064 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_01001 _ _ (by decide +kernel)

def t_0101000 : Tree.T := (.leaf 0 4 2675 2112)

theorem g_0101000 : Tree.Good D 2675 2112 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0101000 _ _ (by decide +kernel)

def t_0101001 : Tree.T := (.node 7 (.leaf 4 5 2803 2113) (.node 8 (.node 3 (.leaf 3 4 3067 2241) (.leaf 0 3 3067 2249)) (.node 3 (.node 10 (.leaf 5 10 4091 2497) (.leaf 0 10 4091 3521)) (.node 10 (.node 2 (.leaf 2 10 4095 2505) (.leaf 2 8 4095 2509)) (.leaf 8 10 4091 3529)))))

theorem g_0101001 : Tree.Good D 2675 2113 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0101001 _ _ (by decide +kernel)

def t_0101010 : Tree.T := (.node 7 (.node 8 (.leaf 4 8 3059 2144) (.leaf 5 8 3059 2400)) (.node 8 (.node 3 (.leaf 0 3 3067 2272) (.node 10 (.leaf 8 10 4091 2280) (.leaf 5 10 4091 3304))) (.leaf 5 8 3059 2528)))

theorem g_0101010 : Tree.Good D 2675 2144 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0101010 _ _ (by decide +kernel)

def t_0101011 : Tree.T := (.node 7 (.leaf 0 5 2803 2145) (.node 8 (.node 3 (.node 10 (.node 2 (.leaf 2 10 4095 2273) (.leaf 2 5 4095 2277)) (.leaf 5 10 4091 3297)) (.leaf 0 3 3067 2281)) (.node 3 (.node 10 (.node 2 (.leaf 2 10 4095 2529) (.leaf 2 5 4095 2533)) (.leaf 5 10 4091 3553)) (.node 10 (.node 2 (.leaf 2 10 4095 2537) (.leaf 2 8 4095 2541)) (.leaf 8 10 4091 3561)))))

theorem g_0101011 : Tree.Good D 2675 2145 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0101011 _ _ (by decide +kernel)

def t_0101100 : Tree.T := (.node 7 (.node 8 (.leaf 5 8 3059 2128) (.leaf 4 8 3059 2384)) (.node 8 (.leaf 5 8 3059 2256) (.node 3 (.node 10 (.node 2 (.leaf 2 10 4095 2512) (.leaf 2 4 4095 2516)) (.leaf 4 10 4091 3536)) (.node 10 (.leaf 5 10 4091 2520) (.leaf 8 10 4091 3544)))))

theorem g_0101100 : Tree.Good D 2675 2128 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0101100 _ _ (by decide +kernel)

def t_0101101 : Tree.T := (.leaf 0 4 2675 2129)

theorem g_0101101 : Tree.Good D 2675 2129 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0101101 _ _ (by decide +kernel)

def t_0101110 : Tree.T := (.node 7 (.leaf 4 5 2803 2160) (.node 8 (.node 3 (.leaf 0 3 3067 2288) (.node 10 (.leaf 8 10 4091 2296) (.leaf 5 10 4091 3320))) (.leaf 5 8 3059 2544)))

theorem g_0101110 : Tree.Good D 2675 2160 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0101110 _ _ (by decide +kernel)

def t_0101111 : Tree.T := (.node 7 (.leaf 4 5 2803 2161) (.node 8 (.node 3 (.node 10 (.node 2 (.leaf 2 10 4095 2289) (.leaf 2 5 4095 2293)) (.leaf 5 10 4091 3313)) (.leaf 0 3 3067 2297)) (.node 3 (.node 10 (.node 2 (.leaf 2 10 4095 2545) (.leaf 2 5 4095 2549)) (.leaf 5 10 4091 3569)) (.node 10 (.node 2 (.leaf 2 10 4095 2553) (.leaf 2 8 4095 2557)) (.leaf 8 10 4091 3577)))))

theorem g_0101111 : Tree.Good D 2675 2161 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0101111 _ _ (by decide +kernel)

def t_011 : Tree.T := (.leaf 1 11 2562 2050)

theorem g_011 : Tree.Good D 2562 2050 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_011 _ _ (by decide +kernel)

def t_10000 : Tree.T := (.leaf 1 4 2642 512)

theorem g_10000 : Tree.Good D 2642 512 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_10000 _ _ (by decide +kernel)

def t_1000100 : Tree.T := (.leaf 0 1 2675 528)

theorem g_1000100 : Tree.Good D 2675 528 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1000100 _ _ (by decide +kernel)

def t_1000101 : Tree.T := (.node 7 (.leaf 1 5 2803 529) (.leaf 5 11 2803 657))

theorem g_1000101 : Tree.Good D 2675 529 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1000101 _ _ (by decide +kernel)

def t_1000110 : Tree.T := (.node 7 (.leaf 4 5 2803 560) (.node 8 (.node 3 (.node 10 (.node 2 (.leaf 1 2 4095 688) (.leaf 2 4 4095 692)) (.node 2 (.leaf 1 2 4095 1712) (.leaf 2 4 4095 1716))) (.node 10 (.node 2 (.leaf 2 11 4095 696) (.leaf 2 5 4095 700)) (.node 2 (.leaf 2 11 4095 1720) (.leaf 2 5 4095 1724)))) (.node 3 (.node 10 (.node 2 (.leaf 1 2 4095 944) (.leaf 2 4 4095 948)) (.node 2 (.leaf 1 2 4095 1968) (.leaf 2 4 4095 1972))) (.node 10 (.node 2 (.leaf 2 11 4095 952) (.leaf 2 5 4095 956)) (.node 2 (.leaf 2 11 4095 1976) (.leaf 2 5 4095 1980))))))

theorem g_1000110 : Tree.Good D 2675 560 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1000110 _ _ (by decide +kernel)

def t_1000111 : Tree.T := (.leaf 0 4 2675 561)

theorem g_1000111 : Tree.Good D 2675 561 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1000111 _ _ (by decide +kernel)

def t_1001000 : Tree.T := (.node 7 (.leaf 4 5 2803 576) (.node 8 (.leaf 0 8 3059 704) (.node 3 (.leaf 3 4 3067 960) (.leaf 6 7 3067 968))))

theorem g_1001000 : Tree.Good D 2675 576 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1001000 _ _ (by decide +kernel)

def t_1001001 : Tree.T := (.node 7 (.leaf 4 5 2803 577) (.node 8 (.node 3 (.leaf 3 5 3067 705) (.node 10 (.node 2 (.leaf 0 7 4095 713) (.leaf 0 9 4095 717)) (.node 2 (.leaf 3 7 4095 1737) (.leaf 9 10 4095 1741)))) (.leaf 0 8 3059 961)))

theorem g_1001001 : Tree.Good D 2675 577 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1001001 _ _ (by decide +kernel)

def t_1001010 : Tree.T := (.node 7 (.node 8 (.leaf 0 8 3059 608) (.node 3 (.node 10 (.leaf 1 10 4091 864) (.node 2 (.leaf 2 4 4095 1888) (.leaf 2 5 4095 1892))) (.leaf 3 5 3067 872))) (.node 8 (.node 3 (.leaf 3 4 3067 736) (.leaf 6 7 3067 744)) (.node 3 (.node 10 (.leaf 1 10 4091 992) (.node 2 (.leaf 2 4 4095 2016) (.leaf 9 10 4095 2020))) (.node 10 (.leaf 10 11 4091 1000) (.node 2 (.leaf 9 10 4095 2024) (.leaf 2 5 4095 2028))))))

theorem g_1001010 : Tree.Good D 2675 608 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1001010 _ _ (by decide +kernel)

def t_1001011 : Tree.T := (.node 7 (.node 8 (.node 3 (.leaf 3 4 3067 609) (.node 10 (.node 2 (.leaf 2 8 4095 617) (.leaf 3 9 4095 621)) (.node 2 (.leaf 2 8 4095 1641) (.leaf 4 7 4095 1645)))) (.leaf 0 8 3059 865)) (.node 8 (.node 3 (.leaf 3 4 3067 737) (.leaf 3 5 3067 745)) (.node 3 (.node 10 (.leaf 10 11 4091 993) (.node 2 (.leaf 0 7 4095 2017) (.leaf 2 5 4095 2021))) (.leaf 6 7 3067 1001))))

theorem g_1001011 : Tree.Good D 2675 609 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1001011 _ _ (by decide +kernel)

def t_1001100 : Tree.T := (.node 7 (.node 8 (.leaf 0 8 3059 592) (.node 3 (.node 10 (.leaf 1 10 4091 848) (.node 2 (.leaf 2 5 4095 1872) (.leaf 2 4 4095 1876))) (.leaf 3 4 3067 856))) (.leaf 0 5 2803 720))

theorem g_1001100 : Tree.Good D 2675 592 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1001100 _ _ (by decide +kernel)

def t_1001101 : Tree.T := (.node 7 (.node 8 (.node 3 (.leaf 3 5 3067 593) (.node 10 (.node 2 (.leaf 2 8 4095 601) (.leaf 3 9 4095 605)) (.node 2 (.leaf 2 8 4095 1625) (.leaf 0 2 4095 1629)))) (.leaf 0 8 3059 849)) (.node 8 (.node 3 (.node 10 (.leaf 10 11 4091 721) (.node 2 (.leaf 2 5 4095 1745) (.leaf 4 7 4095 1749))) (.node 10 (.node 2 (.leaf 0 7 4095 729) (.leaf 0 9 4095 733)) (.node 2 (.leaf 3 7 4095 1753) (.leaf 4 7 4095 1757)))) (.node 3 (.leaf 6 7 3067 977) (.leaf 3 4 3067 985))))

theorem g_1001101 : Tree.Good D 2675 593 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1001101 _ _ (by decide +kernel)

def t_1001110 : Tree.T := (.node 7 (.leaf 4 5 2803 624) (.node 8 (.node 3 (.node 10 (.leaf 1 10 4091 752) (.node 2 (.leaf 9 10 4095 1776) (.leaf 2 4 4095 1780))) (.leaf 3 4 3067 760)) (.node 3 (.node 10 (.leaf 1 10 4091 1008) (.node 2 (.leaf 9 10 4095 2032) (.leaf 2 4 4095 2036))) (.node 10 (.leaf 10 11 4091 1016) (.node 2 (.leaf 5 7 4095 2040) (.leaf 2 5 4095 2044))))))

theorem g_1001110 : Tree.Good D 2675 624 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1001110 _ _ (by decide +kernel)

def t_1001111 : Tree.T := (.node 7 (.leaf 4 5 2803 625) (.leaf 0 5 2803 753))

theorem g_1001111 : Tree.Good D 2675 625 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1001111 _ _ (by decide +kernel)

def t_1010000 : Tree.T := (.leaf 0 4 2675 514)

theorem g_1010000 : Tree.Good D 2675 514 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1010000 _ _ (by decide +kernel)

def t_1010001 : Tree.T := (.node 7 (.leaf 4 5 2803 515) (.leaf 5 11 2803 643))

theorem g_1010001 : Tree.Good D 2675 515 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1010001 _ _ (by decide +kernel)

def t_1010010 : Tree.T := (.node 7 (.leaf 1 5 2803 546) (.node 8 (.node 3 (.node 10 (.node 2 (.leaf 2 4 4095 674) (.leaf 1 2 4095 678)) (.node 2 (.leaf 2 4 4095 1698) (.leaf 1 2 4095 1702))) (.node 10 (.node 2 (.leaf 2 11 4095 682) (.leaf 2 5 4095 686)) (.node 2 (.leaf 2 11 4095 1706) (.leaf 2 5 4095 1710)))) (.node 3 (.node 10 (.node 2 (.leaf 2 4 4095 930) (.leaf 1 2 4095 934)) (.node 2 (.leaf 2 4 4095 1954) (.leaf 1 2 4095 1958))) (.node 10 (.node 2 (.leaf 2 11 4095 938) (.leaf 2 5 4095 942)) (.node 2 (.leaf 2 11 4095 1962) (.leaf 2 5 4095 1966))))))

theorem g_1010010 : Tree.Good D 2675 546 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1010010 _ _ (by decide +kernel)

def t_1010011 : Tree.T := (.leaf 0 1 2675 547)

theorem g_1010011 : Tree.Good D 2675 547 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1010011 _ _ (by decide +kernel)

def t_10101 : Tree.T := (.leaf 1 4 2642 530)

theorem g_10101 : Tree.Good D 2642 530 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_10101 _ _ (by decide +kernel)

def t_1011000 : Tree.T := (.node 7 (.leaf 4 5 2803 578) (.leaf 0 5 2803 706))

theorem g_1011000 : Tree.Good D 2675 578 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1011000 _ _ (by decide +kernel)

def t_1011001 : Tree.T := (.node 7 (.leaf 4 5 2803 579) (.node 8 (.node 3 (.leaf 3 4 3067 707) (.node 10 (.node 2 (.leaf 0 7 4095 715) (.leaf 0 9 4095 719)) (.node 2 (.leaf 3 7 4095 1739) (.leaf 0 2 4095 1743)))) (.node 3 (.node 10 (.leaf 10 11 4091 963) (.node 2 (.leaf 2 5 4095 1987) (.leaf 9 10 4095 1991))) (.node 10 (.node 2 (.leaf 0 7 4095 971) (.leaf 0 9 4095 975)) (.leaf 6 9 4091 1995)))))

theorem g_1011001 : Tree.Good D 2675 579 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1011001 _ _ (by decide +kernel)

def t_1011010 : Tree.T := (.leaf 0 4 2675 610)

theorem g_1011010 : Tree.Good D 2675 610 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1011010 _ _ (by decide +kernel)

def t_1011011 : Tree.T := (.node 7 (.node 8 (.node 3 (.node 10 (.leaf 10 11 4091 611) (.leaf 6 9 4091 1635)) (.leaf 3 5 3067 619)) (.node 3 (.node 10 (.leaf 10 11 4091 867) (.node 2 (.leaf 4 7 4095 1891) (.leaf 0 2 4095 1895))) (.node 10 (.node 2 (.leaf 0 9 4095 875) (.leaf 2 8 4095 879)) (.leaf 6 9 4091 1899)))) (.leaf 0 5 2803 739))

theorem g_1011011 : Tree.Good D 2675 611 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1011011 _ _ (by decide +kernel)

def t_1011100 : Tree.T := (.node 7 (.leaf 0 5 2803 594) (.node 8 (.node 3 (.node 10 (.leaf 7 9 4091 722) (.leaf 1 10 4091 1746)) (.leaf 3 4 3067 730)) (.node 3 (.node 10 (.leaf 7 9 4091 978) (.leaf 1 10 4091 2002)) (.node 10 (.leaf 10 11 4091 986) (.leaf 6 9 4091 2010)))))

theorem g_1011100 : Tree.Good D 2675 594 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1011100 _ _ (by decide +kernel)

def t_1011101 : Tree.T := (.node 7 (.node 8 (.node 3 (.node 10 (.leaf 10 11 4091 595) (.leaf 6 9 4091 1619)) (.leaf 3 4 3067 603)) (.node 3 (.node 10 (.leaf 10 11 4091 851) (.node 2 (.leaf 1 9 4095 1875) (.leaf 3 7 4095 1879))) (.node 10 (.node 2 (.leaf 0 9 4095 859) (.leaf 2 8 4095 863)) (.leaf 6 9 4091 1883)))) (.node 8 (.node 3 (.node 10 (.leaf 10 11 4091 723) (.leaf 6 9 4091 1747)) (.leaf 3 4 3067 731)) (.node 3 (.node 10 (.leaf 10 11 4091 979) (.node 2 (.leaf 2 5 4095 2003) (.leaf 1 9 4095 2007))) (.node 10 (.node 2 (.leaf 0 7 4095 987) (.leaf 0 9 4095 991)) (.leaf 6 9 4091 2011)))))

theorem g_1011101 : Tree.Good D 2675 595 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1011101 _ _ (by decide +kernel)

def t_1011110 : Tree.T := (.node 7 (.leaf 4 5 2803 626) (.node 8 (.node 3 (.node 10 (.node 2 (.leaf 4 9 4095 754) (.leaf 2 4 4095 758)) (.leaf 1 10 4091 1778)) (.node 10 (.leaf 10 11 4091 762) (.node 2 (.leaf 4 7 4095 1786) (.leaf 2 5 4095 1790)))) (.node 3 (.node 10 (.node 2 (.leaf 4 9 4095 1010) (.leaf 2 4 4095 1014)) (.leaf 1 10 4091 2034)) (.node 10 (.leaf 10 11 4091 1018) (.leaf 6 9 4091 2042)))))

theorem g_1011110 : Tree.Good D 2675 626 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1011110 _ _ (by decide +kernel)

def t_1011111 : Tree.T := (.leaf 0 4 2675 627)

theorem g_1011111 : Tree.Good D 2675 627 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1011111 _ _ (by decide +kernel)

def t_11000 : Tree.T := (.leaf 1 4 2642 2560)

theorem g_11000 : Tree.Good D 2642 2560 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_11000 _ _ (by decide +kernel)

def t_1100100 : Tree.T := (.node 7 (.leaf 1 5 2803 2576) (.node 8 (.node 3 (.node 10 (.node 2 (.leaf 1 2 4095 2704) (.leaf 2 4 4095 2708)) (.node 2 (.leaf 1 2 4095 3728) (.leaf 2 4 4095 3732))) (.node 10 (.node 2 (.leaf 2 5 4095 2712) (.leaf 2 11 4095 2716)) (.node 2 (.leaf 2 5 4095 3736) (.leaf 2 11 4095 3740)))) (.node 3 (.node 10 (.node 2 (.leaf 1 2 4095 2960) (.leaf 2 4 4095 2964)) (.node 2 (.leaf 1 2 4095 3984) (.leaf 2 4 4095 3988))) (.node 10 (.node 2 (.leaf 2 5 4095 2968) (.leaf 2 11 4095 2972)) (.node 2 (.leaf 2 5 4095 3992) (.leaf 2 11 4095 3996))))))

theorem g_1100100 : Tree.Good D 2675 2576 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1100100 _ _ (by decide +kernel)

def t_1100101 : Tree.T := (.leaf 0 4 2675 2577)

theorem g_1100101 : Tree.Good D 2675 2577 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1100101 _ _ (by decide +kernel)

def t_1100110 : Tree.T := (.node 7 (.leaf 4 5 2803 2608) (.leaf 5 11 2803 2736))

theorem g_1100110 : Tree.Good D 2675 2608 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1100110 _ _ (by decide +kernel)

def t_1100111 : Tree.T := (.node 7 (.leaf 4 5 2803 2609) (.leaf 5 11 2803 2737))

theorem g_1100111 : Tree.Good D 2675 2609 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1100111 _ _ (by decide +kernel)

def t_1101000 : Tree.T := (.node 7 (.leaf 4 5 2803 2624) (.leaf 0 5 2803 2752))

theorem g_1101000 : Tree.Good D 2675 2624 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1101000 _ _ (by decide +kernel)

def t_1101001 : Tree.T := (.node 7 (.leaf 4 5 2803 2625) (.node 8 (.node 3 (.leaf 3 4 3067 2753) (.node 10 (.node 2 (.leaf 0 7 4095 2761) (.leaf 3 7 4095 2765)) (.leaf 6 9 4091 3785))) (.node 3 (.node 10 (.node 2 (.leaf 2 5 4095 3009) (.leaf 8 9 4095 3013)) (.leaf 10 11 4091 4033)) (.node 10 (.node 2 (.leaf 0 7 4095 3017) (.leaf 8 9 4095 3021)) (.node 2 (.leaf 6 10 4095 4041) (.leaf 3 7 4095 4045))))))

theorem g_1101001 : Tree.Good D 2675 2625 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1101001 _ _ (by decide +kernel)

def t_1101010 : Tree.T := (.leaf 0 4 2675 2656)

theorem g_1101010 : Tree.Good D 2675 2656 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1101010 _ _ (by decide +kernel)

def t_1101011 : Tree.T := (.node 7 (.node 8 (.node 3 (.node 10 (.node 2 (.leaf 2 7 4095 2657) (.leaf 0 9 4095 2661)) (.leaf 10 11 4091 3681)) (.leaf 3 5 3067 2665)) (.node 3 (.node 10 (.node 2 (.leaf 8 9 4095 2913) (.leaf 0 9 4095 2917)) (.leaf 10 11 4091 3937)) (.node 10 (.node 2 (.leaf 8 9 4095 2921) (.leaf 2 8 4095 2925)) (.node 2 (.leaf 4 7 4095 3945) (.leaf 2 8 4095 3949))))) (.leaf 0 5 2803 2785))

theorem g_1101011 : Tree.Good D 2675 2657 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1101011 _ _ (by decide +kernel)

def t_1101100 : Tree.T := (.node 7 (.leaf 0 5 2803 2640) (.node 8 (.node 3 (.node 10 (.leaf 1 10 4091 2768) (.node 2 (.leaf 4 7 4095 3792) (.leaf 2 4 4095 3796))) (.leaf 3 4 3067 2776)) (.node 3 (.node 10 (.leaf 1 10 4091 3024) (.node 2 (.leaf 4 7 4095 4048) (.leaf 2 4 4095 4052))) (.node 10 (.node 2 (.leaf 2 5 4095 3032) (.leaf 4 7 4095 3036)) (.leaf 10 11 4091 4056)))))

theorem g_1101100 : Tree.Good D 2675 2640 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1101100 _ _ (by decide +kernel)

def t_1101101 : Tree.T := (.node 7 (.node 8 (.node 3 (.node 10 (.node 2 (.leaf 5 7 4095 2641) (.leaf 0 9 4095 2645)) (.leaf 10 11 4091 3665)) (.leaf 3 4 3067 2649)) (.node 3 (.node 10 (.node 2 (.leaf 8 9 4095 2897) (.leaf 0 9 4095 2901)) (.leaf 10 11 4091 3921)) (.node 10 (.node 2 (.leaf 8 9 4095 2905) (.leaf 2 8 4095 2909)) (.node 2 (.leaf 9 11 4095 3929) (.leaf 2 8 4095 3933))))) (.node 8 (.node 3 (.node 10 (.node 2 (.leaf 2 5 4095 2769) (.leaf 4 7 4095 2773)) (.leaf 10 11 4091 3793)) (.leaf 3 4 3067 2777)) (.node 3 (.node 10 (.node 2 (.leaf 2 5 4095 3025) (.leaf 4 7 4095 3029)) (.leaf 10 11 4091 4049)) (.node 10 (.node 2 (.leaf 0 7 4095 3033) (.leaf 4 7 4095 3037)) (.node 2 (.leaf 4 7 4095 4057) (.leaf 3 7 4095 4061))))))

theorem g_1101101 : Tree.Good D 2675 2641 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1101101 _ _ (by decide +kernel)

def t_1101110 : Tree.T := (.node 7 (.leaf 4 5 2803 2672) (.node 8 (.node 3 (.node 10 (.leaf 1 10 4091 2800) (.node 2 (.leaf 4 7 4095 3824) (.leaf 2 4 4095 3828))) (.node 10 (.leaf 7 9 4091 2808) (.leaf 10 11 4091 3832))) (.node 3 (.node 10 (.leaf 1 10 4091 3056) (.node 2 (.leaf 4 7 4095 4080) (.leaf 2 4 4095 4084))) (.node 10 (.leaf 7 9 4091 3064) (.leaf 10 11 4091 4088)))))

theorem g_1101110 : Tree.Good D 2675 2672 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1101110 _ _ (by decide +kernel)

def t_1101111 : Tree.T := (.leaf 0 4 2675 2673)

theorem g_1101111 : Tree.Good D 2675 2673 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1101111 _ _ (by decide +kernel)

def t_1110000 : Tree.T := (.node 7 (.leaf 4 5 2803 2562) (.node 8 (.node 3 (.node 10 (.node 2 (.leaf 2 4 4095 2690) (.leaf 1 2 4095 2694)) (.node 2 (.leaf 2 4 4095 3714) (.leaf 1 2 4095 3718))) (.node 10 (.node 2 (.leaf 2 5 4095 2698) (.leaf 2 11 4095 2702)) (.node 2 (.leaf 2 5 4095 3722) (.leaf 2 11 4095 3726)))) (.node 3 (.node 10 (.node 2 (.leaf 2 4 4095 2946) (.leaf 1 2 4095 2950)) (.node 2 (.leaf 2 4 4095 3970) (.leaf 1 2 4095 3974))) (.node 10 (.node 2 (.leaf 2 5 4095 2954) (.leaf 2 11 4095 2958)) (.node 2 (.leaf 2 5 4095 3978) (.leaf 2 11 4095 3982))))))

theorem g_1110000 : Tree.Good D 2675 2562 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1110000 _ _ (by decide +kernel)

def t_1110001 : Tree.T := (.leaf 0 1 2675 2563)

theorem g_1110001 : Tree.Good D 2675 2563 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1110001 _ _ (by decide +kernel)

def t_1110010 : Tree.T := (.node 7 (.leaf 1 5 2803 2594) (.leaf 5 11 2803 2722))

theorem g_1110010 : Tree.Good D 2675 2594 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1110010 _ _ (by decide +kernel)

def t_1110011 : Tree.T := (.node 7 (.leaf 1 5 2803 2595) (.leaf 5 11 2803 2723))

theorem g_1110011 : Tree.Good D 2675 2595 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1110011 _ _ (by decide +kernel)

def t_11101 : Tree.T := (.leaf 1 4 2642 2578)

theorem g_11101 : Tree.Good D 2642 2578 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_11101 _ _ (by decide +kernel)

def t_1111000 : Tree.T := (.leaf 0 4 2675 2626)

theorem g_1111000 : Tree.Good D 2675 2626 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1111000 _ _ (by decide +kernel)

def t_1111001 : Tree.T := (.node 7 (.leaf 4 5 2803 2627) (.node 8 (.node 3 (.node 10 (.node 2 (.leaf 2 5 4095 2755) (.leaf 0 2 4095 2759)) (.leaf 10 11 4091 3779)) (.node 10 (.node 2 (.leaf 0 7 4095 2763) (.leaf 3 7 4095 2767)) (.node 2 (.leaf 3 7 4095 3787) (.leaf 9 11 4095 3791)))) (.node 3 (.node 10 (.node 2 (.leaf 2 5 4095 3011) (.leaf 0 2 4095 3015)) (.leaf 10 11 4091 4035)) (.node 10 (.node 2 (.leaf 0 7 4095 3019) (.leaf 2 9 4095 3023)) (.node 2 (.leaf 9 10 4095 4043) (.leaf 3 7 4095 4047))))))

theorem g_1111001 : Tree.Good D 2675 2627 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1111001 _ _ (by decide +kernel)

def t_1111010 : Tree.T := (.node 7 (.node 8 (.node 3 (.node 10 (.node 2 (.leaf 2 4 4095 2658) (.leaf 2 5 4095 2662)) (.leaf 1 10 4091 3682)) (.node 10 (.node 2 (.leaf 2 8 4095 2666) (.leaf 0 7 4095 2670)) (.leaf 10 11 4091 3690))) (.node 3 (.node 10 (.node 2 (.leaf 2 4 4095 2914) (.leaf 2 5 4095 2918)) (.leaf 1 10 4091 3938)) (.node 10 (.node 2 (.leaf 5 9 4095 2922) (.leaf 2 8 4095 2926)) (.leaf 10 11 4091 3946)))) (.node 8 (.node 3 (.node 10 (.leaf 7 9 4091 2786) (.leaf 1 10 4091 3810)) (.node 10 (.leaf 7 9 4091 2794) (.leaf 10 11 4091 3818))) (.node 3 (.node 10 (.leaf 7 9 4091 3042) (.leaf 1 10 4091 4066)) (.node 10 (.leaf 7 9 4091 3050) (.leaf 10 11 4091 4074)))))

theorem g_1111010 : Tree.Good D 2675 2658 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1111010 _ _ (by decide +kernel)

def t_1111011 : Tree.T := (.node 7 (.leaf 0 5 2803 2659) (.node 8 (.node 3 (.node 10 (.node 2 (.leaf 5 7 4095 2787) (.leaf 2 5 4095 2791)) (.leaf 10 11 4091 3811)) (.node 10 (.node 2 (.leaf 5 7 4095 2795) (.leaf 0 7 4095 2799)) (.node 2 (.leaf 0 7 4095 3819) (.leaf 3 7 4095 3823)))) (.node 3 (.node 10 (.node 2 (.leaf 5 7 4095 3043) (.leaf 2 5 4095 3047)) (.leaf 10 11 4091 4067)) (.node 10 (.node 2 (.leaf 5 7 4095 3051) (.leaf 0 7 4095 3055)) (.node 2 (.leaf 0 7 4095 4075) (.leaf 1 9 4095 4079))))))

theorem g_1111011 : Tree.Good D 2675 2659 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1111011 _ _ (by decide +kernel)

def t_1111100 : Tree.T := (.node 7 (.node 8 (.node 3 (.node 10 (.node 2 (.leaf 2 5 4095 2642) (.leaf 2 4 4095 2646)) (.leaf 1 10 4091 3666)) (.node 10 (.node 2 (.leaf 2 8 4095 2650) (.leaf 3 9 4095 2654)) (.leaf 10 11 4091 3674))) (.node 3 (.node 10 (.node 2 (.leaf 2 5 4095 2898) (.leaf 2 4 4095 2902)) (.leaf 1 10 4091 3922)) (.node 10 (.node 2 (.leaf 0 7 4095 2906) (.leaf 2 8 4095 2910)) (.leaf 10 11 4091 3930)))) (.node 8 (.node 3 (.node 10 (.node 2 (.leaf 4 7 4095 2770) (.leaf 2 4 4095 2774)) (.leaf 1 10 4091 3794)) (.node 10 (.node 2 (.leaf 2 5 4095 2778) (.leaf 3 7 4095 2782)) (.leaf 10 11 4091 3802))) (.node 3 (.node 10 (.node 2 (.leaf 4 7 4095 3026) (.leaf 2 4 4095 3030)) (.leaf 1 10 4091 4050)) (.node 10 (.node 2 (.leaf 2 5 4095 3034) (.leaf 4 9 4095 3038)) (.leaf 10 11 4091 4058)))))

theorem g_1111100 : Tree.Good D 2675 2642 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1111100 _ _ (by decide +kernel)

def t_1111101 : Tree.T := (.leaf 0 4 2675 2643)

theorem g_1111101 : Tree.Good D 2675 2643 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1111101 _ _ (by decide +kernel)

def t_1111110 : Tree.T := (.node 7 (.leaf 4 5 2803 2674) (.node 8 (.node 3 (.node 10 (.leaf 7 9 4091 2802) (.leaf 1 10 4091 3826)) (.node 10 (.leaf 7 9 4091 2810) (.leaf 10 11 4091 3834))) (.node 3 (.node 10 (.leaf 7 9 4091 3058) (.leaf 1 10 4091 4082)) (.node 10 (.leaf 7 9 4091 3066) (.leaf 10 11 4091 4090)))))

theorem g_1111110 : Tree.Good D 2675 2674 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1111110 _ _ (by decide +kernel)

def t_1111111 : Tree.T := (.node 7 (.leaf 4 5 2803 2675) (.node 8 (.node 3 (.node 10 (.node 2 (.leaf 5 9 4095 2803) (.leaf 2 5 4095 2807)) (.leaf 10 11 4091 3827)) (.node 10 (.node 2 (.leaf 5 9 4095 2811) (.leaf 0 7 4095 2815)) (.node 2 (.leaf 0 7 4095 3835) (.leaf 3 7 4095 3839)))) (.node 3 (.node 10 (.node 2 (.leaf 5 9 4095 3059) (.leaf 2 5 4095 3063)) (.leaf 10 11 4091 4083)) (.node 10 (.node 2 (.leaf 5 9 4095 3067) (.leaf 0 7 4095 3071)) (.node 2 (.leaf 0 7 4095 4091) .top)))))

theorem g_1111111 : Tree.Good D 2675 2675 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1111111 _ _ (by decide +kernel)

end MultisetDim.Graph12
