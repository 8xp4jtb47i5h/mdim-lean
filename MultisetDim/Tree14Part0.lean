module

public import MultisetDim.Tree14Defs

@[expose] public section

/-! # Subtrees 0 to 81 of the decision-tree certificate for the graph on 14 vertices -/

set_option linter.unusedSectionVars false

namespace MultisetDim.Graph14

def t_000 : Tree.T := (.leaf 7 10 1160 0)

theorem g_000 : Tree.Good D 1160 0 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_000 _ _ (by decide +kernel)

def t_001000 : Tree.T := (.leaf 2 10 1678 128)

theorem g_001000 : Tree.Good D 1678 128 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_001000 _ _ (by decide +kernel)

def t_0010010 : Tree.T := (.leaf 2 11 3726 640)

theorem g_0010010 : Tree.Good D 3726 640 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0010010 _ _ (by decide +kernel)

def t_0010011 : Tree.T := (.node 5 (.leaf 1 3 3758 2688) (.node 13 (.node 8 (.node 4 (.node 6 (.leaf 6 10 12286 2720) (.leaf 6 7 12286 2784)) (.node 6 (.leaf 6 13 12286 2736) (.node 12 (.leaf 8 13 16382 2800) (.leaf 7 9 16382 6896)))) (.node 4 (.node 6 (.node 12 (.leaf 1 6 16382 2976) (.leaf 7 8 16382 7072)) (.node 12 (.leaf 7 8 16382 3040) (.leaf 6 8 16382 7136))) (.node 6 (.node 12 (.leaf 1 10 16382 2992) (.leaf 3 10 16382 7088)) (.node 12 (.leaf 3 10 16382 3056) (.leaf 6 8 16382 7152))))) (.node 8 (.node 4 (.node 6 (.leaf 6 10 12286 10912) (.leaf 6 7 12286 10976)) (.node 6 (.node 12 (.leaf 1 10 16382 10928) (.leaf 6 8 16382 15024)) (.leaf 6 13 12286 10992))) (.node 4 (.node 6 (.node 12 (.leaf 1 6 16382 11168) (.leaf 7 8 16382 15264)) (.node 12 (.leaf 7 8 16382 11232) (.leaf 6 8 16382 15328))) (.node 6 (.node 12 (.leaf 1 10 16382 11184) (.leaf 8 13 16382 15280)) (.node 12 (.leaf 8 13 16382 11248) (.leaf 6 8 16382 15344)))))))

theorem g_0010011 : Tree.Good D 3726 2688 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0010011 _ _ (by decide +kernel)

def t_001010 : Tree.T := (.leaf 2 7 1678 132)

theorem g_001010 : Tree.Good D 1678 132 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_001010 _ _ (by decide +kernel)

def t_0010110 : Tree.T := (.node 5 (.node 13 (.leaf 10 13 11950 644) (.leaf 7 13 11950 8836)) (.leaf 1 3 3758 676))

theorem g_0010110 : Tree.Good D 3726 644 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0010110 _ _ (by decide +kernel)

def t_0010111 : Tree.T := (.leaf 2 11 3726 2692)

theorem g_0010111 : Tree.Good D 3726 2692 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0010111 _ _ (by decide +kernel)

def t_0011000 : Tree.T := (.leaf 2 11 3726 130)

theorem g_0011000 : Tree.Good D 3726 130 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0011000 _ _ (by decide +kernel)

def t_0011001 : Tree.T := (.node 5 (.node 13 (.leaf 2 13 11950 2178) (.leaf 11 13 11950 10370)) (.node 13 (.node 8 (.leaf 3 9 12206 2210) (.node 4 (.node 6 (.node 12 (.leaf 1 7 16382 2466) (.leaf 8 11 16382 6562)) (.node 12 (.leaf 1 6 16382 2530) (.leaf 7 8 16382 6626))) (.node 6 (.node 12 (.leaf 2 3 16382 2482) (.leaf 1 7 16382 6578)) (.node 12 (.leaf 1 7 16382 2546) (.node 0 (.leaf 6 12 16383 6642) (.leaf 8 12 16383 6643)))))) (.node 8 (.node 4 (.node 6 (.leaf 6 10 12286 10402) (.leaf 6 7 12286 10466)) (.node 6 (.node 12 (.leaf 2 3 16382 10418) (.leaf 1 7 16382 14514)) (.node 12 (.leaf 1 7 16382 10482) (.node 0 (.leaf 6 12 16383 14578) (.leaf 12 13 16383 14579))))) (.node 4 (.node 6 (.node 12 (.leaf 1 7 16382 10658) (.leaf 8 11 16382 14754)) (.node 12 (.leaf 1 6 16382 10722) (.leaf 7 8 16382 14818))) (.node 6 (.node 12 (.leaf 4 5 16382 10674) (.leaf 1 7 16382 14770)) (.node 12 (.leaf 1 7 16382 10738) (.node 0 (.leaf 6 12 16383 14834) (.leaf 8 12 16383 14835))))))))

theorem g_0011001 : Tree.Good D 3726 2178 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0011001 _ _ (by decide +kernel)

def t_0011010 : Tree.T := (.leaf 2 11 3726 642)

theorem g_0011010 : Tree.Good D 3726 642 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0011010 _ _ (by decide +kernel)

def t_0011011 : Tree.T := (.node 5 (.node 13 (.node 8 (.leaf 1 9 12206 2690) (.node 4 (.node 6 (.node 12 (.leaf 1 7 16382 2946) (.leaf 7 8 16382 7042)) (.node 12 (.leaf 1 6 16382 3010) (.leaf 6 8 16382 7106))) (.node 6 (.node 12 (.leaf 3 10 16382 2962) (.leaf 1 7 16382 7058)) (.node 12 (.leaf 1 7 16382 3026) (.leaf 6 8 16382 7122))))) (.node 8 (.node 4 (.node 6 (.leaf 6 10 12286 10882) (.leaf 6 7 12286 10946)) (.node 6 (.node 12 (.leaf 3 10 16382 10898) (.leaf 6 8 16382 14994)) (.node 12 (.leaf 1 7 16382 10962) (.node 0 (.leaf 6 12 16383 15058) (.leaf 0 9 16383 15059))))) (.node 4 (.node 6 (.node 12 (.leaf 1 7 16382 11138) (.leaf 7 8 16382 15234)) (.node 12 (.leaf 1 6 16382 11202) (.leaf 6 8 16382 15298))) (.node 6 (.node 12 (.leaf 3 10 16382 11154) (.leaf 1 7 16382 15250)) (.node 12 (.leaf 1 7 16382 11218) (.leaf 6 8 16382 15314)))))) (.node 13 (.node 8 (.node 4 (.node 6 (.leaf 6 10 12286 2722) (.leaf 6 7 12286 2786)) (.node 6 (.node 12 (.leaf 9 11 16382 2738) (.leaf 1 7 16382 6834)) (.node 12 (.leaf 1 7 16382 2802) (.leaf 7 9 16382 6898)))) (.leaf 1 9 12206 2978)) (.node 8 (.leaf 1 9 12206 10914) (.node 4 (.node 6 (.node 12 (.leaf 1 7 16382 11170) (.leaf 3 6 16382 15266)) (.node 12 (.leaf 1 6 16382 11234) (.leaf 7 8 16382 15330))) (.node 6 (.node 12 (.leaf 4 5 16382 11186) (.leaf 1 7 16382 15282)) (.node 12 (.leaf 1 7 16382 11250) (.node 0 (.leaf 6 12 16383 15346) (.leaf 0 9 16383 15347))))))))

theorem g_0011011 : Tree.Good D 3726 2690 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0011011 _ _ (by decide +kernel)

def t_0011100 : Tree.T := (.node 5 (.node 13 (.leaf 11 13 11950 134) (.leaf 2 13 11950 8326)) (.node 13 (.node 8 (.node 4 (.node 6 (.leaf 6 10 12286 166) (.leaf 6 7 12286 230)) (.node 6 (.node 12 (.leaf 3 10 16382 182) (.leaf 1 7 16382 4278)) (.node 12 (.leaf 1 7 16382 246) (.node 0 (.leaf 6 12 16383 4342) (.leaf 1 5 16383 4343))))) (.leaf 3 9 12206 422)) (.node 8 (.leaf 3 9 12206 8358) (.node 4 (.node 6 (.node 12 (.leaf 1 7 16382 8614) (.leaf 2 8 16382 12710)) (.node 12 (.leaf 1 6 16382 8678) (.leaf 7 8 16382 12774))) (.node 6 (.node 12 (.leaf 4 5 16382 8630) (.leaf 1 7 16382 12726)) (.node 12 (.leaf 1 7 16382 8694) (.node 0 (.leaf 6 12 16383 12790) (.leaf 8 12 16383 12791))))))))

theorem g_0011100 : Tree.Good D 3726 134 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0011100 _ _ (by decide +kernel)

def t_0011101 : Tree.T := (.leaf 2 11 3726 2182)

theorem g_0011101 : Tree.Good D 3726 2182 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0011101 _ _ (by decide +kernel)

def t_0011110 : Tree.T := (.node 5 (.node 13 (.node 8 (.leaf 1 9 12206 646) (.node 4 (.node 6 (.node 12 (.leaf 1 7 16382 902) (.leaf 7 8 16382 4998)) (.node 12 (.leaf 1 6 16382 966) (.leaf 6 8 16382 5062))) (.node 6 (.node 12 (.leaf 7 9 16382 918) (.leaf 1 7 16382 5014)) (.node 12 (.leaf 1 7 16382 982) (.leaf 6 8 16382 5078))))) (.node 8 (.node 4 (.node 6 (.leaf 6 10 12286 8838) (.leaf 6 7 12286 8902)) (.node 6 (.node 12 (.leaf 1 13 16382 8854) (.leaf 6 8 16382 12950)) (.node 12 (.leaf 1 7 16382 8918) (.node 0 (.leaf 6 12 16383 13014) (.leaf 0 9 16383 13015))))) (.node 4 (.node 6 (.node 12 (.leaf 1 7 16382 9094) (.leaf 7 8 16382 13190)) (.node 12 (.leaf 1 6 16382 9158) (.leaf 6 8 16382 13254))) (.node 6 (.node 12 (.leaf 1 13 16382 9110) (.leaf 1 7 16382 13206)) (.node 12 (.leaf 1 7 16382 9174) (.leaf 6 8 16382 13270)))))) (.node 13 (.node 8 (.node 4 (.node 6 (.leaf 6 10 12286 678) (.leaf 6 7 12286 742)) (.node 6 (.node 12 (.leaf 3 10 16382 694) (.leaf 1 7 16382 4790)) (.node 12 (.leaf 1 7 16382 758) (.leaf 7 9 16382 4854)))) (.leaf 1 9 12206 934)) (.node 8 (.leaf 1 9 12206 8870) (.node 4 (.node 6 (.node 12 (.leaf 1 7 16382 9126) (.node 0 (.leaf 1 12 16383 13222) (.leaf 7 12 16383 13223))) (.node 12 (.leaf 1 6 16382 9190) (.leaf 7 8 16382 13286))) (.node 6 (.node 12 (.leaf 4 5 16382 9142) (.leaf 1 7 16382 13238)) (.node 12 (.leaf 1 7 16382 9206) (.node 0 (.leaf 6 12 16383 13302) (.leaf 0 9 16383 13303))))))))

theorem g_0011110 : Tree.Good D 3726 646 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0011110 _ _ (by decide +kernel)

def t_0011111 : Tree.T := (.leaf 2 11 3726 2694)

theorem g_0011111 : Tree.Good D 3726 2694 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0011111 _ _ (by decide +kernel)

def t_010000 : Tree.T := (.leaf 2 7 1678 1024)

theorem g_010000 : Tree.Good D 1678 1024 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_010000 _ _ (by decide +kernel)

def t_0100010 : Tree.T := (.leaf 2 11 3726 1536)

theorem g_0100010 : Tree.Good D 3726 1536 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0100010 _ _ (by decide +kernel)

def t_0100011 : Tree.T := (.node 5 (.node 13 (.leaf 7 13 11950 3584) (.leaf 10 13 11950 11776)) (.node 13 (.node 8 (.node 4 (.leaf 3 8 12222 3616) (.node 6 (.leaf 6 13 12286 3632) (.node 12 (.leaf 8 13 16382 3696) (.leaf 3 7 16382 7792)))) (.node 4 (.node 6 (.node 12 (.leaf 1 6 16382 3872) (.leaf 3 7 16382 7968)) (.node 12 (.leaf 3 7 16382 3936) (.leaf 6 8 16382 8032))) (.node 6 (.node 12 (.leaf 1 7 16382 3888) (.leaf 2 3 16382 7984)) (.node 12 (.leaf 2 3 16382 3952) (.leaf 6 8 16382 8048))))) (.node 8 (.node 4 (.leaf 3 8 12222 11808) (.node 6 (.node 12 (.leaf 1 7 16382 11824) (.leaf 6 8 16382 15920)) (.leaf 6 13 12286 11888))) (.node 4 (.node 6 (.node 12 (.leaf 1 6 16382 12064) (.leaf 3 7 16382 16160)) (.node 12 (.leaf 3 7 16382 12128) (.leaf 6 8 16382 16224))) (.node 6 (.node 12 (.leaf 1 7 16382 12080) (.leaf 8 13 16382 16176)) (.node 12 (.leaf 8 13 16382 12144) (.leaf 6 8 16382 16240)))))))

theorem g_0100011 : Tree.Good D 3726 3584 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0100011 _ _ (by decide +kernel)

def t_010010 : Tree.T := (.leaf 2 10 1678 1028)

theorem g_010010 : Tree.Good D 1678 1028 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_010010 _ _ (by decide +kernel)

def t_0100110 : Tree.T := (.node 5 (.leaf 1 3 3758 1540) (.node 13 (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 1572) (.leaf 6 10 12286 1636)) (.node 6 (.leaf 6 13 12286 1588) (.node 12 (.leaf 8 13 16382 1652) (.leaf 9 10 16382 5748)))) (.node 4 (.node 6 (.node 12 (.leaf 3 7 16382 1828) (.leaf 8 10 16382 5924)) (.node 12 (.leaf 8 10 16382 1892) (.leaf 6 8 16382 5988))) (.node 6 (.node 12 (.leaf 1 7 16382 1844) (.leaf 3 7 16382 5940)) (.node 12 (.leaf 3 7 16382 1908) (.leaf 6 8 16382 6004))))) (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 9764) (.leaf 6 10 12286 9828)) (.node 6 (.node 12 (.leaf 1 7 16382 9780) (.leaf 6 8 16382 13876)) (.leaf 6 13 12286 9844))) (.node 4 (.node 6 (.node 12 (.leaf 3 7 16382 10020) (.leaf 8 10 16382 14116)) (.node 12 (.leaf 8 10 16382 10084) (.leaf 6 8 16382 14180))) (.node 6 (.node 12 (.leaf 1 7 16382 10036) (.leaf 8 13 16382 14132)) (.node 12 (.leaf 8 13 16382 10100) (.leaf 6 8 16382 14196)))))))

theorem g_0100110 : Tree.Good D 3726 1540 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0100110 _ _ (by decide +kernel)

def t_0100111 : Tree.T := (.leaf 2 11 3726 3588)

theorem g_0100111 : Tree.Good D 3726 3588 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0100111 _ _ (by decide +kernel)

def t_0101000 : Tree.T := (.leaf 2 11 3726 1026)

theorem g_0101000 : Tree.Good D 3726 1026 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0101000 _ _ (by decide +kernel)

def t_0101001 : Tree.T := (.node 5 (.node 13 (.leaf 2 13 11950 3074) (.leaf 11 13 11950 11266)) (.node 13 (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 3106) (.leaf 6 10 12286 3170)) (.node 6 (.node 12 (.leaf 1 11 16382 3122) (.leaf 8 13 16382 7218)) (.node 12 (.leaf 8 13 16382 3186) (.leaf 3 7 16382 7282)))) (.node 4 (.node 6 (.node 12 (.leaf 1 10 16382 3362) (.leaf 3 7 16382 7458)) (.node 12 (.leaf 3 7 16382 3426) (.leaf 8 10 16382 7522))) (.node 6 (.node 12 (.leaf 1 11 16382 3378) (.leaf 1 10 16382 7474)) (.node 12 (.leaf 1 10 16382 3442) (.leaf 3 7 16382 7538))))) (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 11298) (.leaf 6 10 12286 11362)) (.node 6 (.node 12 (.leaf 1 11 16382 11314) (.leaf 1 10 16382 15410)) (.node 12 (.leaf 1 10 16382 11378) (.leaf 3 7 16382 15474)))) (.node 4 (.node 6 (.node 12 (.leaf 1 10 16382 11554) (.leaf 3 7 16382 15650)) (.node 12 (.leaf 3 7 16382 11618) (.leaf 8 10 16382 15714))) (.node 6 (.node 12 (.leaf 4 5 16382 11570) (.leaf 8 13 16382 15666)) (.node 12 (.leaf 8 13 16382 11634) (.leaf 3 7 16382 15730)))))))

theorem g_0101001 : Tree.Good D 3726 3074 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0101001 _ _ (by decide +kernel)

def t_0101010 : Tree.T := (.leaf 2 11 3726 1538)

theorem g_0101010 : Tree.Good D 3726 1538 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0101010 _ _ (by decide +kernel)

def t_0101011 : Tree.T := (.node 5 (.node 13 (.node 8 (.leaf 1 9 12206 3586) (.node 4 (.node 6 (.node 12 (.leaf 3 7 16382 3842) (.leaf 8 10 16382 7938)) (.node 12 (.leaf 8 10 16382 3906) (.leaf 6 8 16382 8002))) (.node 6 (.node 12 (.leaf 3 13 16382 3858) (.leaf 3 7 16382 7954)) (.node 12 (.leaf 3 7 16382 3922) (.leaf 6 8 16382 8018))))) (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 11778) (.leaf 6 10 12286 11842)) (.node 6 (.node 12 (.leaf 1 13 16382 11794) (.leaf 6 8 16382 15890)) (.node 12 (.leaf 3 7 16382 11858) (.node 0 (.leaf 6 12 16383 15954) (.leaf 0 9 16383 15955))))) (.node 4 (.node 6 (.node 12 (.leaf 8 13 16382 12034) (.leaf 8 10 16382 16130)) (.node 12 (.leaf 8 10 16382 12098) (.leaf 6 8 16382 16194))) (.node 6 (.node 12 (.leaf 1 13 16382 12050) (.leaf 3 7 16382 16146)) (.node 12 (.leaf 3 7 16382 12114) (.leaf 6 8 16382 16210)))))) (.node 13 (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 3618) (.leaf 6 10 12286 3682)) (.node 6 (.node 12 (.leaf 2 3 16382 3634) (.leaf 8 13 16382 7730)) (.node 12 (.leaf 8 13 16382 3698) (.leaf 3 7 16382 7794)))) (.leaf 1 9 12206 3874)) (.node 8 (.leaf 1 9 12206 11810) (.node 4 (.node 6 (.node 12 (.leaf 1 10 16382 12066) (.leaf 3 7 16382 16162)) (.node 12 (.leaf 3 7 16382 12130) (.leaf 8 10 16382 16226))) (.node 6 (.node 12 (.leaf 4 5 16382 12082) (.leaf 8 13 16382 16178)) (.node 12 (.leaf 8 13 16382 12146) (.leaf 3 7 16382 16242)))))))

theorem g_0101011 : Tree.Good D 3726 3586 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0101011 _ _ (by decide +kernel)

def t_0101100 : Tree.T := (.node 5 (.node 13 (.leaf 11 13 11950 1030) (.leaf 2 13 11950 9222)) (.node 13 (.node 8 (.leaf 3 9 12206 1062) (.node 4 (.node 6 (.node 12 (.leaf 3 7 16382 1318) (.leaf 3 6 16382 5414)) (.node 12 (.leaf 1 6 16382 1382) (.leaf 8 10 16382 5478))) (.node 6 (.node 12 (.leaf 1 2 16382 1334) (.leaf 3 7 16382 5430)) (.node 12 (.leaf 3 7 16382 1398) (.node 0 (.leaf 6 12 16383 5494) (.leaf 8 12 16383 5495)))))) (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 9254) (.leaf 6 10 12286 9318)) (.node 6 (.node 12 (.leaf 1 2 16382 9270) (.leaf 3 7 16382 13366)) (.node 12 (.leaf 3 7 16382 9334) (.node 0 (.leaf 6 12 16383 13430) (.leaf 12 13 16383 13431))))) (.node 4 (.node 6 (.node 12 (.leaf 3 7 16382 9510) (.leaf 3 6 16382 13606)) (.node 12 (.leaf 1 6 16382 9574) (.leaf 8 10 16382 13670))) (.node 6 (.node 12 (.leaf 4 5 16382 9526) (.leaf 8 13 16382 13622)) (.node 12 (.leaf 8 13 16382 9590) (.node 0 (.leaf 6 12 16383 13686) (.leaf 8 12 16383 13687))))))))

theorem g_0101100 : Tree.Good D 3726 1030 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0101100 _ _ (by decide +kernel)

def t_0101101 : Tree.T := (.leaf 2 11 3726 3078)

theorem g_0101101 : Tree.Good D 3726 3078 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0101101 _ _ (by decide +kernel)

def t_0101110 : Tree.T := (.node 5 (.node 13 (.node 8 (.leaf 1 9 12206 1542) (.node 4 (.node 6 (.node 12 (.leaf 1 10 16382 1798) (.leaf 8 10 16382 5894)) (.node 12 (.leaf 8 10 16382 1862) (.leaf 6 8 16382 5958))) (.node 6 (.node 12 (.leaf 3 7 16382 1814) (.leaf 1 10 16382 5910)) (.node 12 (.leaf 1 10 16382 1878) (.leaf 6 8 16382 5974))))) (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 9734) (.leaf 6 10 12286 9798)) (.node 6 (.node 12 (.leaf 3 7 16382 9750) (.leaf 6 8 16382 13846)) (.node 12 (.leaf 1 10 16382 9814) (.node 0 (.leaf 6 12 16383 13910) (.leaf 0 9 16383 13911))))) (.node 4 (.node 6 (.node 12 (.leaf 8 13 16382 9990) (.leaf 8 10 16382 14086)) (.node 12 (.leaf 8 10 16382 10054) (.leaf 6 8 16382 14150))) (.node 6 (.node 12 (.leaf 3 7 16382 10006) (.leaf 1 10 16382 14102)) (.node 12 (.leaf 1 10 16382 10070) (.leaf 6 8 16382 14166)))))) (.node 13 (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 1574) (.leaf 6 10 12286 1638)) (.node 6 (.node 12 (.leaf 2 9 16382 1590) (.leaf 8 13 16382 5686)) (.node 12 (.leaf 8 13 16382 1654) (.leaf 9 10 16382 5750)))) (.leaf 1 9 12206 1830)) (.node 8 (.leaf 1 9 12206 9766) (.node 4 (.node 6 (.node 12 (.leaf 3 7 16382 10022) (.leaf 3 6 16382 14118)) (.node 12 (.leaf 1 6 16382 10086) (.leaf 8 10 16382 14182))) (.node 6 (.node 12 (.leaf 4 5 16382 10038) (.leaf 8 13 16382 14134)) (.node 12 (.leaf 8 13 16382 10102) (.node 0 (.leaf 6 12 16383 14198) (.leaf 0 9 16383 14199))))))))

theorem g_0101110 : Tree.Good D 3726 1542 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0101110 _ _ (by decide +kernel)

def t_0101111 : Tree.T := (.leaf 2 11 3726 3590)

theorem g_0101111 : Tree.Good D 3726 3590 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0101111 _ _ (by decide +kernel)

def t_011 : Tree.T := (.leaf 7 10 1160 1152)

theorem g_011 : Tree.Good D 1160 1152 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_011 _ _ (by decide +kernel)

def t_100000 : Tree.T := (.leaf 2 7 1678 8)

theorem g_100000 : Tree.Good D 1678 8 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_100000 _ _ (by decide +kernel)

def t_100001 : Tree.T := (.leaf 2 10 1678 520)

theorem g_100001 : Tree.Good D 1678 520 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_100001 _ _ (by decide +kernel)

def t_1000100 : Tree.T := (.leaf 10 11 3726 12)

theorem g_1000100 : Tree.Good D 3726 12 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1000100 _ _ (by decide +kernel)

def t_1000101 : Tree.T := (.node 5 (.node 13 (.leaf 10 13 11950 2060) (.leaf 11 13 11950 10252)) (.node 13 (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 2092) (.leaf 2 6 12286 2156)) (.node 6 (.node 12 (.leaf 1 10 16382 2108) (.leaf 1 7 16382 6204)) (.node 12 (.leaf 1 7 16382 2172) (.leaf 2 3 16382 6268)))) (.leaf 1 9 12206 2348)) (.node 8 (.leaf 1 9 12206 10284) (.node 4 (.node 6 (.node 12 (.leaf 1 7 16382 10540) (.leaf 1 6 16382 14636)) (.node 12 (.leaf 8 11 16382 10604) (.leaf 3 6 16382 14700))) (.node 6 (.node 12 (.leaf 1 10 16382 10556) (.leaf 1 7 16382 14652)) (.node 12 (.leaf 1 7 16382 10620) (.leaf 2 3 16382 14716)))))))

theorem g_1000101 : Tree.Good D 3726 2060 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1000101 _ _ (by decide +kernel)

def t_1000110 : Tree.T := (.node 5 (.node 13 (.leaf 10 13 11950 524) (.leaf 2 13 11950 8716)) (.node 13 (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 556) (.node 12 (.leaf 8 10 16382 620) (.leaf 7 8 16382 4716))) (.node 6 (.node 12 (.leaf 1 10 16382 572) (.leaf 1 7 16382 4668)) (.node 12 (.leaf 1 7 16382 636) (.leaf 2 9 16382 4732)))) (.leaf 3 9 12206 812)) (.node 8 (.leaf 3 9 12206 8748) (.node 4 (.node 6 (.node 12 (.leaf 1 7 16382 9004) (.leaf 1 6 16382 13100)) (.node 12 (.leaf 2 8 16382 9068) (.leaf 3 6 16382 13164))) (.node 6 (.node 12 (.leaf 1 10 16382 9020) (.leaf 1 7 16382 13116)) (.node 12 (.leaf 1 7 16382 9084) (.node 0 (.leaf 6 12 16383 13180) (.leaf 0 9 16383 13181))))))))

theorem g_1000110 : Tree.Good D 3726 524 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1000110 _ _ (by decide +kernel)

def t_1000111 : Tree.T := (.node 5 (.node 13 (.leaf 10 13 11950 2572) (.leaf 2 13 11950 10764)) (.node 13 (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 2604) (.node 12 (.leaf 8 10 16382 2668) (.leaf 7 8 16382 6764))) (.node 6 (.node 12 (.leaf 1 10 16382 2620) (.leaf 1 7 16382 6716)) (.node 12 (.leaf 1 7 16382 2684) (.leaf 2 9 16382 6780)))) (.leaf 3 9 12206 2860)) (.node 8 (.leaf 3 9 12206 10796) (.node 4 (.node 6 (.node 12 (.leaf 1 7 16382 11052) (.leaf 1 6 16382 15148)) (.node 12 (.leaf 2 8 16382 11116) (.leaf 3 6 16382 15212))) (.node 6 (.node 12 (.leaf 1 10 16382 11068) (.leaf 1 7 16382 15164)) (.node 12 (.leaf 1 7 16382 11132) (.leaf 5 12 16382 15228)))))))

theorem g_1000111 : Tree.Good D 3726 2572 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1000111 _ _ (by decide +kernel)

def t_100100 : Tree.T := (.leaf 2 10 1678 10)

theorem g_100100 : Tree.Good D 1678 10 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_100100 _ _ (by decide +kernel)

def t_1001010 : Tree.T := (.node 5 (.leaf 1 3 3758 522) (.node 13 (.node 8 (.leaf 3 9 12206 554) (.leaf 1 9 12206 810)) (.node 8 (.leaf 1 9 12206 8746) (.node 4 (.node 6 (.node 12 (.node 0 (.leaf 6 12 16383 9002) (.leaf 7 12 16383 9003)) (.node 0 (.leaf 0 6 16383 13098) (.leaf 1 12 16383 13099))) (.node 12 (.leaf 6 9 16382 9066) (.leaf 1 6 16382 13162))) (.node 6 (.node 12 (.leaf 4 5 16382 9018) (.leaf 8 13 16382 13114)) (.node 12 (.leaf 8 13 16382 9082) (.node 0 (.leaf 6 12 16383 13178) (.leaf 0 1 16383 13179))))))))

theorem g_1001010 : Tree.Good D 3726 522 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1001010 _ _ (by decide +kernel)

def t_1001011 : Tree.T := (.node 5 (.leaf 1 3 3758 2570) (.node 13 (.node 8 (.leaf 3 9 12206 2602) (.leaf 1 9 12206 2858)) (.node 8 (.leaf 1 9 12206 10794) (.node 4 (.node 6 (.node 12 (.leaf 8 11 16382 11050) (.node 0 (.leaf 9 12 16383 15146) (.leaf 0 9 16383 15147))) (.node 12 (.leaf 6 9 16382 11114) (.leaf 1 6 16382 15210))) (.node 6 (.node 12 (.leaf 4 5 16382 11066) (.leaf 8 13 16382 15162)) (.node 12 (.leaf 8 13 16382 11130) (.node 0 (.leaf 6 12 16383 15226) (.leaf 0 9 16383 15227))))))))

theorem g_1001011 : Tree.Good D 3726 2570 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1001011 _ _ (by decide +kernel)

def t_1001100 : Tree.T := (.node 5 (.node 13 (.leaf 11 13 11950 14) (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 8206) (.node 12 (.leaf 8 10 16382 8270) (.leaf 7 8 16382 12366))) (.node 6 (.node 12 (.leaf 2 3 16382 8222) (.leaf 1 2 16382 12318)) (.node 12 (.leaf 1 2 16382 8286) (.node 0 (.leaf 6 12 16383 12382) (.leaf 0 3 16383 12383))))) (.node 4 (.node 6 (.node 12 (.leaf 8 13 16382 8462) (.leaf 2 8 16382 12558)) (.node 12 (.leaf 3 6 16382 8526) (.leaf 1 6 16382 12622))) (.node 6 (.node 12 (.leaf 2 3 16382 8478) (.leaf 1 2 16382 12574)) (.node 12 (.leaf 1 2 16382 8542) (.node 0 (.leaf 6 12 16383 12638) (.leaf 8 12 16383 12639))))))) (.leaf 1 3 3758 46))

theorem g_1001100 : Tree.Good D 3726 14 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1001100 _ _ (by decide +kernel)

def t_1001101 : Tree.T := (.node 5 (.node 13 (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 2062) (.node 12 (.leaf 8 10 16382 2126) (.leaf 7 8 16382 6222))) (.node 6 (.node 12 (.leaf 2 3 16382 2078) (.leaf 1 2 16382 6174)) (.node 12 (.leaf 1 2 16382 2142) (.node 0 (.leaf 6 12 16383 6238) (.leaf 0 3 16383 6239))))) (.node 4 (.node 6 (.node 12 (.leaf 8 11 16382 2318) (.leaf 2 8 16382 6414)) (.node 12 (.leaf 3 6 16382 2382) (.leaf 1 6 16382 6478))) (.node 6 (.node 12 (.leaf 2 3 16382 2334) (.leaf 1 2 16382 6430)) (.node 12 (.leaf 1 2 16382 2398) (.node 0 (.leaf 6 12 16383 6494) (.leaf 8 12 16383 6495)))))) (.leaf 11 13 11950 10254)) (.leaf 1 3 3758 2094))

theorem g_1001101 : Tree.Good D 3726 2062 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1001101 _ _ (by decide +kernel)

def t_1001110 : Tree.T := (.node 5 (.node 13 (.node 8 (.leaf 1 9 12206 526) (.leaf 3 9 12206 782)) (.leaf 2 13 11950 8718)) (.leaf 1 3 3758 558))

theorem g_1001110 : Tree.Good D 3726 526 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1001110 _ _ (by decide +kernel)

def t_1001111 : Tree.T := (.node 5 (.node 13 (.node 8 (.leaf 1 9 12206 2574) (.leaf 3 9 12206 2830)) (.leaf 2 13 11950 10766)) (.leaf 1 3 3758 2606))

theorem g_1001111 : Tree.Good D 3726 2574 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1001111 _ _ (by decide +kernel)

def t_1010000 : Tree.T := (.leaf 10 11 3726 136)

theorem g_1010000 : Tree.Good D 3726 136 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1010000 _ _ (by decide +kernel)

def t_1010001 : Tree.T := (.node 5 (.node 13 (.leaf 10 13 11950 2184) (.leaf 11 13 11950 10376)) (.node 13 (.node 8 (.node 4 (.node 6 (.leaf 2 6 12286 2216) (.leaf 6 7 12286 2280)) (.node 6 (.node 12 (.leaf 4 5 16382 2232) (.leaf 8 13 16382 6328)) (.node 12 (.leaf 8 13 16382 2296) (.leaf 3 7 16382 6392)))) (.leaf 1 9 12206 2472)) (.node 8 (.leaf 1 9 12206 10408) (.node 4 (.node 6 (.node 12 (.leaf 1 6 16382 10664) (.leaf 3 7 16382 14760)) (.node 12 (.leaf 3 7 16382 10728) (.leaf 7 8 16382 14824))) (.node 6 (.node 12 (.leaf 1 2 16382 10680) (.leaf 8 13 16382 14776)) (.node 12 (.leaf 8 13 16382 10744) (.leaf 3 7 16382 14840)))))))

theorem g_1010001 : Tree.Good D 3726 2184 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1010001 _ _ (by decide +kernel)

def t_101001 : Tree.T := (.leaf 2 10 1678 648)

theorem g_101001 : Tree.Good D 1678 648 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_101001 _ _ (by decide +kernel)

def t_101010 : Tree.T := (.leaf 2 7 1678 140)

theorem g_101010 : Tree.Good D 1678 140 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_101010 _ _ (by decide +kernel)

def t_1010110 : Tree.T := (.node 5 (.node 13 (.leaf 10 13 11950 652) (.leaf 2 13 11950 8844)) (.node 13 (.node 8 (.node 4 (.node 6 (.node 12 (.leaf 3 7 16382 684) (.leaf 8 10 16382 4780)) (.leaf 6 7 12286 748)) (.node 6 (.node 12 (.leaf 4 5 16382 700) (.leaf 8 13 16382 4796)) (.node 12 (.leaf 8 13 16382 764) (.leaf 7 9 16382 4860)))) (.leaf 3 9 12206 940)) (.node 8 (.leaf 3 9 12206 8876) (.node 4 (.node 6 (.node 12 (.leaf 3 7 16382 9132) (.leaf 2 8 16382 13228)) (.node 12 (.leaf 3 6 16382 9196) (.leaf 7 8 16382 13292))) (.node 6 (.node 12 (.leaf 2 3 16382 9148) (.leaf 8 13 16382 13244)) (.node 12 (.leaf 8 13 16382 9212) (.leaf 5 12 16382 13308)))))))

theorem g_1010110 : Tree.Good D 3726 652 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1010110 _ _ (by decide +kernel)

def t_1010111 : Tree.T := (.node 5 (.node 13 (.leaf 10 13 11950 2700) (.leaf 2 13 11950 10892)) (.node 13 (.node 8 (.node 4 (.node 6 (.node 12 (.leaf 3 7 16382 2732) (.leaf 8 10 16382 6828)) (.leaf 6 7 12286 2796)) (.node 6 (.node 12 (.leaf 4 5 16382 2748) (.leaf 8 13 16382 6844)) (.node 12 (.leaf 8 13 16382 2812) (.leaf 7 9 16382 6908)))) (.leaf 3 9 12206 2988)) (.node 8 (.leaf 3 9 12206 10924) (.node 4 (.node 6 (.node 12 (.leaf 3 7 16382 11180) (.leaf 2 8 16382 15276)) (.node 12 (.leaf 3 6 16382 11244) (.leaf 7 8 16382 15340))) (.node 6 (.node 12 (.leaf 2 3 16382 11196) (.leaf 8 13 16382 15292)) (.node 12 (.leaf 8 13 16382 11260) (.node 0 (.leaf 6 12 16383 15356) (.leaf 8 12 16383 15357))))))))

theorem g_1010111 : Tree.Good D 3726 2700 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1010111 _ _ (by decide +kernel)

def t_101100 : Tree.T := (.leaf 2 10 1678 138)

theorem g_101100 : Tree.Good D 1678 138 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_101100 _ _ (by decide +kernel)

def t_1011010 : Tree.T := (.node 5 (.leaf 1 3 3758 650) (.node 13 (.node 8 (.leaf 3 9 12206 682) (.leaf 1 9 12206 938)) (.node 8 (.leaf 1 9 12206 8874) (.node 4 (.node 6 (.node 12 (.leaf 1 7 16382 9130) (.leaf 3 7 16382 13226)) (.node 12 (.leaf 3 7 16382 9194) (.leaf 3 6 16382 13290))) (.node 6 (.node 12 (.leaf 4 5 16382 9146) (.leaf 1 7 16382 13242)) (.node 12 (.leaf 1 7 16382 9210) (.leaf 3 7 16382 13306)))))))

theorem g_1011010 : Tree.Good D 3726 650 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1011010 _ _ (by decide +kernel)

def t_1011011 : Tree.T := (.node 5 (.leaf 1 3 3758 2698) (.node 13 (.node 8 (.leaf 3 9 12206 2730) (.leaf 1 9 12206 2986)) (.node 8 (.leaf 1 9 12206 10922) (.node 4 (.node 6 (.node 12 (.leaf 1 7 16382 11178) (.leaf 3 7 16382 15274)) (.node 12 (.leaf 3 7 16382 11242) (.leaf 3 6 16382 15338))) (.node 6 (.node 12 (.leaf 4 5 16382 11194) (.leaf 1 7 16382 15290)) (.node 12 (.leaf 1 7 16382 11258) (.leaf 3 7 16382 15354)))))))

theorem g_1011011 : Tree.Good D 3726 2698 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1011011 _ _ (by decide +kernel)

def t_1011100 : Tree.T := (.node 5 (.node 13 (.leaf 11 13 11950 142) (.node 8 (.node 4 (.node 6 (.node 12 (.leaf 1 7 16382 8334) (.leaf 8 10 16382 12430)) (.leaf 6 7 12286 8398)) (.node 6 (.node 12 (.leaf 3 7 16382 8350) (.leaf 1 7 16382 12446)) (.node 12 (.leaf 1 7 16382 8414) (.node 0 (.leaf 6 12 16383 12510) (.leaf 0 3 16383 12511))))) (.node 4 (.node 6 (.node 12 (.leaf 1 7 16382 8590) (.leaf 2 8 16382 12686)) (.node 12 (.leaf 1 6 16382 8654) (.leaf 7 8 16382 12750))) (.node 6 (.node 12 (.leaf 3 7 16382 8606) (.leaf 1 7 16382 12702)) (.node 12 (.leaf 1 7 16382 8670) (.node 0 (.leaf 6 12 16383 12766) (.leaf 8 12 16383 12767))))))) (.leaf 1 3 3758 174))

theorem g_1011100 : Tree.Good D 3726 142 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1011100 _ _ (by decide +kernel)

def t_1011101 : Tree.T := (.node 5 (.node 13 (.node 8 (.node 4 (.node 6 (.node 12 (.leaf 1 7 16382 2190) (.leaf 8 10 16382 6286)) (.leaf 6 7 12286 2254)) (.node 6 (.node 12 (.leaf 3 7 16382 2206) (.leaf 1 7 16382 6302)) (.node 12 (.leaf 1 7 16382 2270) (.node 0 (.leaf 6 12 16383 6366) (.leaf 0 3 16383 6367))))) (.node 4 (.node 6 (.node 12 (.leaf 1 7 16382 2446) (.leaf 2 8 16382 6542)) (.node 12 (.leaf 1 6 16382 2510) (.leaf 7 8 16382 6606))) (.node 6 (.node 12 (.leaf 3 7 16382 2462) (.leaf 1 7 16382 6558)) (.node 12 (.leaf 1 7 16382 2526) (.node 0 (.leaf 6 12 16383 6622) (.leaf 8 12 16383 6623)))))) (.leaf 11 13 11950 10382)) (.leaf 1 3 3758 2222))

theorem g_1011101 : Tree.Good D 3726 2190 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1011101 _ _ (by decide +kernel)

def t_1011110 : Tree.T := (.node 5 (.node 13 (.node 8 (.leaf 1 9 12206 654) (.leaf 3 9 12206 910)) (.leaf 2 13 11950 8846)) (.leaf 1 3 3758 686))

theorem g_1011110 : Tree.Good D 3726 654 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1011110 _ _ (by decide +kernel)

def t_1011111 : Tree.T := (.node 5 (.node 13 (.node 8 (.leaf 1 9 12206 2702) (.leaf 3 9 12206 2958)) (.leaf 2 13 11950 10894)) (.leaf 1 3 3758 2734))

theorem g_1011111 : Tree.Good D 3726 2702 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1011111 _ _ (by decide +kernel)

def t_110000 : Tree.T := (.leaf 2 7 1678 1032)

theorem g_110000 : Tree.Good D 1678 1032 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_110000 _ _ (by decide +kernel)

def t_1100010 : Tree.T := (.node 5 (.node 13 (.leaf 2 13 11950 1544) (.leaf 10 13 11950 9736)) (.node 13 (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 1576) (.node 12 (.leaf 2 8 16382 1640) (.leaf 7 8 16382 5736))) (.node 6 (.node 12 (.leaf 1 7 16382 1592) (.leaf 8 13 16382 5688)) (.node 12 (.leaf 8 13 16382 1656) (.leaf 3 10 16382 5752)))) (.node 4 (.leaf 3 8 12222 1832) (.node 6 (.node 12 (.leaf 1 7 16382 1848) (.node 0 (.leaf 3 5 16383 5944) (.leaf 0 10 16383 5945))) (.node 12 (.node 0 (.leaf 3 5 16383 1912) (.leaf 0 9 16383 1913)) (.leaf 3 10 16382 6008))))) (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 9768) (.node 12 (.leaf 2 8 16382 9832) (.leaf 7 8 16382 13928))) (.node 6 (.node 12 (.leaf 1 7 16382 9784) (.leaf 4 5 16382 13880)) (.node 12 (.leaf 4 5 16382 9848) (.leaf 3 10 16382 13944)))) (.node 4 (.leaf 3 8 12222 10024) (.node 6 (.node 12 (.leaf 1 7 16382 10040) (.leaf 8 13 16382 14136)) (.node 12 (.leaf 8 13 16382 10104) (.leaf 3 10 16382 14200)))))))

theorem g_1100010 : Tree.Good D 3726 1544 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1100010 _ _ (by decide +kernel)

def t_1100011 : Tree.T := (.node 5 (.node 13 (.leaf 2 13 11950 3592) (.leaf 10 13 11950 11784)) (.node 13 (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 3624) (.node 12 (.leaf 2 8 16382 3688) (.leaf 7 8 16382 7784))) (.node 6 (.node 12 (.leaf 1 7 16382 3640) (.leaf 8 13 16382 7736)) (.node 12 (.leaf 8 13 16382 3704) (.leaf 3 10 16382 7800)))) (.node 4 (.leaf 3 8 12222 3880) (.node 6 (.node 12 (.leaf 1 7 16382 3896) (.leaf 3 11 16382 7992)) (.node 12 (.leaf 3 11 16382 3960) (.leaf 3 10 16382 8056))))) (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 11816) (.node 12 (.leaf 2 8 16382 11880) (.leaf 7 8 16382 15976))) (.node 6 (.node 12 (.leaf 1 7 16382 11832) (.leaf 4 5 16382 15928)) (.node 12 (.leaf 4 5 16382 11896) (.leaf 3 10 16382 15992)))) (.node 4 (.leaf 3 8 12222 12072) (.node 6 (.node 12 (.leaf 1 7 16382 12088) (.leaf 8 13 16382 16184)) (.node 12 (.leaf 8 13 16382 12152) (.leaf 3 10 16382 16248)))))))

theorem g_1100011 : Tree.Good D 3726 3592 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1100011 _ _ (by decide +kernel)

def t_1100100 : Tree.T := (.node 5 (.node 13 (.leaf 11 13 11950 1036) (.leaf 10 13 11950 9228)) (.node 13 (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 1068) (.leaf 2 6 12286 1132)) (.node 6 (.node 12 (.leaf 1 7 16382 1084) (.leaf 8 13 16382 5180)) (.node 12 (.leaf 8 13 16382 1148) (.leaf 2 3 16382 5244)))) (.leaf 1 9 12206 1324)) (.node 8 (.leaf 1 9 12206 9260) (.node 4 (.node 6 (.node 12 (.leaf 1 6 16382 9516) (.leaf 8 10 16382 13612)) (.node 12 (.leaf 8 10 16382 9580) (.leaf 3 6 16382 13676))) (.node 6 (.node 12 (.leaf 1 7 16382 9532) (.leaf 8 13 16382 13628)) (.node 12 (.leaf 8 13 16382 9596) (.leaf 2 3 16382 13692)))))))

theorem g_1100100 : Tree.Good D 3726 1036 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1100100 _ _ (by decide +kernel)

def t_1100101 : Tree.T := (.leaf 10 11 3726 3084)

theorem g_1100101 : Tree.Good D 3726 3084 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1100101 _ _ (by decide +kernel)

def t_110011 : Tree.T := (.leaf 2 10 1678 1548)

theorem g_110011 : Tree.Good D 1678 1548 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_110011 _ _ (by decide +kernel)

def t_1101000 : Tree.T := (.node 5 (.node 13 (.leaf 11 13 11950 1034) (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 9226) (.node 12 (.leaf 3 6 16382 9290) (.leaf 7 8 16382 13386))) (.node 6 (.node 12 (.leaf 1 10 16382 9242) (.leaf 3 10 16382 13338)) (.node 12 (.leaf 3 10 16382 9306) (.node 0 (.leaf 6 12 16383 13402) (.leaf 0 1 16383 13403))))) (.node 4 (.node 6 (.node 12 (.leaf 8 13 16382 9482) (.leaf 8 10 16382 13578)) (.node 12 (.leaf 8 10 16382 9546) (.leaf 3 6 16382 13642))) (.node 6 (.node 12 (.leaf 1 10 16382 9498) (.leaf 3 10 16382 13594)) (.node 12 (.leaf 3 10 16382 9562) (.node 0 (.leaf 6 12 16383 13658) (.leaf 8 12 16383 13659))))))) (.node 13 (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 1066) (.node 12 (.leaf 8 11 16382 1130) (.leaf 3 6 16382 5226))) (.node 6 (.node 12 (.leaf 1 10 16382 1082) (.leaf 8 13 16382 5178)) (.node 12 (.leaf 8 13 16382 1146) (.leaf 3 10 16382 5242)))) (.node 4 (.node 6 (.node 12 (.leaf 6 9 16382 1322) (.leaf 3 10 16382 5418)) (.node 12 (.leaf 1 6 16382 1386) (.leaf 8 10 16382 5482))) (.node 6 (.node 12 (.leaf 1 10 16382 1338) (.node 0 (.leaf 0 7 16383 5434) (.leaf 3 5 16383 5435))) (.node 12 (.node 0 (.leaf 0 9 16383 1402) (.leaf 3 5 16383 1403)) (.leaf 3 10 16382 5498))))) (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 9258) (.node 12 (.leaf 8 11 16382 9322) (.leaf 3 6 16382 13418))) (.node 6 (.node 12 (.leaf 1 10 16382 9274) (.leaf 5 12 16382 13370)) (.node 12 (.node 0 (.leaf 0 9 16383 9338) (.leaf 0 1 16383 9339)) (.leaf 3 10 16382 13434)))) (.node 4 (.node 6 (.node 12 (.node 0 (.leaf 6 12 16383 9514) (.leaf 7 12 16383 9515)) (.leaf 3 10 16382 13610)) (.node 12 (.leaf 1 6 16382 9578) (.leaf 8 10 16382 13674))) (.node 6 (.node 12 (.leaf 1 10 16382 9530) (.leaf 8 13 16382 13626)) (.node 12 (.leaf 8 13 16382 9594) (.leaf 3 10 16382 13690)))))))

theorem g_1101000 : Tree.Good D 3726 1034 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1101000 _ _ (by decide +kernel)

def t_1101001 : Tree.T := (.node 5 (.node 13 (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 3082) (.node 12 (.leaf 3 6 16382 3146) (.leaf 7 8 16382 7242))) (.node 6 (.node 12 (.leaf 1 10 16382 3098) (.leaf 3 10 16382 7194)) (.node 12 (.leaf 3 10 16382 3162) (.node 0 (.leaf 6 12 16383 7258) (.leaf 0 1 16383 7259))))) (.node 4 (.node 6 (.node 12 (.leaf 8 11 16382 3338) (.leaf 8 10 16382 7434)) (.node 12 (.leaf 8 10 16382 3402) (.leaf 3 6 16382 7498))) (.node 6 (.node 12 (.leaf 1 10 16382 3354) (.leaf 3 10 16382 7450)) (.node 12 (.leaf 3 10 16382 3418) (.node 0 (.leaf 6 12 16383 7514) (.leaf 8 12 16383 7515)))))) (.leaf 11 13 11950 11274)) (.node 13 (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 3114) (.node 12 (.leaf 3 10 16382 3178) (.leaf 3 6 16382 7274))) (.node 6 (.node 12 (.leaf 1 10 16382 3130) (.leaf 8 13 16382 7226)) (.node 12 (.leaf 8 13 16382 3194) (.leaf 3 10 16382 7290)))) (.node 4 (.node 6 (.node 12 (.leaf 6 9 16382 3370) (.leaf 8 11 16382 7466)) (.node 12 (.leaf 1 6 16382 3434) (.leaf 8 10 16382 7530))) (.node 6 (.node 12 (.leaf 1 10 16382 3386) (.leaf 3 11 16382 7482)) (.node 12 (.leaf 3 11 16382 3450) (.leaf 3 10 16382 7546))))) (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 11306) (.node 12 (.leaf 3 10 16382 11370) (.leaf 3 6 16382 15466))) (.node 6 (.node 12 (.leaf 1 10 16382 11322) (.leaf 3 11 16382 15418)) (.node 12 (.leaf 3 11 16382 11386) (.leaf 3 10 16382 15482)))) (.node 4 (.node 6 (.node 12 (.leaf 3 11 16382 11562) (.leaf 8 11 16382 15658)) (.node 12 (.leaf 1 6 16382 11626) (.leaf 8 10 16382 15722))) (.node 6 (.node 12 (.leaf 1 10 16382 11578) (.leaf 8 13 16382 15674)) (.node 12 (.leaf 8 13 16382 11642) (.leaf 3 10 16382 15738)))))))

theorem g_1101001 : Tree.Good D 3726 3082 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1101001 _ _ (by decide +kernel)

def t_1101010 : Tree.T := (.node 5 (.node 13 (.leaf 2 13 11950 1546) (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 9738) (.node 12 (.leaf 3 6 16382 9802) (.leaf 7 8 16382 13898))) (.node 6 (.node 12 (.leaf 1 10 16382 9754) (.leaf 3 10 16382 13850)) (.node 12 (.leaf 3 10 16382 9818) (.node 0 (.leaf 6 12 16383 13914) (.leaf 0 1 16383 13915))))) (.node 4 (.node 6 (.node 12 (.leaf 8 13 16382 9994) (.leaf 8 10 16382 14090)) (.node 12 (.leaf 8 10 16382 10058) (.leaf 3 6 16382 14154))) (.node 6 (.node 12 (.leaf 1 10 16382 10010) (.leaf 3 10 16382 14106)) (.node 12 (.leaf 3 10 16382 10074) (.node 0 (.leaf 6 12 16383 14170) (.leaf 8 12 16383 14171))))))) (.node 13 (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 1578) (.node 12 (.leaf 2 8 16382 1642) (.leaf 3 6 16382 5738))) (.node 6 (.node 12 (.leaf 1 10 16382 1594) (.leaf 8 13 16382 5690)) (.node 12 (.leaf 8 13 16382 1658) (.leaf 3 10 16382 5754)))) (.leaf 1 9 12206 1834)) (.node 8 (.leaf 1 9 12206 9770) (.node 4 (.node 6 (.node 12 (.node 0 (.leaf 6 12 16383 10026) (.leaf 7 12 16383 10027)) (.leaf 3 10 16382 14122)) (.node 12 (.leaf 1 6 16382 10090) (.leaf 8 10 16382 14186))) (.node 6 (.node 12 (.leaf 1 10 16382 10042) (.leaf 8 13 16382 14138)) (.node 12 (.leaf 8 13 16382 10106) (.leaf 3 10 16382 14202)))))))

theorem g_1101010 : Tree.Good D 3726 1546 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1101010 _ _ (by decide +kernel)

def t_1101011 : Tree.T := (.node 5 (.node 13 (.leaf 2 13 11950 3594) (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 11786) (.node 12 (.leaf 3 6 16382 11850) (.leaf 7 8 16382 15946))) (.node 6 (.node 12 (.leaf 1 10 16382 11802) (.leaf 3 10 16382 15898)) (.node 12 (.leaf 3 10 16382 11866) (.node 0 (.leaf 6 12 16383 15962) (.leaf 0 9 16383 15963))))) (.node 4 (.node 6 (.node 12 (.leaf 8 13 16382 12042) (.leaf 8 10 16382 16138)) (.node 12 (.leaf 8 10 16382 12106) (.leaf 3 6 16382 16202))) (.node 6 (.node 12 (.leaf 1 10 16382 12058) (.leaf 3 10 16382 16154)) (.node 12 (.leaf 3 10 16382 12122) (.node 0 (.leaf 6 12 16383 16218) (.leaf 0 9 16383 16219))))))) (.node 13 (.node 8 (.node 4 (.node 6 (.leaf 6 7 12286 3626) (.node 12 (.leaf 2 8 16382 3690) (.leaf 3 6 16382 7786))) (.node 6 (.node 12 (.leaf 1 10 16382 3642) (.leaf 8 13 16382 7738)) (.node 12 (.leaf 8 13 16382 3706) (.leaf 3 10 16382 7802)))) (.leaf 1 9 12206 3882)) (.node 8 (.leaf 1 9 12206 11818) (.node 4 (.node 6 (.node 12 (.leaf 8 11 16382 12074) (.leaf 3 10 16382 16170)) (.node 12 (.leaf 1 6 16382 12138) (.leaf 8 10 16382 16234))) (.node 6 (.node 12 (.leaf 1 10 16382 12090) (.leaf 8 13 16382 16186)) (.node 12 (.leaf 8 13 16382 12154) (.leaf 3 10 16382 16250)))))))

theorem g_1101011 : Tree.Good D 3726 3594 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1101011 _ _ (by decide +kernel)

def t_110110 : Tree.T := (.leaf 2 10 1678 1038)

theorem g_110110 : Tree.Good D 1678 1038 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_110110 _ _ (by decide +kernel)

def t_1101110 : Tree.T := (.node 5 (.leaf 1 3 3758 1550) (.node 13 (.node 8 (.leaf 3 9 12206 1582) (.leaf 1 9 12206 1838)) (.node 8 (.leaf 1 9 12206 9774) (.node 4 (.node 6 (.node 12 (.leaf 3 10 16382 10030) (.leaf 2 8 16382 14126)) (.node 12 (.leaf 1 6 16382 10094) (.leaf 8 10 16382 14190))) (.node 6 (.node 12 (.leaf 1 10 16382 10046) (.leaf 8 13 16382 14142)) (.node 12 (.leaf 8 13 16382 10110) (.leaf 5 12 16382 14206)))))))

theorem g_1101110 : Tree.Good D 3726 1550 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1101110 _ _ (by decide +kernel)

def t_1101111 : Tree.T := (.node 5 (.leaf 1 3 3758 3598) (.node 13 (.node 8 (.leaf 3 9 12206 3630) (.leaf 1 9 12206 3886)) (.node 8 (.leaf 1 9 12206 11822) (.node 4 (.node 6 (.node 12 (.leaf 8 11 16382 12078) (.leaf 2 8 16382 16174)) (.node 12 (.leaf 1 6 16382 12142) (.leaf 8 10 16382 16238))) (.node 6 (.node 12 (.leaf 1 10 16382 12094) (.leaf 8 13 16382 16190)) (.node 12 (.leaf 8 13 16382 12158) (.node 0 (.leaf 6 12 16383 16254) (.leaf 5 6 16383 16255))))))))

theorem g_1101111 : Tree.Good D 3726 3598 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1101111 _ _ (by decide +kernel)

def t_1110000 : Tree.T := (.node 5 (.node 13 (.leaf 11 13 11950 1160) (.leaf 10 13 11950 9352)) (.node 13 (.node 8 (.node 4 (.node 6 (.leaf 2 6 12286 1192) (.leaf 6 7 12286 1256)) (.node 6 (.node 12 (.leaf 4 5 16382 1208) (.leaf 8 13 16382 5304)) (.node 12 (.leaf 8 13 16382 1272) (.leaf 3 7 16382 5368)))) (.leaf 1 9 12206 1448)) (.node 8 (.leaf 1 9 12206 9384) (.node 4 (.node 6 (.node 12 (.leaf 3 10 16382 9640) (.leaf 3 7 16382 13736)) (.node 12 (.leaf 3 7 16382 9704) (.leaf 7 8 16382 13800))) (.node 6 (.node 12 (.node 0 (.leaf 6 12 16383 9656) (.leaf 5 13 16383 9657)) (.leaf 8 13 16382 13752)) (.node 12 (.leaf 8 13 16382 9720) (.leaf 3 7 16382 13816)))))))

theorem g_1110000 : Tree.Good D 3726 1160 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1110000 _ _ (by decide +kernel)

def t_1110001 : Tree.T := (.leaf 10 11 3726 3208)

theorem g_1110001 : Tree.Good D 3726 3208 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1110001 _ _ (by decide +kernel)

def t_1110010 : Tree.T := (.node 5 (.node 13 (.leaf 2 13 11950 1672) (.leaf 10 13 11950 9864)) (.node 13 (.node 8 (.node 4 (.node 6 (.node 12 (.leaf 8 11 16382 1704) (.leaf 3 7 16382 5800)) (.leaf 6 7 12286 1768)) (.node 6 (.node 12 (.leaf 4 5 16382 1720) (.leaf 8 13 16382 5816)) (.node 12 (.leaf 8 13 16382 1784) (.leaf 3 7 16382 5880)))) (.node 4 (.node 6 (.node 12 (.leaf 3 10 16382 1960) (.leaf 3 7 16382 6056)) (.node 12 (.leaf 3 7 16382 2024) (.leaf 7 8 16382 6120))) (.node 6 (.node 12 (.leaf 7 9 16382 1976) (.leaf 3 10 16382 6072)) (.node 12 (.leaf 3 10 16382 2040) (.leaf 3 7 16382 6136))))) (.node 8 (.node 4 (.node 6 (.node 12 (.leaf 8 11 16382 9896) (.leaf 3 7 16382 13992)) (.leaf 6 7 12286 9960)) (.node 6 (.node 12 (.leaf 7 9 16382 9912) (.leaf 4 5 16382 14008)) (.node 12 (.leaf 4 5 16382 9976) (.leaf 3 7 16382 14072)))) (.node 4 (.node 6 (.node 12 (.leaf 3 10 16382 10152) (.leaf 3 7 16382 14248)) (.node 12 (.leaf 3 7 16382 10216) (.leaf 7 8 16382 14312))) (.node 6 (.node 12 (.node 0 (.leaf 6 12 16383 10168) (.leaf 0 9 16383 10169)) (.leaf 8 13 16382 14264)) (.node 12 (.leaf 8 13 16382 10232) (.leaf 3 7 16382 14328)))))))

theorem g_1110010 : Tree.Good D 3726 1672 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1110010 _ _ (by decide +kernel)

def t_1110011 : Tree.T := (.node 5 (.node 13 (.leaf 2 13 11950 3720) (.leaf 10 13 11950 11912)) (.node 13 (.node 8 (.node 4 (.node 6 (.node 12 (.leaf 3 10 16382 3752) (.leaf 3 7 16382 7848)) (.leaf 6 7 12286 3816)) (.node 6 (.node 12 (.leaf 4 5 16382 3768) (.leaf 8 13 16382 7864)) (.node 12 (.leaf 8 13 16382 3832) (.leaf 3 7 16382 7928)))) (.node 4 (.node 6 (.node 12 (.leaf 8 11 16382 4008) (.leaf 3 7 16382 8104)) (.node 12 (.leaf 3 7 16382 4072) (.leaf 7 8 16382 8168))) (.node 6 (.node 12 (.leaf 7 9 16382 4024) (.leaf 3 10 16382 8120)) (.node 12 (.leaf 3 10 16382 4088) (.leaf 3 7 16382 8184))))) (.node 8 (.node 4 (.node 6 (.node 12 (.leaf 3 10 16382 11944) (.leaf 3 7 16382 16040)) (.leaf 6 7 12286 12008)) (.node 6 (.node 12 (.leaf 7 9 16382 11960) (.leaf 4 5 16382 16056)) (.node 12 (.leaf 4 5 16382 12024) (.leaf 3 7 16382 16120)))) (.node 4 (.node 6 (.node 12 (.leaf 8 11 16382 12200) (.leaf 3 7 16382 16296)) (.node 12 (.leaf 3 7 16382 12264) (.leaf 7 8 16382 16360))) (.node 6 (.node 12 (.leaf 3 11 16382 12216) (.leaf 8 13 16382 16312)) (.node 12 (.leaf 8 13 16382 12280) (.leaf 3 7 16382 16376)))))))

theorem g_1110011 : Tree.Good D 3726 3720 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1110011 _ _ (by decide +kernel)

def t_111010 : Tree.T := (.leaf 2 7 1678 1164)

theorem g_111010 : Tree.Good D 1678 1164 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_111010 _ _ (by decide +kernel)

def t_111011 : Tree.T := (.leaf 2 10 1678 1676)

theorem g_111011 : Tree.Good D 1678 1676 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_111011 _ _ (by decide +kernel)

def t_1111000 : Tree.T := (.node 5 (.node 13 (.leaf 11 13 11950 1162) (.node 8 (.node 4 (.node 6 (.node 12 (.leaf 3 7 16382 9354) (.leaf 2 8 16382 13450)) (.leaf 6 7 12286 9418)) (.node 6 (.node 12 (.leaf 1 7 16382 9370) (.leaf 3 7 16382 13466)) (.node 12 (.leaf 3 7 16382 9434) (.node 0 (.leaf 6 12 16383 13530) (.leaf 0 1 16383 13531))))) (.node 4 (.node 6 (.node 12 (.leaf 8 13 16382 9610) (.leaf 8 10 16382 13706)) (.node 12 (.leaf 8 10 16382 9674) (.leaf 7 8 16382 13770))) (.node 6 (.node 12 (.leaf 1 7 16382 9626) (.leaf 3 7 16382 13722)) (.node 12 (.leaf 3 7 16382 9690) (.node 0 (.leaf 6 12 16383 13786) (.leaf 8 12 16383 13787))))))) (.node 13 (.node 8 (.node 4 (.node 6 (.node 12 (.leaf 3 10 16382 1194) (.leaf 3 7 16382 5290)) (.leaf 6 7 12286 1258)) (.node 6 (.node 12 (.leaf 1 7 16382 1210) (.leaf 8 13 16382 5306)) (.node 12 (.leaf 8 13 16382 1274) (.leaf 3 7 16382 5370)))) (.node 4 (.node 6 (.node 12 (.leaf 3 10 16382 1450) (.leaf 3 7 16382 5546)) (.node 12 (.leaf 3 7 16382 1514) (.leaf 8 10 16382 5610))) (.node 6 (.node 12 (.leaf 1 7 16382 1466) (.leaf 3 10 16382 5562)) (.node 12 (.leaf 3 10 16382 1530) (.leaf 3 7 16382 5626))))) (.node 8 (.node 4 (.node 6 (.node 12 (.leaf 3 10 16382 9386) (.leaf 3 7 16382 13482)) (.leaf 6 7 12286 9450)) (.node 6 (.node 12 (.leaf 1 7 16382 9402) (.leaf 3 10 16382 13498)) (.node 12 (.leaf 3 10 16382 9466) (.leaf 3 7 16382 13562)))) (.node 4 (.node 6 (.node 12 (.leaf 3 10 16382 9642) (.leaf 3 7 16382 13738)) (.node 12 (.leaf 3 7 16382 9706) (.leaf 8 10 16382 13802))) (.node 6 (.node 12 (.leaf 1 7 16382 9658) (.leaf 8 13 16382 13754)) (.node 12 (.leaf 8 13 16382 9722) (.leaf 3 7 16382 13818)))))))

theorem g_1111000 : Tree.Good D 3726 1162 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1111000 _ _ (by decide +kernel)

def t_1111001 : Tree.T := (.node 5 (.node 13 (.node 8 (.node 4 (.node 6 (.node 12 (.leaf 8 13 16382 3210) (.leaf 2 8 16382 7306)) (.leaf 6 7 12286 3274)) (.node 6 (.node 12 (.leaf 1 7 16382 3226) (.leaf 3 7 16382 7322)) (.node 12 (.leaf 3 7 16382 3290) (.node 0 (.leaf 6 12 16383 7386) (.leaf 0 1 16383 7387))))) (.node 4 (.node 6 (.node 12 (.leaf 3 7 16382 3466) (.leaf 8 10 16382 7562)) (.node 12 (.leaf 8 10 16382 3530) (.leaf 7 8 16382 7626))) (.node 6 (.node 12 (.leaf 1 7 16382 3482) (.leaf 3 7 16382 7578)) (.node 12 (.leaf 3 7 16382 3546) (.node 0 (.leaf 6 12 16383 7642) (.leaf 8 12 16383 7643)))))) (.leaf 11 13 11950 11402)) (.node 13 (.node 8 (.node 4 (.node 6 (.node 12 (.leaf 3 10 16382 3242) (.leaf 3 7 16382 7338)) (.leaf 6 7 12286 3306)) (.node 6 (.node 12 (.leaf 1 7 16382 3258) (.leaf 8 13 16382 7354)) (.node 12 (.leaf 8 13 16382 3322) (.leaf 3 7 16382 7418)))) (.node 4 (.node 6 (.node 12 (.leaf 3 10 16382 3498) (.leaf 3 7 16382 7594)) (.node 12 (.leaf 3 7 16382 3562) (.leaf 8 10 16382 7658))) (.node 6 (.node 12 (.leaf 1 7 16382 3514) (.leaf 3 10 16382 7610)) (.node 12 (.leaf 3 10 16382 3578) (.leaf 3 7 16382 7674))))) (.node 8 (.node 4 (.node 6 (.node 12 (.leaf 3 10 16382 11434) (.leaf 3 7 16382 15530)) (.leaf 6 7 12286 11498)) (.node 6 (.node 12 (.leaf 1 7 16382 11450) (.leaf 3 10 16382 15546)) (.node 12 (.leaf 3 10 16382 11514) (.leaf 3 7 16382 15610)))) (.node 4 (.node 6 (.node 12 (.leaf 3 10 16382 11690) (.leaf 3 7 16382 15786)) (.node 12 (.leaf 3 7 16382 11754) (.leaf 8 10 16382 15850))) (.node 6 (.node 12 (.leaf 1 7 16382 11706) (.leaf 8 13 16382 15802)) (.node 12 (.leaf 8 13 16382 11770) (.leaf 3 7 16382 15866)))))))

theorem g_1111001 : Tree.Good D 3726 3210 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1111001 _ _ (by decide +kernel)

def t_1111010 : Tree.T := (.node 5 (.node 13 (.leaf 2 13 11950 1674) (.node 8 (.node 4 (.node 6 (.node 12 (.leaf 3 7 16382 9866) (.node 0 (.leaf 7 12 16383 13962) (.leaf 10 12 16383 13963))) (.leaf 6 7 12286 9930)) (.node 6 (.node 12 (.leaf 1 7 16382 9882) (.leaf 3 7 16382 13978)) (.node 12 (.leaf 3 7 16382 9946) (.node 0 (.leaf 6 12 16383 14042) (.leaf 0 1 16383 14043))))) (.node 4 (.node 6 (.node 12 (.leaf 8 13 16382 10122) (.leaf 8 10 16382 14218)) (.node 12 (.leaf 8 10 16382 10186) (.leaf 7 8 16382 14282))) (.node 6 (.node 12 (.leaf 1 7 16382 10138) (.leaf 3 7 16382 14234)) (.node 12 (.leaf 3 7 16382 10202) (.node 0 (.leaf 6 12 16383 14298) (.leaf 8 12 16383 14299))))))) (.node 13 (.node 8 (.node 4 (.node 6 (.node 12 (.leaf 8 11 16382 1706) (.leaf 3 7 16382 5802)) (.leaf 6 7 12286 1770)) (.node 6 (.node 12 (.leaf 1 7 16382 1722) (.leaf 8 13 16382 5818)) (.node 12 (.leaf 8 13 16382 1786) (.leaf 3 7 16382 5882)))) (.leaf 1 9 12206 1962)) (.node 8 (.leaf 1 9 12206 9898) (.node 4 (.node 6 (.node 12 (.leaf 3 10 16382 10154) (.leaf 3 7 16382 14250)) (.node 12 (.leaf 3 7 16382 10218) (.leaf 8 10 16382 14314))) (.node 6 (.node 12 (.leaf 1 7 16382 10170) (.leaf 8 13 16382 14266)) (.node 12 (.leaf 8 13 16382 10234) (.leaf 3 7 16382 14330)))))))

theorem g_1111010 : Tree.Good D 3726 1674 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1111010 _ _ (by decide +kernel)

def t_1111011 : Tree.T := (.node 5 (.node 13 (.leaf 2 13 11950 3722) (.node 8 (.node 4 (.node 6 (.node 12 (.leaf 3 7 16382 11914) (.node 0 (.leaf 7 12 16383 16010) (.leaf 0 9 16383 16011))) (.leaf 6 7 12286 11978)) (.node 6 (.node 12 (.leaf 1 7 16382 11930) (.leaf 3 7 16382 16026)) (.node 12 (.leaf 3 7 16382 11994) (.node 0 (.leaf 6 12 16383 16090) (.leaf 0 9 16383 16091))))) (.node 4 (.node 6 (.node 12 (.leaf 8 13 16382 12170) (.leaf 8 10 16382 16266)) (.node 12 (.leaf 8 10 16382 12234) (.leaf 7 8 16382 16330))) (.node 6 (.node 12 (.leaf 1 7 16382 12186) (.leaf 3 7 16382 16282)) (.node 12 (.leaf 3 7 16382 12250) (.node 0 (.leaf 6 12 16383 16346) (.leaf 0 9 16383 16347))))))) (.node 13 (.node 8 (.node 4 (.node 6 (.node 12 (.leaf 3 10 16382 3754) (.leaf 3 7 16382 7850)) (.leaf 6 7 12286 3818)) (.node 6 (.node 12 (.leaf 1 7 16382 3770) (.leaf 8 13 16382 7866)) (.node 12 (.leaf 8 13 16382 3834) (.leaf 3 7 16382 7930)))) (.leaf 1 9 12206 4010)) (.node 8 (.leaf 1 9 12206 11946) (.node 4 (.node 6 (.node 12 (.leaf 8 11 16382 12202) (.leaf 3 7 16382 16298)) (.node 12 (.leaf 3 7 16382 12266) (.leaf 8 10 16382 16362))) (.node 6 (.node 12 (.leaf 1 7 16382 12218) (.leaf 8 13 16382 16314)) (.node 12 (.leaf 8 13 16382 12282) (.leaf 3 7 16382 16378)))))))

theorem g_1111011 : Tree.Good D 3726 3722 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1111011 _ _ (by decide +kernel)

def t_111110 : Tree.T := (.leaf 2 10 1678 1166)

theorem g_111110 : Tree.Good D 1678 1166 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_111110 _ _ (by decide +kernel)

def t_1111110 : Tree.T := (.node 5 (.leaf 1 3 3758 1678) (.node 13 (.node 8 (.leaf 3 9 12206 1710) (.leaf 1 9 12206 1966)) (.node 8 (.leaf 1 9 12206 9902) (.node 4 (.node 6 (.node 12 (.leaf 3 7 16382 10158) (.leaf 2 8 16382 14254)) (.node 12 (.leaf 3 6 16382 10222) (.leaf 8 10 16382 14318))) (.node 6 (.node 12 (.leaf 1 7 16382 10174) (.leaf 8 13 16382 14270)) (.node 12 (.leaf 8 13 16382 10238) (.node 0 (.leaf 6 12 16383 14334) (.leaf 0 9 16383 14335))))))))

theorem g_1111110 : Tree.Good D 3726 1678 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1111110 _ _ (by decide +kernel)

def t_1111111 : Tree.T := (.node 5 (.leaf 1 3 3758 3726) (.node 13 (.node 8 (.leaf 3 9 12206 3758) (.leaf 1 9 12206 4014)) (.node 8 (.leaf 1 9 12206 11950) (.node 4 (.node 6 (.node 12 (.leaf 3 7 16382 12206) (.leaf 2 8 16382 16302)) (.node 12 (.leaf 3 6 16382 12270) (.leaf 8 10 16382 16366))) (.node 6 (.node 12 (.leaf 1 7 16382 12222) (.leaf 8 13 16382 16318)) (.node 12 (.leaf 8 13 16382 12286) (.node 0 (.leaf 6 12 16383 16382) .top)))))))

theorem g_1111111 : Tree.Good D 3726 3726 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1111111 _ _ (by decide +kernel)

end MultisetDim.Graph14
