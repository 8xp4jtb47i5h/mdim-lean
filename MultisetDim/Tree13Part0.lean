module

public import MultisetDim.Tree13Defs

@[expose] public section

/-! # Subtrees 0 to 71 of the decision-tree certificate for the graph on 13 vertices -/

set_option linter.unusedSectionVars false

namespace MultisetDim.Graph13

def t_000 : Tree.T := (.leaf 2 11 2308 0)

theorem g_000 : Tree.Good D 2308 0 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_000 _ _ (by decide +kernel)

def t_001000 : Tree.T := (.leaf 10 12 7436 4)

theorem g_001000 : Tree.Good D 7436 4 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_001000 _ _ (by decide +kernel)

def t_001001 : Tree.T := (.leaf 2 10 7436 1028)

theorem g_001001 : Tree.Good D 7436 1028 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_001001 _ _ (by decide +kernel)

def t_00101 : Tree.T := (.leaf 2 12 6412 4100)

theorem g_00101 : Tree.Good D 6412 4100 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_00101 _ _ (by decide +kernel)

def t_001100 : Tree.T := (.leaf 10 12 7436 12)

theorem g_001100 : Tree.Good D 7436 12 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_001100 _ _ (by decide +kernel)

def t_0011010 : Tree.T := (.leaf 1 8 7438 1036)

theorem g_0011010 : Tree.Good D 7438 1036 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0011010 _ _ (by decide +kernel)

def t_0011011 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 5 8 7679 1038) (.leaf 0 11 7679 1070)) (.node 5 (.leaf 0 6 7679 1054) (.node 9 (.leaf 0 9 8191 1086) (.leaf 5 9 8191 1598)))) (.leaf 7 8 7631 1039)) (.leaf 1 3 7630 1166)) (.node 7 (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 1102) (.leaf 2 9 8191 1614)) (.leaf 0 11 7679 1134)) (.node 5 (.leaf 5 8 7679 1118) (.node 9 (.leaf 0 9 8191 1150) (.leaf 5 9 8191 1662)))) (.node 4 (.node 5 (.leaf 0 2 7679 1103) (.node 9 (.leaf 0 5 8191 1135) (.leaf 0 9 8191 1647))) (.node 5 (.leaf 0 6 7679 1119) (.node 9 (.leaf 0 5 8191 1151) (.leaf 0 9 8191 1663))))) (.node 0 (.node 4 (.node 5 (.leaf 0 12 7679 1230) (.node 9 (.leaf 2 5 8191 1262) (.leaf 5 9 8191 1774))) (.node 5 (.node 9 (.leaf 5 9 8191 1246) (.leaf 1 4 8191 1758)) (.leaf 1 5 7679 1278))) (.leaf 3 7 7631 1231))))

theorem g_0011011 : Tree.Good D 7438 1038 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0011011 _ _ (by decide +kernel)

def t_0011100 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 6 7679 4108) (.leaf 0 11 7679 4140)) (.node 5 (.leaf 5 8 7679 4124) (.node 9 (.leaf 0 9 8191 4156) (.leaf 5 9 8191 4668)))) (.leaf 1 7 7631 4109)) (.node 0 (.node 4 (.node 5 (.leaf 0 10 7679 4236) (.leaf 0 6 7679 4268)) (.node 5 (.node 9 (.leaf 5 9 8191 4252) (.leaf 2 3 8191 4764)) (.node 9 (.leaf 2 3 8191 4284) (.leaf 5 9 8191 4796)))) (.leaf 3 7 7631 4237))) (.leaf 2 6 7502 4172))

theorem g_0011100 : Tree.Good D 7438 4108 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0011100 _ _ (by decide +kernel)

def t_0011101 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 4110) (.leaf 2 9 8191 4622)) (.leaf 0 11 7679 4142)) (.node 5 (.leaf 0 6 7679 4126) (.node 9 (.leaf 0 9 8191 4158) (.leaf 5 9 8191 4670)))) (.node 4 (.node 5 (.leaf 0 2 7679 4111) (.leaf 3 5 7679 4143)) (.node 5 (.node 9 (.leaf 6 9 8191 4127) (.leaf 0 9 8191 4639)) (.node 9 (.leaf 0 5 8191 4159) (.leaf 0 9 8191 4671))))) (.leaf 1 3 7630 4238)) (.node 7 (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 4174) (.leaf 2 9 8191 4686)) (.leaf 0 11 7679 4206)) (.node 5 (.node 9 (.leaf 5 9 8191 4190) (.leaf 1 4 8191 4702)) (.node 9 (.leaf 0 9 8191 4222) (.leaf 5 9 8191 4734)))) (.node 4 (.node 5 (.leaf 0 2 7679 4175) (.node 9 (.leaf 0 5 8191 4207) (.leaf 0 9 8191 4719))) (.node 5 (.leaf 0 6 7679 4191) (.node 9 (.leaf 0 5 8191 4223) (.leaf 0 9 8191 4735))))) (.node 0 (.node 4 (.node 5 (.leaf 0 10 7679 4302) (.node 9 (.leaf 2 5 8191 4334) (.leaf 5 9 8191 4846))) (.node 5 (.node 9 (.leaf 5 9 8191 4318) (.leaf 1 4 8191 4830)) (.leaf 1 5 7679 4350))) (.leaf 3 7 7631 4303))))

theorem g_0011101 : Tree.Good D 7438 4110 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0011101 _ _ (by decide +kernel)

def t_001111 : Tree.T := (.leaf 10 12 7436 5132)

theorem g_001111 : Tree.Good D 7436 5132 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_001111 _ _ (by decide +kernel)

def t_010000 : Tree.T := (.leaf 10 12 7436 2048)

theorem g_010000 : Tree.Good D 7436 2048 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_010000 _ _ (by decide +kernel)

def t_010001 : Tree.T := (.leaf 10 11 7436 3072)

theorem g_010001 : Tree.Good D 7436 3072 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_010001 _ _ (by decide +kernel)

def t_01001 : Tree.T := (.leaf 11 12 6412 6144)

theorem g_01001 : Tree.Good D 6412 6144 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_01001 _ _ (by decide +kernel)

def t_010100 : Tree.T := (.leaf 10 12 7436 2056)

theorem g_010100 : Tree.Good D 7436 2056 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_010100 _ _ (by decide +kernel)

def t_0101010 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 6 7679 3080) (.leaf 0 2 7679 3112)) (.node 5 (.node 9 (.leaf 5 9 8191 3096) (.leaf 3 11 8191 3608)) (.node 9 (.leaf 0 9 8191 3128) (.leaf 5 9 8191 3640)))) (.leaf 1 7 7631 3081)) (.node 0 (.node 4 (.node 5 (.leaf 0 12 7679 3208) (.leaf 0 6 7679 3240)) (.node 5 (.node 9 (.leaf 5 9 8191 3224) (.leaf 3 11 8191 3736)) (.node 9 (.leaf 3 11 8191 3256) (.leaf 5 9 8191 3768)))) (.leaf 3 7 7631 3209))) (.leaf 6 11 7502 3144))

theorem g_0101010 : Tree.Good D 7438 3080 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0101010 _ _ (by decide +kernel)

def t_0101011 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 3082) (.leaf 2 5 8191 3594)) (.leaf 0 2 7679 3114)) (.node 5 (.leaf 0 6 7679 3098) (.node 9 (.leaf 0 9 8191 3130) (.leaf 5 9 8191 3642)))) (.node 4 (.node 5 (.leaf 0 11 7679 3083) (.leaf 3 5 7679 3115)) (.node 5 (.node 9 (.leaf 6 9 8191 3099) (.leaf 0 9 8191 3611)) (.node 9 (.leaf 0 5 8191 3131) (.leaf 0 9 8191 3643))))) (.leaf 1 3 7630 3210)) (.node 7 (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 3146) (.leaf 2 5 8191 3658)) (.leaf 0 2 7679 3178)) (.node 5 (.node 9 (.leaf 5 9 8191 3162) (.leaf 1 4 8191 3674)) (.node 9 (.leaf 0 9 8191 3194) (.leaf 5 9 8191 3706)))) (.node 4 (.node 5 (.leaf 0 11 7679 3147) (.node 9 (.leaf 0 5 8191 3179) (.leaf 0 9 8191 3691))) (.node 5 (.leaf 0 6 7679 3163) (.node 9 (.leaf 0 5 8191 3195) (.leaf 0 9 8191 3707))))) (.node 0 (.node 4 (.node 5 (.leaf 0 12 7679 3274) (.node 9 (.leaf 2 9 8191 3306) (.leaf 5 9 8191 3818))) (.node 5 (.node 9 (.leaf 5 9 8191 3290) (.leaf 1 4 8191 3802)) (.leaf 1 5 7679 3322))) (.leaf 3 7 7631 3275))))

theorem g_0101011 : Tree.Good D 7438 3082 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0101011 _ _ (by decide +kernel)

def t_0101100 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 6 7679 6152) (.leaf 0 2 7679 6184)) (.node 5 (.node 9 (.leaf 5 9 8191 6168) (.leaf 3 11 8191 6680)) (.node 9 (.leaf 0 9 8191 6200) (.leaf 5 9 8191 6712)))) (.leaf 1 7 7631 6153)) (.node 0 (.node 4 (.node 5 (.leaf 0 10 7679 6280) (.leaf 0 6 7679 6312)) (.node 5 (.node 9 (.leaf 5 9 8191 6296) (.leaf 3 11 8191 6808)) (.node 9 (.leaf 3 11 8191 6328) (.leaf 5 9 8191 6840)))) (.leaf 3 7 7631 6281))) (.leaf 6 11 7502 6216))

theorem g_0101100 : Tree.Good D 7438 6152 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0101100 _ _ (by decide +kernel)

def t_0101101 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 6154) (.leaf 2 5 8191 6666)) (.leaf 0 2 7679 6186)) (.node 5 (.leaf 0 6 7679 6170) (.node 9 (.leaf 0 9 8191 6202) (.leaf 5 9 8191 6714)))) (.node 4 (.node 5 (.leaf 0 11 7679 6155) (.leaf 3 5 7679 6187)) (.node 5 (.node 9 (.leaf 6 9 8191 6171) (.leaf 0 9 8191 6683)) (.node 9 (.leaf 0 5 8191 6203) (.leaf 0 9 8191 6715))))) (.leaf 1 3 7630 6282)) (.node 7 (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 6218) (.leaf 2 5 8191 6730)) (.leaf 0 2 7679 6250)) (.node 5 (.node 9 (.leaf 5 9 8191 6234) (.leaf 1 4 8191 6746)) (.node 9 (.leaf 0 9 8191 6266) (.leaf 5 9 8191 6778)))) (.node 4 (.node 5 (.leaf 0 11 7679 6219) (.node 9 (.leaf 0 5 8191 6251) (.leaf 0 9 8191 6763))) (.node 5 (.leaf 0 6 7679 6235) (.node 9 (.leaf 0 5 8191 6267) (.leaf 0 9 8191 6779))))) (.node 0 (.node 4 (.node 5 (.leaf 0 10 7679 6346) (.node 9 (.leaf 2 9 8191 6378) (.leaf 5 9 8191 6890))) (.node 5 (.node 9 (.leaf 5 9 8191 6362) (.leaf 1 4 8191 6874)) (.leaf 1 5 7679 6394))) (.leaf 3 7 7631 6347))))

theorem g_0101101 : Tree.Good D 7438 6154 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_0101101 _ _ (by decide +kernel)

def t_010111 : Tree.T := (.leaf 10 12 7436 7176)

theorem g_010111 : Tree.Good D 7436 7176 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_010111 _ _ (by decide +kernel)

def t_011 : Tree.T := (.leaf 2 11 2308 2052)

theorem g_011 : Tree.Good D 2308 2052 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_011 _ _ (by decide +kernel)

def t_100000 : Tree.T := (.leaf 2 10 7436 256)

theorem g_100000 : Tree.Good D 7436 256 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_100000 _ _ (by decide +kernel)

def t_1000010 : Tree.T := (.node 6 (.leaf 6 12 7502 1280) (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 2 7679 1344) (.node 9 (.leaf 0 9 8191 1376) (.leaf 5 9 8191 1888))) (.node 5 (.leaf 0 12 7679 1360) (.node 9 (.leaf 0 9 8191 1392) (.leaf 5 9 8191 1904)))) (.leaf 3 7 7631 1345)) (.node 0 (.node 4 (.node 5 (.leaf 0 11 7679 1472) (.leaf 0 2 7679 1504)) (.node 5 (.node 9 (.leaf 5 9 8191 1488) (.leaf 6 9 8191 2000)) (.leaf 0 12 7679 1520))) (.node 4 (.node 5 (.leaf 3 5 7679 1473) (.leaf 0 10 7679 1505)) (.node 5 (.node 9 (.leaf 9 12 8191 1489) (.leaf 6 9 8191 2001)) (.leaf 0 6 7679 1521))))))

theorem g_1000010 : Tree.Good D 7438 1280 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1000010 _ _ (by decide +kernel)

def t_1000011 : Tree.T := (.leaf 1 8 7438 1282)

theorem g_1000011 : Tree.Good D 7438 1282 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1000011 _ _ (by decide +kernel)

def t_100010 : Tree.T := (.leaf 2 10 7436 4352)

theorem g_100010 : Tree.Good D 7436 4352 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_100010 _ _ (by decide +kernel)

def t_1000110 : Tree.T := (.node 6 (.node 7 (.node 0 (.leaf 1 7 7631 5376) (.node 4 (.node 5 (.leaf 0 10 7679 5377) (.node 9 (.leaf 0 5 8191 5409) (.leaf 0 9 8191 5921))) (.node 5 (.leaf 0 12 7679 5393) (.node 9 (.leaf 0 5 8191 5425) (.leaf 0 9 8191 5937))))) (.node 0 (.node 4 (.node 5 (.leaf 0 11 7679 5504) (.leaf 0 2 7679 5536)) (.node 5 (.node 9 (.leaf 5 9 8191 5520) (.leaf 9 12 8191 6032)) (.leaf 0 6 7679 5552))) (.node 4 (.node 5 (.leaf 1 5 7679 5505) (.leaf 0 10 7679 5537)) (.node 5 (.node 9 (.leaf 6 9 8191 5521) (.leaf 9 12 8191 6033)) (.leaf 0 12 7679 5553))))) (.leaf 6 12 7502 5440))

theorem g_1000110 : Tree.Good D 7438 5376 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1000110 _ _ (by decide +kernel)

def t_1000111 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 2 7679 5378) (.node 9 (.leaf 0 9 8191 5410) (.leaf 5 9 8191 5922))) (.node 5 (.node 9 (.leaf 5 9 8191 5394) (.leaf 9 12 8191 5906)) (.leaf 5 8 7679 5426))) (.node 4 (.node 5 (.leaf 0 10 7679 5379) (.node 9 (.leaf 0 5 8191 5411) (.leaf 0 9 8191 5923))) (.node 5 (.leaf 0 12 7679 5395) (.leaf 5 8 7679 5427)))) (.node 0 (.leaf 1 7 7631 5506) (.node 4 (.node 5 (.node 9 (.leaf 2 9 8191 5507) (.leaf 9 10 8191 6019)) (.leaf 0 10 7679 5539)) (.node 5 (.node 9 (.leaf 4 8 8191 5523) (.leaf 9 12 8191 6035)) (.leaf 0 12 7679 5555))))) (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 2 7679 5442) (.node 9 (.leaf 0 9 8191 5474) (.leaf 5 9 8191 5986))) (.node 5 (.node 9 (.leaf 5 9 8191 5458) (.leaf 1 4 8191 5970)) (.node 9 (.leaf 0 9 8191 5490) (.leaf 5 9 8191 6002)))) (.node 4 (.node 5 (.leaf 0 10 7679 5443) (.node 9 (.leaf 0 5 8191 5475) (.leaf 0 9 8191 5987))) (.node 5 (.leaf 0 12 7679 5459) (.node 9 (.leaf 0 5 8191 5491) (.leaf 0 9 8191 6003))))) (.node 0 (.node 4 (.node 5 (.leaf 0 11 7679 5570) (.leaf 0 2 7679 5602)) (.node 5 (.node 9 (.leaf 5 9 8191 5586) (.leaf 1 4 8191 6098)) (.leaf 1 5 7679 5618))) (.node 4 (.node 5 (.node 9 (.leaf 2 9 8191 5571) (.leaf 9 10 8191 6083)) (.leaf 0 10 7679 5603)) (.node 5 (.node 9 (.leaf 1 4 8191 5587) (.leaf 9 12 8191 6099)) (.leaf 0 12 7679 5619))))))

theorem g_1000111 : Tree.Good D 7438 5378 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1000111 _ _ (by decide +kernel)

def t_100100 : Tree.T := (.leaf 10 11 7436 264)

theorem g_100100 : Tree.Good D 7436 264 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_100100 _ _ (by decide +kernel)

def t_1001010 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 2 7679 1288) (.leaf 5 8 7679 1320)) (.node 5 (.leaf 0 6 7679 1304) (.node 9 (.leaf 0 9 8191 1336) (.leaf 5 9 8191 1848)))) (.leaf 1 7 7631 1289)) (.leaf 3 8 7630 1416)) (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 2 7679 1352) (.leaf 3 5 7679 1384)) (.node 5 (.node 9 (.leaf 5 9 8191 1368) (.leaf 6 9 8191 1880)) (.leaf 5 8 7679 1400))) (.node 4 (.node 5 (.leaf 5 7 7679 1353) (.leaf 3 5 7679 1385)) (.node 5 (.leaf 0 6 7679 1369) (.leaf 5 8 7679 1401)))) (.node 0 (.node 4 (.node 5 (.leaf 0 11 7679 1480) (.leaf 0 2 7679 1512)) (.node 5 (.leaf 0 12 7679 1496) (.node 9 (.leaf 5 6 8191 1528) (.leaf 5 9 8191 2040)))) (.leaf 3 7 7631 1481))))

theorem g_1001010 : Tree.Good D 7438 1288 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1001010 _ _ (by decide +kernel)

def t_1001011 : Tree.T := (.leaf 1 8 7438 1290)

theorem g_1001011 : Tree.Good D 7438 1290 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1001011 _ _ (by decide +kernel)

def t_100110 : Tree.T := (.leaf 10 11 7436 4360)

theorem g_100110 : Tree.Good D 7436 4360 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_100110 _ _ (by decide +kernel)

def t_1001110 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 2 7679 5384) (.node 9 (.leaf 0 9 8191 5416) (.leaf 5 9 8191 5928))) (.node 5 (.leaf 0 6 7679 5400) (.leaf 5 8 7679 5432))) (.leaf 1 7 7631 5385)) (.node 0 (.node 4 (.node 5 (.leaf 0 11 7679 5512) (.leaf 0 2 7679 5544)) (.node 5 (.node 9 (.leaf 5 9 8191 5528) (.leaf 4 8 8191 6040)) (.leaf 0 6 7679 5560))) (.node 4 (.node 5 (.leaf 0 10 7679 5513) (.leaf 5 7 7679 5545)) (.node 5 (.leaf 0 12 7679 5529) (.node 9 (.leaf 0 8 8191 5561) (.leaf 8 9 8191 6073)))))) (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 2 7679 5448) (.leaf 3 5 7679 5480)) (.node 5 (.leaf 1 5 7679 5464) (.node 9 (.leaf 0 9 8191 5496) (.leaf 5 9 8191 6008)))) (.node 4 (.node 5 (.node 9 (.leaf 2 9 8191 5449) (.leaf 0 9 8191 5961)) (.leaf 3 5 7679 5481)) (.node 5 (.leaf 0 6 7679 5465) (.node 9 (.leaf 0 5 8191 5497) (.leaf 0 9 8191 6009))))) (.node 0 (.node 4 (.node 5 (.leaf 0 11 7679 5576) (.leaf 0 2 7679 5608)) (.node 5 (.node 9 (.leaf 5 9 8191 5592) (.leaf 6 9 8191 6104)) (.node 9 (.leaf 5 6 8191 5624) (.leaf 5 9 8191 6136)))) (.node 4 (.node 5 (.leaf 0 10 7679 5577) (.leaf 3 5 7679 5609)) (.node 5 (.leaf 0 12 7679 5593) (.leaf 0 6 7679 5625))))))

theorem g_1001110 : Tree.Good D 7438 5384 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1001110 _ _ (by decide +kernel)

def t_1001111 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 2 7679 5386) (.leaf 1 5 7679 5418)) (.node 5 (.node 9 (.leaf 5 9 8191 5402) (.leaf 4 8 8191 5914)) (.node 9 (.leaf 0 9 8191 5434) (.leaf 5 9 8191 5946)))) (.node 4 (.node 5 (.node 9 (.leaf 2 9 8191 5387) (.leaf 0 9 8191 5899)) (.leaf 1 5 7679 5419)) (.node 5 (.node 9 (.leaf 4 8 8191 5403) (.leaf 0 9 8191 5915)) (.node 9 (.leaf 0 5 8191 5435) (.leaf 0 9 8191 5947))))) (.node 0 (.node 4 (.node 5 (.leaf 0 11 7679 5514) (.leaf 0 2 7679 5546)) (.node 5 (.node 9 (.leaf 5 9 8191 5530) (.leaf 4 8 8191 6042)) (.node 9 (.leaf 4 8 8191 5562) (.leaf 5 9 8191 6074)))) (.leaf 1 7 7631 5515))) (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 2 7679 5450) (.node 9 (.leaf 0 9 8191 5482) (.leaf 5 9 8191 5994))) (.node 5 (.node 9 (.leaf 5 9 8191 5466) (.leaf 1 4 8191 5978)) (.leaf 1 5 7679 5498))) (.node 4 (.node 5 (.leaf 5 7 7679 5451) (.node 9 (.leaf 0 5 8191 5483) (.leaf 0 9 8191 5995))) (.node 5 (.node 9 (.leaf 1 4 8191 5467) (.leaf 0 9 8191 5979)) (.leaf 1 5 7679 5499)))) (.node 0 (.node 4 (.node 5 (.leaf 0 11 7679 5578) (.leaf 0 2 7679 5610)) (.node 5 (.node 9 (.leaf 5 9 8191 5594) (.leaf 1 4 8191 6106)) (.node 9 (.leaf 1 4 8191 5626) (.leaf 5 9 8191 6138)))) (.node 4 (.node 5 (.leaf 0 10 7679 5579) (.leaf 5 7 7679 5611)) (.node 5 (.leaf 0 12 7679 5595) (.node 9 (.leaf 4 8 8191 5627) (.leaf 1 9 8191 6139)))))))

theorem g_1001111 : Tree.Good D 7438 5386 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1001111 _ _ (by decide +kernel)

def t_101000 : Tree.T := (.leaf 10 11 7436 260)

theorem g_101000 : Tree.Good D 7436 260 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_101000 _ _ (by decide +kernel)

def t_101001 : Tree.T := (.leaf 2 10 7436 1284)

theorem g_101001 : Tree.Good D 7436 1284 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_101001 _ _ (by decide +kernel)

def t_101010 : Tree.T := (.leaf 10 11 7436 4356)

theorem g_101010 : Tree.Good D 7436 4356 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_101010 _ _ (by decide +kernel)

def t_101011 : Tree.T := (.leaf 2 10 7436 5380)

theorem g_101011 : Tree.Good D 7436 5380 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_101011 _ _ (by decide +kernel)

def t_1011000 : Tree.T := (.node 6 (.node 7 (.leaf 3 8 7630 268) (.node 0 (.leaf 3 7 7631 396) (.leaf 7 8 7631 397))) (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 11 7679 332) (.node 9 (.leaf 0 9 8191 364) (.leaf 5 9 8191 876))) (.node 5 (.node 9 (.leaf 5 9 8191 348) (.leaf 6 9 8191 860)) (.leaf 5 8 7679 380))) (.node 4 (.node 5 (.leaf 0 2 7679 333) (.node 9 (.leaf 0 5 8191 365) (.leaf 0 9 8191 877))) (.node 5 (.leaf 0 6 7679 349) (.leaf 5 8 7679 381)))) (.node 0 (.leaf 3 7 7631 460) (.node 4 (.node 5 (.node 9 (.leaf 1 4 8191 461) (.leaf 2 9 8191 973)) (.leaf 0 2 7679 493)) (.node 5 (.node 9 (.leaf 4 8 8191 477) (.leaf 6 9 8191 989)) (.leaf 0 6 7679 509))))))

theorem g_1011000 : Tree.Good D 7438 268 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1011000 _ _ (by decide +kernel)

def t_1011001 : Tree.T := (.leaf 1 8 7438 270)

theorem g_1011001 : Tree.Good D 7438 270 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1011001 _ _ (by decide +kernel)

def t_1011010 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 11 7679 1292) (.leaf 3 5 7679 1324)) (.node 5 (.leaf 0 6 7679 1308) (.node 9 (.leaf 0 9 8191 1340) (.leaf 5 9 8191 1852)))) (.leaf 1 7 7631 1293)) (.leaf 3 8 7630 1420)) (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 11 7679 1356) (.node 9 (.leaf 0 9 8191 1388) (.leaf 5 9 8191 1900))) (.node 5 (.leaf 1 5 7679 1372) (.node 9 (.leaf 0 9 8191 1404) (.leaf 5 9 8191 1916)))) (.node 4 (.node 5 (.leaf 0 2 7679 1357) (.node 9 (.leaf 0 5 8191 1389) (.leaf 0 9 8191 1901))) (.node 5 (.leaf 0 6 7679 1373) (.node 9 (.leaf 0 5 8191 1405) (.leaf 0 9 8191 1917))))) (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 1484) (.leaf 2 9 8191 1996)) (.leaf 0 11 7679 1516)) (.node 5 (.leaf 0 12 7679 1500) (.leaf 5 8 7679 1532))) (.leaf 3 7 7631 1485))))

theorem g_1011010 : Tree.Good D 7438 1292 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1011010 _ _ (by decide +kernel)

def t_1011011 : Tree.T := (.leaf 1 8 7438 1294)

theorem g_1011011 : Tree.Good D 7438 1294 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1011011 _ _ (by decide +kernel)

def t_1011100 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 11 7679 4364) (.leaf 3 5 7679 4396)) (.node 5 (.leaf 0 6 7679 4380) (.leaf 5 8 7679 4412))) (.leaf 1 7 7631 4365)) (.node 0 (.node 4 (.node 5 (.leaf 0 10 7679 4492) (.leaf 0 11 7679 4524)) (.node 5 (.node 9 (.leaf 5 9 8191 4508) (.leaf 4 8 8191 5020)) (.leaf 0 6 7679 4540))) (.leaf 3 7 7631 4493))) (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 11 7679 4428) (.node 9 (.leaf 0 9 8191 4460) (.leaf 5 9 8191 4972))) (.node 5 (.leaf 1 5 7679 4444) (.node 9 (.leaf 0 9 8191 4476) (.leaf 5 9 8191 4988)))) (.node 4 (.node 5 (.leaf 0 2 7679 4429) (.node 9 (.leaf 0 5 8191 4461) (.leaf 0 9 8191 4973))) (.node 5 (.leaf 0 6 7679 4445) (.node 9 (.leaf 0 5 8191 4477) (.leaf 0 9 8191 4989))))) (.node 0 (.node 4 (.node 5 (.leaf 0 10 7679 4556) (.leaf 0 11 7679 4588)) (.node 5 (.node 9 (.leaf 5 9 8191 4572) (.leaf 6 9 8191 5084)) (.node 9 (.leaf 5 6 8191 4604) (.leaf 5 9 8191 5116)))) (.leaf 3 7 7631 4557))))

theorem g_1011100 : Tree.Good D 7438 4364 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1011100 _ _ (by decide +kernel)

def t_1011101 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 11 7679 4366) (.leaf 1 5 7679 4398)) (.node 5 (.node 9 (.leaf 5 9 8191 4382) (.leaf 4 8 8191 4894)) (.node 9 (.leaf 0 9 8191 4414) (.leaf 5 9 8191 4926)))) (.node 4 (.node 5 (.leaf 0 2 7679 4367) (.leaf 1 5 7679 4399)) (.node 5 (.node 9 (.leaf 4 8 8191 4383) (.leaf 0 9 8191 4895)) (.node 9 (.leaf 0 5 8191 4415) (.leaf 0 9 8191 4927))))) (.leaf 1 3 7630 4494)) (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 11 7679 4430) (.leaf 3 5 7679 4462)) (.node 5 (.node 9 (.leaf 5 9 8191 4446) (.leaf 1 4 8191 4958)) (.leaf 1 5 7679 4478))) (.node 4 (.node 5 (.leaf 0 2 7679 4431) (.leaf 3 5 7679 4463)) (.node 5 (.node 9 (.leaf 1 4 8191 4447) (.leaf 0 9 8191 4959)) (.leaf 1 5 7679 4479)))) (.node 0 (.node 4 (.node 5 (.leaf 0 10 7679 4558) (.leaf 0 11 7679 4590)) (.node 5 (.node 9 (.leaf 5 9 8191 4574) (.leaf 1 4 8191 5086)) (.node 9 (.leaf 1 4 8191 4606) (.leaf 5 9 8191 5118)))) (.leaf 3 7 7631 4559))))

theorem g_1011101 : Tree.Good D 7438 4366 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1011101 _ _ (by decide +kernel)

def t_1011110 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 11 7679 5388) (.leaf 3 5 7679 5420)) (.node 5 (.leaf 0 6 7679 5404) (.node 9 (.leaf 0 9 8191 5436) (.leaf 5 9 8191 5948)))) (.leaf 1 7 7631 5389)) (.node 0 (.node 4 (.node 5 (.leaf 1 5 7679 5516) (.leaf 0 11 7679 5548)) (.node 5 (.node 9 (.leaf 5 9 8191 5532) (.leaf 4 8 8191 6044)) (.leaf 0 6 7679 5564))) (.node 4 (.node 5 (.leaf 0 10 7679 5517) (.leaf 0 2 7679 5549)) (.node 5 (.leaf 0 12 7679 5533) (.leaf 5 8 7679 5565))))) (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 11 7679 5452) (.node 9 (.leaf 0 9 8191 5484) (.leaf 5 9 8191 5996))) (.node 5 (.node 9 (.leaf 5 9 8191 5468) (.leaf 6 9 8191 5980)) (.node 9 (.leaf 0 9 8191 5500) (.leaf 5 9 8191 6012)))) (.node 4 (.node 5 (.leaf 0 2 7679 5453) (.node 9 (.leaf 0 5 8191 5485) (.leaf 0 9 8191 5997))) (.node 5 (.leaf 0 6 7679 5469) (.node 9 (.leaf 0 5 8191 5501) (.leaf 0 9 8191 6013))))) (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 5580) (.leaf 2 9 8191 6092)) (.leaf 0 11 7679 5612)) (.node 5 (.leaf 1 5 7679 5596) (.node 9 (.leaf 5 6 8191 5628) (.leaf 5 9 8191 6140)))) (.node 4 (.node 5 (.leaf 0 10 7679 5581) (.leaf 0 2 7679 5613)) (.node 5 (.leaf 0 12 7679 5597) (.leaf 0 6 7679 5629))))))

theorem g_1011110 : Tree.Good D 7438 5388 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1011110 _ _ (by decide +kernel)

def t_1011111 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 11 7679 5390) (.node 9 (.leaf 0 9 8191 5422) (.leaf 5 9 8191 5934))) (.node 5 (.node 9 (.leaf 5 9 8191 5406) (.leaf 4 8 8191 5918)) (.leaf 5 8 7679 5438))) (.node 4 (.node 5 (.leaf 0 2 7679 5391) (.node 9 (.leaf 0 5 8191 5423) (.leaf 0 9 8191 5935))) (.node 5 (.node 9 (.leaf 4 8 8191 5407) (.leaf 0 9 8191 5919)) (.leaf 5 8 7679 5439)))) (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 5518) (.leaf 2 9 8191 6030)) (.leaf 0 11 7679 5550)) (.node 5 (.node 9 (.leaf 5 9 8191 5534) (.leaf 4 8 8191 6046)) (.node 9 (.leaf 4 8 8191 5566) (.leaf 5 9 8191 6078)))) (.leaf 1 7 7631 5519))) (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 11 7679 5454) (.leaf 3 5 7679 5486)) (.node 5 (.node 9 (.leaf 5 9 8191 5470) (.leaf 1 4 8191 5982)) (.node 9 (.leaf 0 9 8191 5502) (.leaf 5 9 8191 6014)))) (.node 4 (.node 5 (.leaf 0 2 7679 5455) (.leaf 3 5 7679 5487)) (.node 5 (.node 9 (.leaf 1 4 8191 5471) (.leaf 0 9 8191 5983)) (.node 9 (.leaf 0 5 8191 5503) (.leaf 0 9 8191 6015))))) (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 5582) (.leaf 2 9 8191 6094)) (.leaf 0 11 7679 5614)) (.node 5 (.node 9 (.leaf 5 9 8191 5598) (.leaf 1 4 8191 6110)) (.leaf 1 5 7679 5630))) (.node 4 (.node 5 (.leaf 0 10 7679 5583) (.leaf 0 2 7679 5615)) (.node 5 (.leaf 0 12 7679 5599) (.leaf 1 5 7679 5631))))))

theorem g_1011111 : Tree.Good D 7438 5390 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1011111 _ _ (by decide +kernel)

def t_1100000 : Tree.T := (.node 6 (.leaf 6 12 7502 2304) (.node 7 (.node 0 (.leaf 3 7 7631 2368) (.node 4 (.node 5 (.leaf 5 7 7679 2369) (.node 9 (.leaf 0 5 8191 2401) (.leaf 0 9 8191 2913))) (.node 5 (.leaf 0 6 7679 2385) (.leaf 5 8 7679 2417)))) (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 2496) (.leaf 1 4 8191 3008)) (.leaf 0 10 7679 2528)) (.node 5 (.node 9 (.leaf 5 9 8191 2512) (.leaf 6 9 8191 3024)) (.leaf 0 12 7679 2544))) (.node 4 (.node 5 (.leaf 0 11 7679 2497) (.leaf 5 7 7679 2529)) (.node 5 (.node 9 (.leaf 9 12 8191 2513) (.leaf 6 9 8191 3025)) (.leaf 0 6 7679 2545))))))

theorem g_1100000 : Tree.Good D 7438 2304 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1100000 _ _ (by decide +kernel)

def t_1100001 : Tree.T := (.node 6 (.node 7 (.node 0 (.leaf 3 7 7631 2306) (.node 4 (.node 5 (.node 9 (.leaf 9 10 8191 2307) (.leaf 0 9 8191 2819)) (.leaf 1 5 7679 2339)) (.node 5 (.node 9 (.leaf 9 12 8191 2323) (.leaf 0 9 8191 2835)) (.node 9 (.leaf 0 5 8191 2355) (.leaf 0 9 8191 2867))))) (.node 0 (.leaf 1 7 7631 2434) (.leaf 7 8 7631 2435))) (.node 7 (.node 0 (.leaf 3 7 7631 2370) (.node 4 (.node 5 (.leaf 3 5 7679 2371) (.node 9 (.leaf 0 5 8191 2403) (.leaf 0 9 8191 2915))) (.node 5 (.node 9 (.leaf 1 4 8191 2387) (.leaf 0 9 8191 2899)) (.leaf 1 5 7679 2419)))) (.node 0 (.node 4 (.node 5 (.leaf 3 5 7679 2498) (.leaf 0 10 7679 2530)) (.node 5 (.node 9 (.leaf 5 9 8191 2514) (.leaf 1 4 8191 3026)) (.leaf 0 12 7679 2546))) (.node 4 (.node 5 (.leaf 0 11 7679 2499) (.node 9 (.leaf 2 9 8191 2531) (.leaf 7 9 8191 3043))) (.node 5 (.node 9 (.leaf 1 4 8191 2515) (.leaf 2 3 8191 3027)) (.node 9 (.leaf 2 3 8191 2547) (.leaf 0 8 8191 3059)))))))

theorem g_1100001 : Tree.Good D 7438 2306 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1100001 _ _ (by decide +kernel)

def t_1100010 : Tree.T := (.node 6 (.leaf 6 12 7502 3328) (.node 7 (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 3392) (.leaf 9 10 8191 3904)) (.leaf 0 2 7679 3424)) (.node 5 (.leaf 0 12 7679 3408) (.node 9 (.leaf 0 9 8191 3440) (.leaf 5 9 8191 3952)))) (.leaf 3 7 7631 3393)) (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 3520) (.leaf 9 10 8191 4032)) (.node 9 (.leaf 2 9 8191 3552) (.leaf 5 9 8191 4064))) (.node 5 (.leaf 1 5 7679 3536) (.leaf 0 12 7679 3568))) (.node 4 (.node 5 (.leaf 0 11 7679 3521) (.leaf 0 10 7679 3553)) (.node 5 (.leaf 1 5 7679 3537) (.leaf 0 6 7679 3569))))))

theorem g_1100010 : Tree.Good D 7438 3328 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1100010 _ _ (by decide +kernel)

def t_1100011 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 5 7 7679 3330) (.leaf 0 2 7679 3362)) (.node 5 (.leaf 0 12 7679 3346) (.node 9 (.leaf 0 9 8191 3378) (.leaf 5 9 8191 3890)))) (.leaf 3 7 7631 3331)) (.node 0 (.leaf 1 7 7631 3458) (.leaf 7 8 7631 3459))) (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 3 5 7679 3394) (.leaf 0 2 7679 3426)) (.node 5 (.leaf 0 12 7679 3410) (.leaf 5 8 7679 3442))) (.leaf 3 7 7631 3395)) (.node 0 (.node 4 (.node 5 (.leaf 3 5 7679 3522) (.node 9 (.leaf 2 9 8191 3554) (.leaf 5 9 8191 4066))) (.node 5 (.node 9 (.leaf 5 9 8191 3538) (.leaf 1 4 8191 4050)) (.leaf 0 12 7679 3570))) (.node 4 (.node 5 (.leaf 0 11 7679 3523) (.leaf 0 10 7679 3555)) (.node 5 (.node 9 (.leaf 1 4 8191 3539) (.leaf 2 3 8191 4051)) (.leaf 1 5 7679 3571))))))

theorem g_1100011 : Tree.Good D 7438 3330 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1100011 _ _ (by decide +kernel)

def t_1100100 : Tree.T := (.node 6 (.node 7 (.node 0 (.leaf 1 7 7631 6400) (.leaf 3 7 7631 6401)) (.leaf 1 3 7630 6528)) (.leaf 6 12 7502 6464))

theorem g_1100100 : Tree.Good D 7438 6400 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1100100 _ _ (by decide +kernel)

def t_1100101 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 10 7679 6402) (.leaf 0 2 7679 6434)) (.node 5 (.node 9 (.leaf 5 9 8191 6418) (.leaf 9 12 8191 6930)) (.node 9 (.leaf 0 9 8191 6450) (.leaf 5 9 8191 6962)))) (.leaf 3 7 7631 6403)) (.node 0 (.leaf 1 7 7631 6530) (.node 4 (.node 5 (.leaf 0 11 7679 6531) (.leaf 1 5 7679 6563)) (.node 5 (.node 9 (.leaf 1 11 8191 6547) (.leaf 9 12 8191 7059)) (.leaf 0 12 7679 6579))))) (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 10 7679 6466) (.leaf 0 2 7679 6498)) (.node 5 (.node 9 (.leaf 5 9 8191 6482) (.leaf 1 4 8191 6994)) (.node 9 (.leaf 0 9 8191 6514) (.leaf 5 9 8191 7026)))) (.leaf 3 7 7631 6467)) (.node 0 (.node 4 (.node 5 (.leaf 3 5 7679 6594) (.leaf 0 10 7679 6626)) (.node 5 (.node 9 (.leaf 5 9 8191 6610) (.leaf 1 4 8191 7122)) (.leaf 1 5 7679 6642))) (.node 4 (.node 5 (.leaf 0 11 7679 6595) (.leaf 5 7 7679 6627)) (.node 5 (.node 9 (.leaf 1 4 8191 6611) (.leaf 9 12 8191 7123)) (.leaf 0 12 7679 6643))))))

theorem g_1100101 : Tree.Good D 7438 6402 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1100101 _ _ (by decide +kernel)

def t_1100110 : Tree.T := (.node 6 (.node 7 (.node 0 (.leaf 1 7 7631 7424) (.node 4 (.node 5 (.leaf 0 10 7679 7425) (.node 9 (.leaf 0 5 8191 7457) (.leaf 0 9 8191 7969))) (.node 5 (.leaf 0 12 7679 7441) (.node 9 (.leaf 0 5 8191 7473) (.leaf 0 9 8191 7985))))) (.node 0 (.node 4 (.node 5 (.leaf 3 5 7679 7552) (.node 9 (.leaf 2 9 8191 7584) (.leaf 5 9 8191 8096))) (.node 5 (.node 9 (.leaf 5 9 8191 7568) (.leaf 9 12 8191 8080)) (.leaf 0 6 7679 7600))) (.node 4 (.node 5 (.leaf 0 11 7679 7553) (.leaf 0 10 7679 7585)) (.node 5 (.node 9 (.leaf 6 9 8191 7569) (.leaf 9 12 8191 8081)) (.leaf 0 12 7679 7601))))) (.leaf 6 12 7502 7488))

theorem g_1100110 : Tree.Good D 7438 7424 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1100110 _ _ (by decide +kernel)

def t_1100111 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 7426) (.leaf 9 10 8191 7938)) (.leaf 0 2 7679 7458)) (.node 5 (.node 9 (.leaf 5 9 8191 7442) (.leaf 9 12 8191 7954)) (.leaf 5 8 7679 7474))) (.node 4 (.node 5 (.leaf 0 10 7679 7427) (.node 9 (.leaf 0 5 8191 7459) (.leaf 0 9 8191 7971))) (.node 5 (.leaf 0 12 7679 7443) (.leaf 5 8 7679 7475)))) (.node 0 (.leaf 1 7 7631 7554) (.node 4 (.node 5 (.leaf 0 11 7679 7555) (.leaf 0 10 7679 7587)) (.node 5 (.node 9 (.leaf 7 11 8191 7571) (.leaf 9 12 8191 8083)) (.leaf 0 12 7679 7603))))) (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 3 5 7679 7490) (.leaf 0 2 7679 7522)) (.node 5 (.node 9 (.leaf 5 9 8191 7506) (.leaf 1 4 8191 8018)) (.node 9 (.leaf 0 9 8191 7538) (.leaf 5 9 8191 8050)))) (.node 4 (.node 5 (.leaf 0 10 7679 7491) (.node 9 (.leaf 0 5 8191 7523) (.leaf 0 9 8191 8035))) (.node 5 (.leaf 0 12 7679 7507) (.node 9 (.leaf 0 5 8191 7539) (.leaf 0 9 8191 8051))))) (.node 0 (.node 4 (.node 5 (.leaf 3 5 7679 7618) (.node 9 (.leaf 2 9 8191 7650) (.leaf 5 9 8191 8162))) (.node 5 (.node 9 (.leaf 5 9 8191 7634) (.leaf 1 4 8191 8146)) (.node 9 (.leaf 1 4 8191 7666) (.leaf 5 9 8191 8178)))) (.node 4 (.node 5 (.leaf 0 11 7679 7619) (.leaf 0 10 7679 7651)) (.node 5 (.node 9 (.leaf 1 4 8191 7635) (.leaf 9 12 8191 8147)) (.leaf 0 12 7679 7667))))))

theorem g_1100111 : Tree.Good D 7438 7426 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1100111 _ _ (by decide +kernel)

def t_1101000 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 5 7 7679 2312) (.leaf 0 2 7679 2344)) (.node 5 (.leaf 0 6 7679 2328) (.node 9 (.leaf 0 9 8191 2360) (.leaf 5 9 8191 2872)))) (.leaf 1 7 7631 2313)) (.node 0 (.leaf 3 7 7631 2440) (.node 4 (.node 5 (.leaf 0 11 7679 2441) (.leaf 3 5 7679 2473)) (.node 5 (.node 9 (.leaf 6 9 8191 2457) (.leaf 7 11 8191 2969)) (.node 9 (.leaf 7 11 8191 2489) (.leaf 8 11 8191 3001)))))) (.node 7 (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 2376) (.leaf 1 4 8191 2888)) (.leaf 0 2 7679 2408)) (.node 5 (.node 9 (.leaf 5 9 8191 2392) (.leaf 6 9 8191 2904)) (.node 9 (.leaf 0 9 8191 2424) (.leaf 5 9 8191 2936)))) (.node 4 (.node 5 (.leaf 5 7 7679 2377) (.node 9 (.leaf 0 5 8191 2409) (.leaf 0 9 8191 2921))) (.node 5 (.leaf 0 6 7679 2393) (.node 9 (.leaf 0 5 8191 2425) (.leaf 0 9 8191 2937))))) (.node 0 (.leaf 3 7 7631 2504) (.node 4 (.node 5 (.leaf 0 11 7679 2505) (.leaf 5 7 7679 2537)) (.node 5 (.node 9 (.leaf 7 11 8191 2521) (.leaf 6 9 8191 3033)) (.leaf 0 6 7679 2553))))))

theorem g_1101000 : Tree.Good D 7438 2312 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1101000 _ _ (by decide +kernel)

def t_1101001 : Tree.T := (.node 6 (.node 7 (.leaf 1 3 7630 2314) (.node 0 (.leaf 3 7 7631 2442) (.leaf 1 7 7631 2443))) (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 5 7 7679 2378) (.leaf 0 2 7679 2410)) (.node 5 (.node 9 (.leaf 5 9 8191 2394) (.leaf 1 4 8191 2906)) (.node 9 (.leaf 0 9 8191 2426) (.leaf 5 9 8191 2938)))) (.node 4 (.node 5 (.node 9 (.leaf 2 5 8191 2379) (.leaf 0 9 8191 2891)) (.leaf 3 5 7679 2411)) (.node 5 (.node 9 (.leaf 1 4 8191 2395) (.leaf 0 9 8191 2907)) (.node 9 (.leaf 0 5 8191 2427) (.leaf 0 9 8191 2939))))) (.node 0 (.leaf 3 7 7631 2506) (.node 4 (.node 5 (.leaf 0 11 7679 2507) (.leaf 3 5 7679 2539)) (.node 5 (.node 9 (.leaf 1 4 8191 2523) (.leaf 7 11 8191 3035)) (.node 9 (.leaf 7 11 8191 2555) (.leaf 0 1 8191 3067)))))))

theorem g_1101001 : Tree.Good D 7438 2314 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1101001 _ _ (by decide +kernel)

def t_110101 : Tree.T := (.leaf 10 11 7436 3336)

theorem g_110101 : Tree.Good D 7436 3336 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_110101 _ _ (by decide +kernel)

def t_1101100 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 1 5 7679 6408) (.leaf 0 2 7679 6440)) (.node 5 (.leaf 0 6 7679 6424) (.node 9 (.leaf 0 9 8191 6456) (.leaf 5 9 8191 6968)))) (.leaf 1 7 7631 6409)) (.node 0 (.node 4 (.node 5 (.leaf 0 10 7679 6536) (.leaf 3 5 7679 6568)) (.node 5 (.node 9 (.leaf 5 9 8191 6552) (.leaf 3 11 8191 7064)) (.leaf 0 6 7679 6584))) (.leaf 3 7 7631 6537))) (.node 7 (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 6472) (.leaf 1 4 8191 6984)) (.leaf 0 2 7679 6504)) (.node 5 (.leaf 1 5 7679 6488) (.node 9 (.leaf 0 9 8191 6520) (.leaf 5 9 8191 7032)))) (.node 4 (.node 5 (.node 9 (.leaf 1 4 8191 6473) (.leaf 0 9 8191 6985)) (.node 9 (.leaf 0 5 8191 6505) (.leaf 0 9 8191 7017))) (.node 5 (.leaf 0 6 7679 6489) (.node 9 (.leaf 0 5 8191 6521) (.leaf 0 9 8191 7033))))) (.node 0 (.node 4 (.node 5 (.leaf 0 10 7679 6600) (.node 9 (.leaf 2 9 8191 6632) (.leaf 5 9 8191 7144))) (.node 5 (.node 9 (.leaf 5 9 8191 6616) (.leaf 6 9 8191 7128)) (.node 9 (.leaf 5 6 8191 6648) (.leaf 5 9 8191 7160)))) (.leaf 3 7 7631 6601))))

theorem g_1101100 : Tree.Good D 7438 6408 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1101100 _ _ (by decide +kernel)

def t_1101101 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 5 7 7679 6410) (.leaf 0 2 7679 6442)) (.node 5 (.node 9 (.leaf 5 9 8191 6426) (.leaf 1 11 8191 6938)) (.node 9 (.leaf 0 9 8191 6458) (.leaf 5 9 8191 6970)))) (.node 4 (.node 5 (.node 9 (.leaf 2 5 8191 6411) (.leaf 0 9 8191 6923)) (.leaf 1 5 7679 6443)) (.node 5 (.node 9 (.leaf 1 11 8191 6427) (.leaf 0 9 8191 6939)) (.node 9 (.leaf 0 5 8191 6459) (.leaf 0 9 8191 6971))))) (.leaf 1 3 7630 6538)) (.node 7 (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 6474) (.leaf 2 5 8191 6986)) (.leaf 0 2 7679 6506)) (.node 5 (.node 9 (.leaf 5 9 8191 6490) (.leaf 1 4 8191 7002)) (.leaf 1 5 7679 6522))) (.node 4 (.node 5 (.leaf 5 7 7679 6475) (.leaf 3 5 7679 6507)) (.node 5 (.node 9 (.leaf 1 4 8191 6491) (.leaf 0 9 8191 7003)) (.leaf 1 5 7679 6523)))) (.node 0 (.node 4 (.node 5 (.leaf 0 10 7679 6602) (.leaf 3 5 7679 6634)) (.node 5 (.node 9 (.leaf 5 9 8191 6618) (.leaf 1 4 8191 7130)) (.node 9 (.leaf 1 4 8191 6650) (.leaf 5 9 8191 7162)))) (.leaf 3 7 7631 6603))))

theorem g_1101101 : Tree.Good D 7438 6410 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1101101 _ _ (by decide +kernel)

def t_110111 : Tree.T := (.leaf 10 11 7436 7432)

theorem g_110111 : Tree.Good D 7436 7432 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_110111 _ _ (by decide +kernel)

def t_1110000 : Tree.T := (.node 6 (.leaf 6 12 7502 2308) (.node 7 (.node 0 (.leaf 3 7 7631 2372) (.node 4 (.node 5 (.leaf 0 11 7679 2373) (.leaf 0 2 7679 2405)) (.node 5 (.leaf 0 6 7679 2389) (.node 9 (.leaf 0 5 8191 2421) (.leaf 0 9 8191 2933))))) (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 2500) (.leaf 1 4 8191 3012)) (.leaf 0 10 7679 2532)) (.node 5 (.leaf 1 5 7679 2516) (.leaf 0 12 7679 2548))) (.node 4 (.node 5 (.node 9 (.leaf 9 10 8191 2501) (.leaf 9 11 8191 3013)) (.leaf 0 11 7679 2533)) (.node 5 (.leaf 1 5 7679 2517) (.leaf 0 6 7679 2549))))))

theorem g_1110000 : Tree.Good D 7438 2308 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1110000 _ _ (by decide +kernel)

def t_1110001 : Tree.T := (.node 6 (.node 7 (.node 0 (.leaf 3 7 7631 2310) (.node 4 (.node 5 (.leaf 0 11 7679 2311) (.leaf 0 2 7679 2343)) (.node 5 (.node 9 (.leaf 9 12 8191 2327) (.leaf 0 9 8191 2839)) (.node 9 (.leaf 0 5 8191 2359) (.leaf 0 9 8191 2871))))) (.node 0 (.leaf 1 7 7631 2438) (.leaf 7 8 7631 2439))) (.node 7 (.node 0 (.leaf 3 7 7631 2374) (.node 4 (.node 5 (.leaf 0 11 7679 2375) (.leaf 0 2 7679 2407)) (.node 5 (.node 9 (.leaf 1 4 8191 2391) (.leaf 0 9 8191 2903)) (.leaf 5 8 7679 2423)))) (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 2502) (.leaf 9 11 8191 3014)) (.leaf 0 10 7679 2534)) (.node 5 (.node 9 (.leaf 5 9 8191 2518) (.leaf 1 4 8191 3030)) (.leaf 0 12 7679 2550))) (.node 4 (.node 5 (.node 9 (.leaf 9 10 8191 2503) (.leaf 9 11 8191 3015)) (.leaf 0 11 7679 2535)) (.node 5 (.node 9 (.leaf 1 4 8191 2519) (.leaf 7 11 8191 3031)) (.leaf 1 5 7679 2551))))))

theorem g_1110001 : Tree.Good D 7438 2310 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1110001 _ _ (by decide +kernel)

def t_111001 : Tree.T := (.leaf 10 11 7436 3332)

theorem g_111001 : Tree.Good D 7436 3332 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_111001 _ _ (by decide +kernel)

def t_1110100 : Tree.T := (.node 6 (.node 7 (.node 0 (.leaf 1 7 7631 6404) (.leaf 3 7 7631 6405)) (.leaf 1 3 7630 6532)) (.leaf 6 12 7502 6468))

theorem g_1110100 : Tree.Good D 7438 6404 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1110100 _ _ (by decide +kernel)

def t_1110101 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 10 7679 6406) (.node 9 (.leaf 0 9 8191 6438) (.leaf 5 9 8191 6950))) (.node 5 (.node 9 (.leaf 5 9 8191 6422) (.leaf 9 12 8191 6934)) (.leaf 5 8 7679 6454))) (.leaf 3 7 7631 6407)) (.node 0 (.leaf 1 7 7631 6534) (.node 4 (.node 5 (.leaf 3 5 7679 6535) (.leaf 0 11 7679 6567)) (.node 5 (.node 9 (.leaf 0 8 8191 6551) (.leaf 9 12 8191 7063)) (.leaf 0 12 7679 6583))))) (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 0 10 7679 6470) (.node 9 (.leaf 0 9 8191 6502) (.leaf 5 9 8191 7014))) (.node 5 (.node 9 (.leaf 5 9 8191 6486) (.leaf 1 4 8191 6998)) (.node 9 (.leaf 0 9 8191 6518) (.leaf 5 9 8191 7030)))) (.leaf 3 7 7631 6471)) (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 6598) (.leaf 9 11 8191 7110)) (.leaf 0 10 7679 6630)) (.node 5 (.node 9 (.leaf 5 9 8191 6614) (.leaf 1 4 8191 7126)) (.node 9 (.leaf 1 4 8191 6646) (.leaf 5 9 8191 7158)))) (.node 4 (.node 5 (.node 9 (.leaf 9 10 8191 6599) (.leaf 9 11 8191 7111)) (.leaf 0 11 7679 6631)) (.node 5 (.node 9 (.leaf 1 4 8191 6615) (.leaf 9 12 8191 7127)) (.leaf 0 12 7679 6647))))))

theorem g_1110101 : Tree.Good D 7438 6406 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1110101 _ _ (by decide +kernel)

def t_111011 : Tree.T := (.leaf 10 11 7436 7428)

theorem g_111011 : Tree.Good D 7436 7428 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_111011 _ _ (by decide +kernel)

def t_1111000 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.leaf 1 5 7679 2316) (.leaf 5 8 7679 2348)) (.node 5 (.leaf 0 6 7679 2332) (.node 9 (.leaf 0 9 8191 2364) (.leaf 5 9 8191 2876)))) (.leaf 1 7 7631 2317)) (.node 0 (.leaf 3 7 7631 2444) (.node 4 (.node 5 (.node 9 (.leaf 2 3 8191 2445) (.leaf 9 11 8191 2957)) (.leaf 0 11 7679 2477)) (.node 5 (.node 9 (.leaf 6 9 8191 2461) (.leaf 2 3 8191 2973)) (.node 9 (.leaf 2 3 8191 2493) (.leaf 2 7 8191 3005)))))) (.node 7 (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 2380) (.leaf 1 4 8191 2892)) (.node 9 (.leaf 0 9 8191 2412) (.leaf 5 9 8191 2924))) (.node 5 (.leaf 1 5 7679 2396) (.leaf 5 8 7679 2428))) (.node 4 (.node 5 (.leaf 0 11 7679 2381) (.leaf 0 2 7679 2413)) (.node 5 (.leaf 0 6 7679 2397) (.leaf 5 8 7679 2429)))) (.node 0 (.leaf 3 7 7631 2508) (.node 4 (.node 5 (.node 9 (.leaf 1 4 8191 2509) (.leaf 9 11 8191 3021)) (.leaf 0 11 7679 2541)) (.node 5 (.node 9 (.leaf 2 3 8191 2525) (.leaf 6 9 8191 3037)) (.leaf 0 6 7679 2557))))))

theorem g_1111000 : Tree.Good D 7438 2316 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1111000 _ _ (by decide +kernel)

def t_1111001 : Tree.T := (.node 6 (.node 7 (.leaf 1 3 7630 2318) (.node 0 (.leaf 3 7 7631 2446) (.leaf 1 7 7631 2447))) (.node 7 (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 2382) (.leaf 9 11 8191 2894)) (.node 9 (.leaf 0 9 8191 2414) (.leaf 5 9 8191 2926))) (.node 5 (.node 9 (.leaf 5 9 8191 2398) (.leaf 1 4 8191 2910)) (.leaf 1 5 7679 2430))) (.node 4 (.node 5 (.leaf 0 11 7679 2383) (.leaf 0 2 7679 2415)) (.node 5 (.node 9 (.leaf 1 4 8191 2399) (.leaf 0 9 8191 2911)) (.leaf 1 5 7679 2431)))) (.node 0 (.leaf 3 7 7631 2510) (.node 4 (.node 5 (.node 9 (.leaf 2 3 8191 2511) (.leaf 9 11 8191 3023)) (.leaf 0 11 7679 2543)) (.node 5 (.node 9 (.leaf 1 4 8191 2527) (.leaf 2 3 8191 3039)) (.node 9 (.leaf 2 3 8191 2559) (.leaf 0 8 8191 3071)))))))

theorem g_1111001 : Tree.Good D 7438 2318 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1111001 _ _ (by decide +kernel)

def t_1111010 : Tree.T := (.node 6 (.node 7 (.leaf 3 8 7630 3340) (.node 0 (.node 4 (.node 5 (.leaf 1 5 7679 3468) (.leaf 5 8 7679 3500)) (.node 5 (.leaf 0 12 7679 3484) (.leaf 0 6 7679 3516))) (.leaf 3 7 7631 3469))) (.node 7 (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 3404) (.leaf 1 4 8191 3916)) (.node 9 (.leaf 0 9 8191 3436) (.leaf 5 9 8191 3948))) (.node 5 (.node 9 (.leaf 5 9 8191 3420) (.leaf 6 9 8191 3932)) (.node 9 (.leaf 0 9 8191 3452) (.leaf 5 9 8191 3964)))) (.node 4 (.node 5 (.leaf 0 11 7679 3405) (.leaf 0 2 7679 3437)) (.node 5 (.leaf 0 6 7679 3421) (.node 9 (.leaf 0 5 8191 3453) (.leaf 0 9 8191 3965))))) (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 3532) (.leaf 1 4 8191 4044)) (.node 9 (.leaf 1 4 8191 3564) (.leaf 5 9 8191 4076))) (.node 5 (.leaf 0 12 7679 3548) (.leaf 5 8 7679 3580))) (.leaf 3 7 7631 3533))))

theorem g_1111010 : Tree.Good D 7438 3340 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1111010 _ _ (by decide +kernel)

def t_1111011 : Tree.T := (.node 6 (.node 7 (.leaf 3 8 7630 3342) (.leaf 1 3 7630 3470)) (.node 7 (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 3406) (.leaf 9 11 8191 3918)) (.node 9 (.leaf 0 9 8191 3438) (.leaf 5 9 8191 3950))) (.node 5 (.node 9 (.leaf 5 9 8191 3422) (.leaf 1 4 8191 3934)) (.leaf 5 8 7679 3454))) (.node 4 (.node 5 (.leaf 0 11 7679 3407) (.leaf 0 2 7679 3439)) (.node 5 (.node 9 (.leaf 1 4 8191 3423) (.leaf 0 9 8191 3935)) (.leaf 5 8 7679 3455)))) (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 3534) (.leaf 9 11 8191 4046)) (.node 9 (.leaf 5 11 8191 3566) (.leaf 5 9 8191 4078))) (.node 5 (.leaf 0 12 7679 3550) (.leaf 1 5 7679 3582))) (.leaf 3 7 7631 3535))))

theorem g_1111011 : Tree.Good D 7438 3342 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1111011 _ _ (by decide +kernel)

def t_1111100 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 6412) (.leaf 9 11 8191 6924)) (.node 9 (.leaf 0 9 8191 6444) (.leaf 5 9 8191 6956))) (.node 5 (.leaf 0 6 7679 6428) (.leaf 5 8 7679 6460))) (.leaf 1 7 7631 6413)) (.node 0 (.node 4 (.node 5 (.leaf 0 10 7679 6540) (.node 9 (.leaf 5 11 8191 6572) (.leaf 5 9 8191 7084))) (.node 5 (.node 9 (.leaf 5 9 8191 6556) (.leaf 3 11 8191 7068)) (.leaf 0 6 7679 6588))) (.leaf 3 7 7631 6541))) (.node 7 (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 6476) (.leaf 1 4 8191 6988)) (.node 9 (.leaf 0 9 8191 6508) (.leaf 5 9 8191 7020))) (.node 5 (.node 9 (.leaf 5 9 8191 6492) (.leaf 6 9 8191 7004)) (.node 9 (.leaf 0 9 8191 6524) (.leaf 5 9 8191 7036)))) (.node 4 (.node 5 (.leaf 0 11 7679 6477) (.leaf 0 2 7679 6509)) (.node 5 (.leaf 0 6 7679 6493) (.node 9 (.leaf 0 5 8191 6525) (.leaf 0 9 8191 7037))))) (.node 0 (.node 4 (.node 5 (.leaf 0 10 7679 6604) (.node 9 (.leaf 1 4 8191 6636) (.leaf 5 9 8191 7148))) (.node 5 (.leaf 1 5 7679 6620) (.node 9 (.leaf 5 6 8191 6652) (.leaf 5 9 8191 7164)))) (.leaf 3 7 7631 6605))))

theorem g_1111100 : Tree.Good D 7438 6412 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1111100 _ _ (by decide +kernel)

def t_1111101 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 6414) (.leaf 9 11 8191 6926)) (.leaf 3 5 7679 6446)) (.node 5 (.node 9 (.leaf 5 9 8191 6430) (.leaf 8 12 8191 6942)) (.node 9 (.leaf 0 9 8191 6462) (.leaf 5 9 8191 6974)))) (.node 4 (.node 5 (.leaf 0 11 7679 6415) (.leaf 0 2 7679 6447)) (.node 5 (.node 9 (.leaf 8 12 8191 6431) (.leaf 0 9 8191 6943)) (.node 9 (.leaf 0 5 8191 6463) (.leaf 0 9 8191 6975))))) (.leaf 1 3 7630 6542)) (.node 7 (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 6478) (.leaf 9 11 8191 6990)) (.node 9 (.leaf 0 9 8191 6510) (.leaf 5 9 8191 7022))) (.node 5 (.node 9 (.leaf 5 9 8191 6494) (.leaf 1 4 8191 7006)) (.node 9 (.leaf 0 9 8191 6526) (.leaf 5 9 8191 7038)))) (.node 4 (.node 5 (.leaf 0 11 7679 6479) (.leaf 0 2 7679 6511)) (.node 5 (.node 9 (.leaf 1 4 8191 6495) (.leaf 0 9 8191 7007)) (.node 9 (.leaf 0 5 8191 6527) (.leaf 0 9 8191 7039))))) (.node 0 (.node 4 (.node 5 (.leaf 0 10 7679 6606) (.node 9 (.leaf 5 11 8191 6638) (.leaf 5 9 8191 7150))) (.node 5 (.node 9 (.leaf 5 9 8191 6622) (.leaf 1 4 8191 7134)) (.leaf 1 5 7679 6654))) (.leaf 3 7 7631 6607))))

theorem g_1111101 : Tree.Good D 7438 6414 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1111101 _ _ (by decide +kernel)

def t_1111110 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 7436) (.leaf 9 11 8191 7948)) (.node 9 (.leaf 0 9 8191 7468) (.leaf 5 9 8191 7980))) (.node 5 (.leaf 0 6 7679 7452) (.node 9 (.leaf 0 9 8191 7484) (.leaf 5 9 8191 7996)))) (.leaf 1 7 7631 7437)) (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 7564) (.leaf 9 11 8191 8076)) (.node 9 (.leaf 5 11 8191 7596) (.leaf 5 9 8191 8108))) (.node 5 (.node 9 (.leaf 5 9 8191 7580) (.leaf 3 11 8191 8092)) (.leaf 0 6 7679 7612))) (.node 4 (.node 5 (.leaf 0 10 7679 7565) (.leaf 0 11 7679 7597)) (.node 5 (.leaf 0 12 7679 7581) (.leaf 5 8 7679 7613))))) (.node 7 (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 7500) (.leaf 1 4 8191 8012)) (.node 9 (.leaf 0 9 8191 7532) (.leaf 5 9 8191 8044))) (.node 5 (.node 9 (.leaf 5 9 8191 7516) (.leaf 6 9 8191 8028)) (.node 9 (.leaf 0 9 8191 7548) (.leaf 5 9 8191 8060)))) (.node 4 (.node 5 (.leaf 0 11 7679 7501) (.leaf 0 2 7679 7533)) (.node 5 (.leaf 0 6 7679 7517) (.node 9 (.leaf 0 5 8191 7549) (.leaf 0 9 8191 8061))))) (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 7628) (.leaf 1 4 8191 8140)) (.node 9 (.leaf 1 4 8191 7660) (.leaf 5 9 8191 8172))) (.node 5 (.node 9 (.leaf 5 9 8191 7644) (.leaf 6 9 8191 8156)) (.node 9 (.leaf 5 6 8191 7676) (.leaf 5 9 8191 8188)))) (.node 4 (.node 5 (.leaf 0 10 7679 7629) (.leaf 0 11 7679 7661)) (.node 5 (.leaf 0 12 7679 7645) (.leaf 0 6 7679 7677))))))

theorem g_1111110 : Tree.Good D 7438 7436 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1111110 _ _ (by decide +kernel)

def t_1111111 : Tree.T := (.node 6 (.node 7 (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 7438) (.leaf 9 11 8191 7950)) (.leaf 3 5 7679 7470)) (.node 5 (.node 9 (.leaf 5 9 8191 7454) (.leaf 3 10 8191 7966)) (.leaf 5 8 7679 7486))) (.node 4 (.node 5 (.leaf 0 11 7679 7439) (.leaf 0 2 7679 7471)) (.node 5 (.node 9 (.leaf 0 8 8191 7455) (.leaf 0 9 8191 7967)) (.leaf 5 8 7679 7487)))) (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 7566) (.leaf 9 11 8191 8078)) (.leaf 3 5 7679 7598)) (.node 5 (.node 9 (.leaf 5 9 8191 7582) (.leaf 2 7 8191 8094)) (.node 9 (.leaf 2 7 8191 7614) (.leaf 5 9 8191 8126)))) (.leaf 1 7 7631 7567))) (.node 7 (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 7502) (.leaf 9 11 8191 8014)) (.node 9 (.leaf 0 9 8191 7534) (.leaf 5 9 8191 8046))) (.node 5 (.node 9 (.leaf 5 9 8191 7518) (.leaf 1 4 8191 8030)) (.node 9 (.leaf 0 9 8191 7550) (.leaf 5 9 8191 8062)))) (.node 4 (.node 5 (.leaf 0 11 7679 7503) (.leaf 0 2 7679 7535)) (.node 5 (.node 9 (.leaf 1 4 8191 7519) (.leaf 0 9 8191 8031)) (.node 9 (.leaf 0 5 8191 7551) (.leaf 0 9 8191 8063))))) (.node 0 (.node 4 (.node 5 (.node 9 (.leaf 5 9 8191 7630) (.leaf 9 11 8191 8142)) (.node 9 (.leaf 5 11 8191 7662) (.leaf 5 9 8191 8174))) (.node 5 (.node 9 (.leaf 5 9 8191 7646) (.leaf 1 4 8191 8158)) (.node 9 (.leaf 1 4 8191 7678) (.leaf 5 9 8191 8190)))) (.node 4 (.node 5 (.leaf 0 10 7679 7631) (.leaf 0 11 7679 7663)) (.node 5 (.leaf 0 12 7679 7647) (.node 9 (.leaf 2 3 8191 7679) .top))))))

theorem g_1111111 : Tree.Good D 7438 7438 :=
  Tree.good_of_check D 4 masks D_lt masks_spec t_1111111 _ _ (by decide +kernel)

end MultisetDim.Graph13
