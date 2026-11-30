module

public import MultisetDim.Graph17
public import MultisetDim.Counting

@[expose] public section

/-!
# No proper subset of `V(G)` is m-resolving, so `mdim G = 17`

Each subset `W` is written as a bit list `p ++ s` with `p` of length 11 and `s` of length 6. For every prefix `p`
a kernel computation finds, for each `s`, two distinct vertices with the same number of landmarks
at each distance.
-/

set_option linter.unusedSectionVars false

namespace MultisetDim.Graph17

/-- Two distinct vertices have the same distance counts towards `ofBits b`. -/
def Q (b : List Bool) : Prop := ∃ u v : Fin 17, u ≠ v ∧ ∀ d < 4,
  ((ofBits b : Finset (Fin 17)).filter (fun w => D u w = d)).card =
  ((ofBits b : Finset (Fin 17)).filter (fun w => D v w = d)).card

instance (b : List Bool) : Decidable (Q b) := by unfold Q; infer_instance

/-- The predicate checked for each prefix. -/
def R (p : List Bool) : Prop := ∀ s ∈ allBits 6, p ++ s ≠ List.replicate 17 true → Q (p ++ s)

instance (p : List Bool) : Decidable (R p) := by unfold R; infer_instance

theorem chunk0 : R [false, false, false, false, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk1 : R [true, false, false, false, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk2 : R [false, true, false, false, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk3 : R [true, true, false, false, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk4 : R [false, false, true, false, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk5 : R [true, false, true, false, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk6 : R [false, true, true, false, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk7 : R [true, true, true, false, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk8 : R [false, false, false, true, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk9 : R [true, false, false, true, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk10 : R [false, true, false, true, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk11 : R [true, true, false, true, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk12 : R [false, false, true, true, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk13 : R [true, false, true, true, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk14 : R [false, true, true, true, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk15 : R [true, true, true, true, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk16 : R [false, false, false, false, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk17 : R [true, false, false, false, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk18 : R [false, true, false, false, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk19 : R [true, true, false, false, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk20 : R [false, false, true, false, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk21 : R [true, false, true, false, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk22 : R [false, true, true, false, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk23 : R [true, true, true, false, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk24 : R [false, false, false, true, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk25 : R [true, false, false, true, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk26 : R [false, true, false, true, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk27 : R [true, true, false, true, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk28 : R [false, false, true, true, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk29 : R [true, false, true, true, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk30 : R [false, true, true, true, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk31 : R [true, true, true, true, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk32 : R [false, false, false, false, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk33 : R [true, false, false, false, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk34 : R [false, true, false, false, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk35 : R [true, true, false, false, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk36 : R [false, false, true, false, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk37 : R [true, false, true, false, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk38 : R [false, true, true, false, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk39 : R [true, true, true, false, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk40 : R [false, false, false, true, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk41 : R [true, false, false, true, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk42 : R [false, true, false, true, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk43 : R [true, true, false, true, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk44 : R [false, false, true, true, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk45 : R [true, false, true, true, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk46 : R [false, true, true, true, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk47 : R [true, true, true, true, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk48 : R [false, false, false, false, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk49 : R [true, false, false, false, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk50 : R [false, true, false, false, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk51 : R [true, true, false, false, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk52 : R [false, false, true, false, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk53 : R [true, false, true, false, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk54 : R [false, true, true, false, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk55 : R [true, true, true, false, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk56 : R [false, false, false, true, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk57 : R [true, false, false, true, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk58 : R [false, true, false, true, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk59 : R [true, true, false, true, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk60 : R [false, false, true, true, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk61 : R [true, false, true, true, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk62 : R [false, true, true, true, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk63 : R [true, true, true, true, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk64 : R [false, false, false, false, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk65 : R [true, false, false, false, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk66 : R [false, true, false, false, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk67 : R [true, true, false, false, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk68 : R [false, false, true, false, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk69 : R [true, false, true, false, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk70 : R [false, true, true, false, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk71 : R [true, true, true, false, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk72 : R [false, false, false, true, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk73 : R [true, false, false, true, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk74 : R [false, true, false, true, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk75 : R [true, true, false, true, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk76 : R [false, false, true, true, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk77 : R [true, false, true, true, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk78 : R [false, true, true, true, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk79 : R [true, true, true, true, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk80 : R [false, false, false, false, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk81 : R [true, false, false, false, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk82 : R [false, true, false, false, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk83 : R [true, true, false, false, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk84 : R [false, false, true, false, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk85 : R [true, false, true, false, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk86 : R [false, true, true, false, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk87 : R [true, true, true, false, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk88 : R [false, false, false, true, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk89 : R [true, false, false, true, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk90 : R [false, true, false, true, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk91 : R [true, true, false, true, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk92 : R [false, false, true, true, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk93 : R [true, false, true, true, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk94 : R [false, true, true, true, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk95 : R [true, true, true, true, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk96 : R [false, false, false, false, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk97 : R [true, false, false, false, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk98 : R [false, true, false, false, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk99 : R [true, true, false, false, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk100 : R [false, false, true, false, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk101 : R [true, false, true, false, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk102 : R [false, true, true, false, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk103 : R [true, true, true, false, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk104 : R [false, false, false, true, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk105 : R [true, false, false, true, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk106 : R [false, true, false, true, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk107 : R [true, true, false, true, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk108 : R [false, false, true, true, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk109 : R [true, false, true, true, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk110 : R [false, true, true, true, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk111 : R [true, true, true, true, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk112 : R [false, false, false, false, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk113 : R [true, false, false, false, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk114 : R [false, true, false, false, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk115 : R [true, true, false, false, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk116 : R [false, false, true, false, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk117 : R [true, false, true, false, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk118 : R [false, true, true, false, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk119 : R [true, true, true, false, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk120 : R [false, false, false, true, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk121 : R [true, false, false, true, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk122 : R [false, true, false, true, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk123 : R [true, true, false, true, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk124 : R [false, false, true, true, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk125 : R [true, false, true, true, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk126 : R [false, true, true, true, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk127 : R [true, true, true, true, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk128 : R [false, false, false, false, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk129 : R [true, false, false, false, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk130 : R [false, true, false, false, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk131 : R [true, true, false, false, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk132 : R [false, false, true, false, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk133 : R [true, false, true, false, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk134 : R [false, true, true, false, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk135 : R [true, true, true, false, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk136 : R [false, false, false, true, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk137 : R [true, false, false, true, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk138 : R [false, true, false, true, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk139 : R [true, true, false, true, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk140 : R [false, false, true, true, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk141 : R [true, false, true, true, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk142 : R [false, true, true, true, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk143 : R [true, true, true, true, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk144 : R [false, false, false, false, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk145 : R [true, false, false, false, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk146 : R [false, true, false, false, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk147 : R [true, true, false, false, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk148 : R [false, false, true, false, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk149 : R [true, false, true, false, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk150 : R [false, true, true, false, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk151 : R [true, true, true, false, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk152 : R [false, false, false, true, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk153 : R [true, false, false, true, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk154 : R [false, true, false, true, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk155 : R [true, true, false, true, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk156 : R [false, false, true, true, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk157 : R [true, false, true, true, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk158 : R [false, true, true, true, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk159 : R [true, true, true, true, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk160 : R [false, false, false, false, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk161 : R [true, false, false, false, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk162 : R [false, true, false, false, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk163 : R [true, true, false, false, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk164 : R [false, false, true, false, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk165 : R [true, false, true, false, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk166 : R [false, true, true, false, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk167 : R [true, true, true, false, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk168 : R [false, false, false, true, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk169 : R [true, false, false, true, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk170 : R [false, true, false, true, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk171 : R [true, true, false, true, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk172 : R [false, false, true, true, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk173 : R [true, false, true, true, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk174 : R [false, true, true, true, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk175 : R [true, true, true, true, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk176 : R [false, false, false, false, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk177 : R [true, false, false, false, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk178 : R [false, true, false, false, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk179 : R [true, true, false, false, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk180 : R [false, false, true, false, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk181 : R [true, false, true, false, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk182 : R [false, true, true, false, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk183 : R [true, true, true, false, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk184 : R [false, false, false, true, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk185 : R [true, false, false, true, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk186 : R [false, true, false, true, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk187 : R [true, true, false, true, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk188 : R [false, false, true, true, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk189 : R [true, false, true, true, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk190 : R [false, true, true, true, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk191 : R [true, true, true, true, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk192 : R [false, false, false, false, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk193 : R [true, false, false, false, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk194 : R [false, true, false, false, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk195 : R [true, true, false, false, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk196 : R [false, false, true, false, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk197 : R [true, false, true, false, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk198 : R [false, true, true, false, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk199 : R [true, true, true, false, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk200 : R [false, false, false, true, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk201 : R [true, false, false, true, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk202 : R [false, true, false, true, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk203 : R [true, true, false, true, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk204 : R [false, false, true, true, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk205 : R [true, false, true, true, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk206 : R [false, true, true, true, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk207 : R [true, true, true, true, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk208 : R [false, false, false, false, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk209 : R [true, false, false, false, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk210 : R [false, true, false, false, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk211 : R [true, true, false, false, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk212 : R [false, false, true, false, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk213 : R [true, false, true, false, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk214 : R [false, true, true, false, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk215 : R [true, true, true, false, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk216 : R [false, false, false, true, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk217 : R [true, false, false, true, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk218 : R [false, true, false, true, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk219 : R [true, true, false, true, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk220 : R [false, false, true, true, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk221 : R [true, false, true, true, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk222 : R [false, true, true, true, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk223 : R [true, true, true, true, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk224 : R [false, false, false, false, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk225 : R [true, false, false, false, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk226 : R [false, true, false, false, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk227 : R [true, true, false, false, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk228 : R [false, false, true, false, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk229 : R [true, false, true, false, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk230 : R [false, true, true, false, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk231 : R [true, true, true, false, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk232 : R [false, false, false, true, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk233 : R [true, false, false, true, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk234 : R [false, true, false, true, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk235 : R [true, true, false, true, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk236 : R [false, false, true, true, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk237 : R [true, false, true, true, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk238 : R [false, true, true, true, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk239 : R [true, true, true, true, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk240 : R [false, false, false, false, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk241 : R [true, false, false, false, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk242 : R [false, true, false, false, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk243 : R [true, true, false, false, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk244 : R [false, false, true, false, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk245 : R [true, false, true, false, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk246 : R [false, true, true, false, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk247 : R [true, true, true, false, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk248 : R [false, false, false, true, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk249 : R [true, false, false, true, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk250 : R [false, true, false, true, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk251 : R [true, true, false, true, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk252 : R [false, false, true, true, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk253 : R [true, false, true, true, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk254 : R [false, true, true, true, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk255 : R [true, true, true, true, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk256 : R [false, false, false, false, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk257 : R [true, false, false, false, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk258 : R [false, true, false, false, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk259 : R [true, true, false, false, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk260 : R [false, false, true, false, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk261 : R [true, false, true, false, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk262 : R [false, true, true, false, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk263 : R [true, true, true, false, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk264 : R [false, false, false, true, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk265 : R [true, false, false, true, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk266 : R [false, true, false, true, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk267 : R [true, true, false, true, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk268 : R [false, false, true, true, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk269 : R [true, false, true, true, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk270 : R [false, true, true, true, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk271 : R [true, true, true, true, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk272 : R [false, false, false, false, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk273 : R [true, false, false, false, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk274 : R [false, true, false, false, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk275 : R [true, true, false, false, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk276 : R [false, false, true, false, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk277 : R [true, false, true, false, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk278 : R [false, true, true, false, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk279 : R [true, true, true, false, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk280 : R [false, false, false, true, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk281 : R [true, false, false, true, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk282 : R [false, true, false, true, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk283 : R [true, true, false, true, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk284 : R [false, false, true, true, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk285 : R [true, false, true, true, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk286 : R [false, true, true, true, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk287 : R [true, true, true, true, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk288 : R [false, false, false, false, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk289 : R [true, false, false, false, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk290 : R [false, true, false, false, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk291 : R [true, true, false, false, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk292 : R [false, false, true, false, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk293 : R [true, false, true, false, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk294 : R [false, true, true, false, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk295 : R [true, true, true, false, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk296 : R [false, false, false, true, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk297 : R [true, false, false, true, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk298 : R [false, true, false, true, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk299 : R [true, true, false, true, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk300 : R [false, false, true, true, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk301 : R [true, false, true, true, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk302 : R [false, true, true, true, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk303 : R [true, true, true, true, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk304 : R [false, false, false, false, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk305 : R [true, false, false, false, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk306 : R [false, true, false, false, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk307 : R [true, true, false, false, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk308 : R [false, false, true, false, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk309 : R [true, false, true, false, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk310 : R [false, true, true, false, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk311 : R [true, true, true, false, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk312 : R [false, false, false, true, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk313 : R [true, false, false, true, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk314 : R [false, true, false, true, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk315 : R [true, true, false, true, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk316 : R [false, false, true, true, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk317 : R [true, false, true, true, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk318 : R [false, true, true, true, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk319 : R [true, true, true, true, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk320 : R [false, false, false, false, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk321 : R [true, false, false, false, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk322 : R [false, true, false, false, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk323 : R [true, true, false, false, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk324 : R [false, false, true, false, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk325 : R [true, false, true, false, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk326 : R [false, true, true, false, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk327 : R [true, true, true, false, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk328 : R [false, false, false, true, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk329 : R [true, false, false, true, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk330 : R [false, true, false, true, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk331 : R [true, true, false, true, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk332 : R [false, false, true, true, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk333 : R [true, false, true, true, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk334 : R [false, true, true, true, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk335 : R [true, true, true, true, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk336 : R [false, false, false, false, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk337 : R [true, false, false, false, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk338 : R [false, true, false, false, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk339 : R [true, true, false, false, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk340 : R [false, false, true, false, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk341 : R [true, false, true, false, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk342 : R [false, true, true, false, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk343 : R [true, true, true, false, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk344 : R [false, false, false, true, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk345 : R [true, false, false, true, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk346 : R [false, true, false, true, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk347 : R [true, true, false, true, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk348 : R [false, false, true, true, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk349 : R [true, false, true, true, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk350 : R [false, true, true, true, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk351 : R [true, true, true, true, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk352 : R [false, false, false, false, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk353 : R [true, false, false, false, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk354 : R [false, true, false, false, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk355 : R [true, true, false, false, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk356 : R [false, false, true, false, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk357 : R [true, false, true, false, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk358 : R [false, true, true, false, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk359 : R [true, true, true, false, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk360 : R [false, false, false, true, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk361 : R [true, false, false, true, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk362 : R [false, true, false, true, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk363 : R [true, true, false, true, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk364 : R [false, false, true, true, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk365 : R [true, false, true, true, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk366 : R [false, true, true, true, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk367 : R [true, true, true, true, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk368 : R [false, false, false, false, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk369 : R [true, false, false, false, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk370 : R [false, true, false, false, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk371 : R [true, true, false, false, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk372 : R [false, false, true, false, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk373 : R [true, false, true, false, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk374 : R [false, true, true, false, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk375 : R [true, true, true, false, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk376 : R [false, false, false, true, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk377 : R [true, false, false, true, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk378 : R [false, true, false, true, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk379 : R [true, true, false, true, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk380 : R [false, false, true, true, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk381 : R [true, false, true, true, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk382 : R [false, true, true, true, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk383 : R [true, true, true, true, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk384 : R [false, false, false, false, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk385 : R [true, false, false, false, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk386 : R [false, true, false, false, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk387 : R [true, true, false, false, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk388 : R [false, false, true, false, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk389 : R [true, false, true, false, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk390 : R [false, true, true, false, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk391 : R [true, true, true, false, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk392 : R [false, false, false, true, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk393 : R [true, false, false, true, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk394 : R [false, true, false, true, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk395 : R [true, true, false, true, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk396 : R [false, false, true, true, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk397 : R [true, false, true, true, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk398 : R [false, true, true, true, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk399 : R [true, true, true, true, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk400 : R [false, false, false, false, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk401 : R [true, false, false, false, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk402 : R [false, true, false, false, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk403 : R [true, true, false, false, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk404 : R [false, false, true, false, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk405 : R [true, false, true, false, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk406 : R [false, true, true, false, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk407 : R [true, true, true, false, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk408 : R [false, false, false, true, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk409 : R [true, false, false, true, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk410 : R [false, true, false, true, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk411 : R [true, true, false, true, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk412 : R [false, false, true, true, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk413 : R [true, false, true, true, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk414 : R [false, true, true, true, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk415 : R [true, true, true, true, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk416 : R [false, false, false, false, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk417 : R [true, false, false, false, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk418 : R [false, true, false, false, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk419 : R [true, true, false, false, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk420 : R [false, false, true, false, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk421 : R [true, false, true, false, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk422 : R [false, true, true, false, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk423 : R [true, true, true, false, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk424 : R [false, false, false, true, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk425 : R [true, false, false, true, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk426 : R [false, true, false, true, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk427 : R [true, true, false, true, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk428 : R [false, false, true, true, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk429 : R [true, false, true, true, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk430 : R [false, true, true, true, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk431 : R [true, true, true, true, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk432 : R [false, false, false, false, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk433 : R [true, false, false, false, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk434 : R [false, true, false, false, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk435 : R [true, true, false, false, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk436 : R [false, false, true, false, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk437 : R [true, false, true, false, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk438 : R [false, true, true, false, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk439 : R [true, true, true, false, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk440 : R [false, false, false, true, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk441 : R [true, false, false, true, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk442 : R [false, true, false, true, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk443 : R [true, true, false, true, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk444 : R [false, false, true, true, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk445 : R [true, false, true, true, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk446 : R [false, true, true, true, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk447 : R [true, true, true, true, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk448 : R [false, false, false, false, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk449 : R [true, false, false, false, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk450 : R [false, true, false, false, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk451 : R [true, true, false, false, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk452 : R [false, false, true, false, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk453 : R [true, false, true, false, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk454 : R [false, true, true, false, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk455 : R [true, true, true, false, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk456 : R [false, false, false, true, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk457 : R [true, false, false, true, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk458 : R [false, true, false, true, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk459 : R [true, true, false, true, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk460 : R [false, false, true, true, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk461 : R [true, false, true, true, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk462 : R [false, true, true, true, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk463 : R [true, true, true, true, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk464 : R [false, false, false, false, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk465 : R [true, false, false, false, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk466 : R [false, true, false, false, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk467 : R [true, true, false, false, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk468 : R [false, false, true, false, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk469 : R [true, false, true, false, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk470 : R [false, true, true, false, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk471 : R [true, true, true, false, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk472 : R [false, false, false, true, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk473 : R [true, false, false, true, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk474 : R [false, true, false, true, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk475 : R [true, true, false, true, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk476 : R [false, false, true, true, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk477 : R [true, false, true, true, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk478 : R [false, true, true, true, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk479 : R [true, true, true, true, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk480 : R [false, false, false, false, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk481 : R [true, false, false, false, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk482 : R [false, true, false, false, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk483 : R [true, true, false, false, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk484 : R [false, false, true, false, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk485 : R [true, false, true, false, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk486 : R [false, true, true, false, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk487 : R [true, true, true, false, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk488 : R [false, false, false, true, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk489 : R [true, false, false, true, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk490 : R [false, true, false, true, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk491 : R [true, true, false, true, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk492 : R [false, false, true, true, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk493 : R [true, false, true, true, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk494 : R [false, true, true, true, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk495 : R [true, true, true, true, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk496 : R [false, false, false, false, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk497 : R [true, false, false, false, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk498 : R [false, true, false, false, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk499 : R [true, true, false, false, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk500 : R [false, false, true, false, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk501 : R [true, false, true, false, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk502 : R [false, true, true, false, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk503 : R [true, true, true, false, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk504 : R [false, false, false, true, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk505 : R [true, false, false, true, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk506 : R [false, true, false, true, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk507 : R [true, true, false, true, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk508 : R [false, false, true, true, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk509 : R [true, false, true, true, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk510 : R [false, true, true, true, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk511 : R [true, true, true, true, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk512 : R [false, false, false, false, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk513 : R [true, false, false, false, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk514 : R [false, true, false, false, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk515 : R [true, true, false, false, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk516 : R [false, false, true, false, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk517 : R [true, false, true, false, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk518 : R [false, true, true, false, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk519 : R [true, true, true, false, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk520 : R [false, false, false, true, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk521 : R [true, false, false, true, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk522 : R [false, true, false, true, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk523 : R [true, true, false, true, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk524 : R [false, false, true, true, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk525 : R [true, false, true, true, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk526 : R [false, true, true, true, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk527 : R [true, true, true, true, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk528 : R [false, false, false, false, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk529 : R [true, false, false, false, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk530 : R [false, true, false, false, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk531 : R [true, true, false, false, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk532 : R [false, false, true, false, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk533 : R [true, false, true, false, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk534 : R [false, true, true, false, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk535 : R [true, true, true, false, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk536 : R [false, false, false, true, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk537 : R [true, false, false, true, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk538 : R [false, true, false, true, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk539 : R [true, true, false, true, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk540 : R [false, false, true, true, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk541 : R [true, false, true, true, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk542 : R [false, true, true, true, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk543 : R [true, true, true, true, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk544 : R [false, false, false, false, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk545 : R [true, false, false, false, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk546 : R [false, true, false, false, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk547 : R [true, true, false, false, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk548 : R [false, false, true, false, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk549 : R [true, false, true, false, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk550 : R [false, true, true, false, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk551 : R [true, true, true, false, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk552 : R [false, false, false, true, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk553 : R [true, false, false, true, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk554 : R [false, true, false, true, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk555 : R [true, true, false, true, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk556 : R [false, false, true, true, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk557 : R [true, false, true, true, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk558 : R [false, true, true, true, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk559 : R [true, true, true, true, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk560 : R [false, false, false, false, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk561 : R [true, false, false, false, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk562 : R [false, true, false, false, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk563 : R [true, true, false, false, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk564 : R [false, false, true, false, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk565 : R [true, false, true, false, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk566 : R [false, true, true, false, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk567 : R [true, true, true, false, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk568 : R [false, false, false, true, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk569 : R [true, false, false, true, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk570 : R [false, true, false, true, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk571 : R [true, true, false, true, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk572 : R [false, false, true, true, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk573 : R [true, false, true, true, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk574 : R [false, true, true, true, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk575 : R [true, true, true, true, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk576 : R [false, false, false, false, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk577 : R [true, false, false, false, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk578 : R [false, true, false, false, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk579 : R [true, true, false, false, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk580 : R [false, false, true, false, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk581 : R [true, false, true, false, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk582 : R [false, true, true, false, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk583 : R [true, true, true, false, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk584 : R [false, false, false, true, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk585 : R [true, false, false, true, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk586 : R [false, true, false, true, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk587 : R [true, true, false, true, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk588 : R [false, false, true, true, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk589 : R [true, false, true, true, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk590 : R [false, true, true, true, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk591 : R [true, true, true, true, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk592 : R [false, false, false, false, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk593 : R [true, false, false, false, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk594 : R [false, true, false, false, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk595 : R [true, true, false, false, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk596 : R [false, false, true, false, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk597 : R [true, false, true, false, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk598 : R [false, true, true, false, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk599 : R [true, true, true, false, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk600 : R [false, false, false, true, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk601 : R [true, false, false, true, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk602 : R [false, true, false, true, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk603 : R [true, true, false, true, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk604 : R [false, false, true, true, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk605 : R [true, false, true, true, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk606 : R [false, true, true, true, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk607 : R [true, true, true, true, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk608 : R [false, false, false, false, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk609 : R [true, false, false, false, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk610 : R [false, true, false, false, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk611 : R [true, true, false, false, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk612 : R [false, false, true, false, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk613 : R [true, false, true, false, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk614 : R [false, true, true, false, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk615 : R [true, true, true, false, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk616 : R [false, false, false, true, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk617 : R [true, false, false, true, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk618 : R [false, true, false, true, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk619 : R [true, true, false, true, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk620 : R [false, false, true, true, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk621 : R [true, false, true, true, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk622 : R [false, true, true, true, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk623 : R [true, true, true, true, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk624 : R [false, false, false, false, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk625 : R [true, false, false, false, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk626 : R [false, true, false, false, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk627 : R [true, true, false, false, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk628 : R [false, false, true, false, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk629 : R [true, false, true, false, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk630 : R [false, true, true, false, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk631 : R [true, true, true, false, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk632 : R [false, false, false, true, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk633 : R [true, false, false, true, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk634 : R [false, true, false, true, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk635 : R [true, true, false, true, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk636 : R [false, false, true, true, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk637 : R [true, false, true, true, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk638 : R [false, true, true, true, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk639 : R [true, true, true, true, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk640 : R [false, false, false, false, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk641 : R [true, false, false, false, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk642 : R [false, true, false, false, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk643 : R [true, true, false, false, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk644 : R [false, false, true, false, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk645 : R [true, false, true, false, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk646 : R [false, true, true, false, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk647 : R [true, true, true, false, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk648 : R [false, false, false, true, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk649 : R [true, false, false, true, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk650 : R [false, true, false, true, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk651 : R [true, true, false, true, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk652 : R [false, false, true, true, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk653 : R [true, false, true, true, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk654 : R [false, true, true, true, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk655 : R [true, true, true, true, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk656 : R [false, false, false, false, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk657 : R [true, false, false, false, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk658 : R [false, true, false, false, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk659 : R [true, true, false, false, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk660 : R [false, false, true, false, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk661 : R [true, false, true, false, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk662 : R [false, true, true, false, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk663 : R [true, true, true, false, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk664 : R [false, false, false, true, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk665 : R [true, false, false, true, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk666 : R [false, true, false, true, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk667 : R [true, true, false, true, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk668 : R [false, false, true, true, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk669 : R [true, false, true, true, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk670 : R [false, true, true, true, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk671 : R [true, true, true, true, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk672 : R [false, false, false, false, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk673 : R [true, false, false, false, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk674 : R [false, true, false, false, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk675 : R [true, true, false, false, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk676 : R [false, false, true, false, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk677 : R [true, false, true, false, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk678 : R [false, true, true, false, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk679 : R [true, true, true, false, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk680 : R [false, false, false, true, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk681 : R [true, false, false, true, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk682 : R [false, true, false, true, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk683 : R [true, true, false, true, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk684 : R [false, false, true, true, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk685 : R [true, false, true, true, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk686 : R [false, true, true, true, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk687 : R [true, true, true, true, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk688 : R [false, false, false, false, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk689 : R [true, false, false, false, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk690 : R [false, true, false, false, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk691 : R [true, true, false, false, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk692 : R [false, false, true, false, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk693 : R [true, false, true, false, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk694 : R [false, true, true, false, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk695 : R [true, true, true, false, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk696 : R [false, false, false, true, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk697 : R [true, false, false, true, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk698 : R [false, true, false, true, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk699 : R [true, true, false, true, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk700 : R [false, false, true, true, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk701 : R [true, false, true, true, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk702 : R [false, true, true, true, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk703 : R [true, true, true, true, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk704 : R [false, false, false, false, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk705 : R [true, false, false, false, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk706 : R [false, true, false, false, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk707 : R [true, true, false, false, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk708 : R [false, false, true, false, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk709 : R [true, false, true, false, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk710 : R [false, true, true, false, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk711 : R [true, true, true, false, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk712 : R [false, false, false, true, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk713 : R [true, false, false, true, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk714 : R [false, true, false, true, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk715 : R [true, true, false, true, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk716 : R [false, false, true, true, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk717 : R [true, false, true, true, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk718 : R [false, true, true, true, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk719 : R [true, true, true, true, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk720 : R [false, false, false, false, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk721 : R [true, false, false, false, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk722 : R [false, true, false, false, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk723 : R [true, true, false, false, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk724 : R [false, false, true, false, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk725 : R [true, false, true, false, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk726 : R [false, true, true, false, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk727 : R [true, true, true, false, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk728 : R [false, false, false, true, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk729 : R [true, false, false, true, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk730 : R [false, true, false, true, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk731 : R [true, true, false, true, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk732 : R [false, false, true, true, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk733 : R [true, false, true, true, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk734 : R [false, true, true, true, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk735 : R [true, true, true, true, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk736 : R [false, false, false, false, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk737 : R [true, false, false, false, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk738 : R [false, true, false, false, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk739 : R [true, true, false, false, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk740 : R [false, false, true, false, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk741 : R [true, false, true, false, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk742 : R [false, true, true, false, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk743 : R [true, true, true, false, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk744 : R [false, false, false, true, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk745 : R [true, false, false, true, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk746 : R [false, true, false, true, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk747 : R [true, true, false, true, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk748 : R [false, false, true, true, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk749 : R [true, false, true, true, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk750 : R [false, true, true, true, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk751 : R [true, true, true, true, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk752 : R [false, false, false, false, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk753 : R [true, false, false, false, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk754 : R [false, true, false, false, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk755 : R [true, true, false, false, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk756 : R [false, false, true, false, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk757 : R [true, false, true, false, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk758 : R [false, true, true, false, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk759 : R [true, true, true, false, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk760 : R [false, false, false, true, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk761 : R [true, false, false, true, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk762 : R [false, true, false, true, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk763 : R [true, true, false, true, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk764 : R [false, false, true, true, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk765 : R [true, false, true, true, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk766 : R [false, true, true, true, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk767 : R [true, true, true, true, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk768 : R [false, false, false, false, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk769 : R [true, false, false, false, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk770 : R [false, true, false, false, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk771 : R [true, true, false, false, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk772 : R [false, false, true, false, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk773 : R [true, false, true, false, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk774 : R [false, true, true, false, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk775 : R [true, true, true, false, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk776 : R [false, false, false, true, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk777 : R [true, false, false, true, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk778 : R [false, true, false, true, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk779 : R [true, true, false, true, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk780 : R [false, false, true, true, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk781 : R [true, false, true, true, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk782 : R [false, true, true, true, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk783 : R [true, true, true, true, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk784 : R [false, false, false, false, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk785 : R [true, false, false, false, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk786 : R [false, true, false, false, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk787 : R [true, true, false, false, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk788 : R [false, false, true, false, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk789 : R [true, false, true, false, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk790 : R [false, true, true, false, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk791 : R [true, true, true, false, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk792 : R [false, false, false, true, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk793 : R [true, false, false, true, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk794 : R [false, true, false, true, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk795 : R [true, true, false, true, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk796 : R [false, false, true, true, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk797 : R [true, false, true, true, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk798 : R [false, true, true, true, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk799 : R [true, true, true, true, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk800 : R [false, false, false, false, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk801 : R [true, false, false, false, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk802 : R [false, true, false, false, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk803 : R [true, true, false, false, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk804 : R [false, false, true, false, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk805 : R [true, false, true, false, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk806 : R [false, true, true, false, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk807 : R [true, true, true, false, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk808 : R [false, false, false, true, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk809 : R [true, false, false, true, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk810 : R [false, true, false, true, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk811 : R [true, true, false, true, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk812 : R [false, false, true, true, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk813 : R [true, false, true, true, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk814 : R [false, true, true, true, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk815 : R [true, true, true, true, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk816 : R [false, false, false, false, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk817 : R [true, false, false, false, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk818 : R [false, true, false, false, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk819 : R [true, true, false, false, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk820 : R [false, false, true, false, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk821 : R [true, false, true, false, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk822 : R [false, true, true, false, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk823 : R [true, true, true, false, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk824 : R [false, false, false, true, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk825 : R [true, false, false, true, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk826 : R [false, true, false, true, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk827 : R [true, true, false, true, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk828 : R [false, false, true, true, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk829 : R [true, false, true, true, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk830 : R [false, true, true, true, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk831 : R [true, true, true, true, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk832 : R [false, false, false, false, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk833 : R [true, false, false, false, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk834 : R [false, true, false, false, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk835 : R [true, true, false, false, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk836 : R [false, false, true, false, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk837 : R [true, false, true, false, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk838 : R [false, true, true, false, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk839 : R [true, true, true, false, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk840 : R [false, false, false, true, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk841 : R [true, false, false, true, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk842 : R [false, true, false, true, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk843 : R [true, true, false, true, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk844 : R [false, false, true, true, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk845 : R [true, false, true, true, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk846 : R [false, true, true, true, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk847 : R [true, true, true, true, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk848 : R [false, false, false, false, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk849 : R [true, false, false, false, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk850 : R [false, true, false, false, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk851 : R [true, true, false, false, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk852 : R [false, false, true, false, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk853 : R [true, false, true, false, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk854 : R [false, true, true, false, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk855 : R [true, true, true, false, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk856 : R [false, false, false, true, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk857 : R [true, false, false, true, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk858 : R [false, true, false, true, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk859 : R [true, true, false, true, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk860 : R [false, false, true, true, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk861 : R [true, false, true, true, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk862 : R [false, true, true, true, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk863 : R [true, true, true, true, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk864 : R [false, false, false, false, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk865 : R [true, false, false, false, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk866 : R [false, true, false, false, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk867 : R [true, true, false, false, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk868 : R [false, false, true, false, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk869 : R [true, false, true, false, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk870 : R [false, true, true, false, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk871 : R [true, true, true, false, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk872 : R [false, false, false, true, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk873 : R [true, false, false, true, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk874 : R [false, true, false, true, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk875 : R [true, true, false, true, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk876 : R [false, false, true, true, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk877 : R [true, false, true, true, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk878 : R [false, true, true, true, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk879 : R [true, true, true, true, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk880 : R [false, false, false, false, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk881 : R [true, false, false, false, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk882 : R [false, true, false, false, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk883 : R [true, true, false, false, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk884 : R [false, false, true, false, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk885 : R [true, false, true, false, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk886 : R [false, true, true, false, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk887 : R [true, true, true, false, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk888 : R [false, false, false, true, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk889 : R [true, false, false, true, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk890 : R [false, true, false, true, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk891 : R [true, true, false, true, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk892 : R [false, false, true, true, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk893 : R [true, false, true, true, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk894 : R [false, true, true, true, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk895 : R [true, true, true, true, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk896 : R [false, false, false, false, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk897 : R [true, false, false, false, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk898 : R [false, true, false, false, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk899 : R [true, true, false, false, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk900 : R [false, false, true, false, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk901 : R [true, false, true, false, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk902 : R [false, true, true, false, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk903 : R [true, true, true, false, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk904 : R [false, false, false, true, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk905 : R [true, false, false, true, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk906 : R [false, true, false, true, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk907 : R [true, true, false, true, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk908 : R [false, false, true, true, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk909 : R [true, false, true, true, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk910 : R [false, true, true, true, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk911 : R [true, true, true, true, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk912 : R [false, false, false, false, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk913 : R [true, false, false, false, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk914 : R [false, true, false, false, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk915 : R [true, true, false, false, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk916 : R [false, false, true, false, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk917 : R [true, false, true, false, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk918 : R [false, true, true, false, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk919 : R [true, true, true, false, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk920 : R [false, false, false, true, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk921 : R [true, false, false, true, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk922 : R [false, true, false, true, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk923 : R [true, true, false, true, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk924 : R [false, false, true, true, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk925 : R [true, false, true, true, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk926 : R [false, true, true, true, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk927 : R [true, true, true, true, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk928 : R [false, false, false, false, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk929 : R [true, false, false, false, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk930 : R [false, true, false, false, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk931 : R [true, true, false, false, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk932 : R [false, false, true, false, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk933 : R [true, false, true, false, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk934 : R [false, true, true, false, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk935 : R [true, true, true, false, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk936 : R [false, false, false, true, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk937 : R [true, false, false, true, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk938 : R [false, true, false, true, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk939 : R [true, true, false, true, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk940 : R [false, false, true, true, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk941 : R [true, false, true, true, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk942 : R [false, true, true, true, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk943 : R [true, true, true, true, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk944 : R [false, false, false, false, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk945 : R [true, false, false, false, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk946 : R [false, true, false, false, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk947 : R [true, true, false, false, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk948 : R [false, false, true, false, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk949 : R [true, false, true, false, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk950 : R [false, true, true, false, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk951 : R [true, true, true, false, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk952 : R [false, false, false, true, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk953 : R [true, false, false, true, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk954 : R [false, true, false, true, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk955 : R [true, true, false, true, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk956 : R [false, false, true, true, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk957 : R [true, false, true, true, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk958 : R [false, true, true, true, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk959 : R [true, true, true, true, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk960 : R [false, false, false, false, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk961 : R [true, false, false, false, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk962 : R [false, true, false, false, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk963 : R [true, true, false, false, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk964 : R [false, false, true, false, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk965 : R [true, false, true, false, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk966 : R [false, true, true, false, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk967 : R [true, true, true, false, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk968 : R [false, false, false, true, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk969 : R [true, false, false, true, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk970 : R [false, true, false, true, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk971 : R [true, true, false, true, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk972 : R [false, false, true, true, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk973 : R [true, false, true, true, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk974 : R [false, true, true, true, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk975 : R [true, true, true, true, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk976 : R [false, false, false, false, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk977 : R [true, false, false, false, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk978 : R [false, true, false, false, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk979 : R [true, true, false, false, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk980 : R [false, false, true, false, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk981 : R [true, false, true, false, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk982 : R [false, true, true, false, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk983 : R [true, true, true, false, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk984 : R [false, false, false, true, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk985 : R [true, false, false, true, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk986 : R [false, true, false, true, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk987 : R [true, true, false, true, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk988 : R [false, false, true, true, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk989 : R [true, false, true, true, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk990 : R [false, true, true, true, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk991 : R [true, true, true, true, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk992 : R [false, false, false, false, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk993 : R [true, false, false, false, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk994 : R [false, true, false, false, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk995 : R [true, true, false, false, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk996 : R [false, false, true, false, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk997 : R [true, false, true, false, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk998 : R [false, true, true, false, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk999 : R [true, true, true, false, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk1000 : R [false, false, false, true, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk1001 : R [true, false, false, true, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk1002 : R [false, true, false, true, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk1003 : R [true, true, false, true, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk1004 : R [false, false, true, true, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk1005 : R [true, false, true, true, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk1006 : R [false, true, true, true, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk1007 : R [true, true, true, true, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk1008 : R [false, false, false, false, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk1009 : R [true, false, false, false, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk1010 : R [false, true, false, false, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk1011 : R [true, true, false, false, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk1012 : R [false, false, true, false, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk1013 : R [true, false, true, false, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk1014 : R [false, true, true, false, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk1015 : R [true, true, true, false, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk1016 : R [false, false, false, true, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk1017 : R [true, false, false, true, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk1018 : R [false, true, false, true, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk1019 : R [true, true, false, true, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk1020 : R [false, false, true, true, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk1021 : R [true, false, true, true, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk1022 : R [false, true, true, true, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk1023 : R [true, true, true, true, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk1024 : R [false, false, false, false, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk1025 : R [true, false, false, false, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk1026 : R [false, true, false, false, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk1027 : R [true, true, false, false, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk1028 : R [false, false, true, false, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk1029 : R [true, false, true, false, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk1030 : R [false, true, true, false, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk1031 : R [true, true, true, false, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk1032 : R [false, false, false, true, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk1033 : R [true, false, false, true, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk1034 : R [false, true, false, true, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk1035 : R [true, true, false, true, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk1036 : R [false, false, true, true, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk1037 : R [true, false, true, true, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk1038 : R [false, true, true, true, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk1039 : R [true, true, true, true, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk1040 : R [false, false, false, false, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk1041 : R [true, false, false, false, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk1042 : R [false, true, false, false, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk1043 : R [true, true, false, false, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk1044 : R [false, false, true, false, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk1045 : R [true, false, true, false, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk1046 : R [false, true, true, false, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk1047 : R [true, true, true, false, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk1048 : R [false, false, false, true, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk1049 : R [true, false, false, true, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk1050 : R [false, true, false, true, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk1051 : R [true, true, false, true, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk1052 : R [false, false, true, true, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk1053 : R [true, false, true, true, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk1054 : R [false, true, true, true, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk1055 : R [true, true, true, true, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk1056 : R [false, false, false, false, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk1057 : R [true, false, false, false, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk1058 : R [false, true, false, false, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk1059 : R [true, true, false, false, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk1060 : R [false, false, true, false, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk1061 : R [true, false, true, false, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk1062 : R [false, true, true, false, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk1063 : R [true, true, true, false, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk1064 : R [false, false, false, true, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk1065 : R [true, false, false, true, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk1066 : R [false, true, false, true, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk1067 : R [true, true, false, true, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk1068 : R [false, false, true, true, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk1069 : R [true, false, true, true, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk1070 : R [false, true, true, true, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk1071 : R [true, true, true, true, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk1072 : R [false, false, false, false, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk1073 : R [true, false, false, false, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk1074 : R [false, true, false, false, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk1075 : R [true, true, false, false, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk1076 : R [false, false, true, false, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk1077 : R [true, false, true, false, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk1078 : R [false, true, true, false, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk1079 : R [true, true, true, false, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk1080 : R [false, false, false, true, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk1081 : R [true, false, false, true, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk1082 : R [false, true, false, true, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk1083 : R [true, true, false, true, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk1084 : R [false, false, true, true, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk1085 : R [true, false, true, true, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk1086 : R [false, true, true, true, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk1087 : R [true, true, true, true, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk1088 : R [false, false, false, false, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk1089 : R [true, false, false, false, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk1090 : R [false, true, false, false, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk1091 : R [true, true, false, false, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk1092 : R [false, false, true, false, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk1093 : R [true, false, true, false, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk1094 : R [false, true, true, false, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk1095 : R [true, true, true, false, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk1096 : R [false, false, false, true, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk1097 : R [true, false, false, true, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk1098 : R [false, true, false, true, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk1099 : R [true, true, false, true, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk1100 : R [false, false, true, true, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk1101 : R [true, false, true, true, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk1102 : R [false, true, true, true, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk1103 : R [true, true, true, true, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk1104 : R [false, false, false, false, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk1105 : R [true, false, false, false, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk1106 : R [false, true, false, false, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk1107 : R [true, true, false, false, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk1108 : R [false, false, true, false, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk1109 : R [true, false, true, false, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk1110 : R [false, true, true, false, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk1111 : R [true, true, true, false, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk1112 : R [false, false, false, true, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk1113 : R [true, false, false, true, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk1114 : R [false, true, false, true, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk1115 : R [true, true, false, true, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk1116 : R [false, false, true, true, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk1117 : R [true, false, true, true, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk1118 : R [false, true, true, true, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk1119 : R [true, true, true, true, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk1120 : R [false, false, false, false, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk1121 : R [true, false, false, false, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk1122 : R [false, true, false, false, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk1123 : R [true, true, false, false, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk1124 : R [false, false, true, false, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk1125 : R [true, false, true, false, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk1126 : R [false, true, true, false, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk1127 : R [true, true, true, false, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk1128 : R [false, false, false, true, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk1129 : R [true, false, false, true, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk1130 : R [false, true, false, true, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk1131 : R [true, true, false, true, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk1132 : R [false, false, true, true, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk1133 : R [true, false, true, true, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk1134 : R [false, true, true, true, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk1135 : R [true, true, true, true, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk1136 : R [false, false, false, false, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk1137 : R [true, false, false, false, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk1138 : R [false, true, false, false, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk1139 : R [true, true, false, false, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk1140 : R [false, false, true, false, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk1141 : R [true, false, true, false, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk1142 : R [false, true, true, false, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk1143 : R [true, true, true, false, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk1144 : R [false, false, false, true, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk1145 : R [true, false, false, true, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk1146 : R [false, true, false, true, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk1147 : R [true, true, false, true, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk1148 : R [false, false, true, true, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk1149 : R [true, false, true, true, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk1150 : R [false, true, true, true, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk1151 : R [true, true, true, true, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk1152 : R [false, false, false, false, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk1153 : R [true, false, false, false, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk1154 : R [false, true, false, false, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk1155 : R [true, true, false, false, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk1156 : R [false, false, true, false, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk1157 : R [true, false, true, false, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk1158 : R [false, true, true, false, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk1159 : R [true, true, true, false, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk1160 : R [false, false, false, true, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk1161 : R [true, false, false, true, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk1162 : R [false, true, false, true, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk1163 : R [true, true, false, true, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk1164 : R [false, false, true, true, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk1165 : R [true, false, true, true, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk1166 : R [false, true, true, true, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk1167 : R [true, true, true, true, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk1168 : R [false, false, false, false, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk1169 : R [true, false, false, false, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk1170 : R [false, true, false, false, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk1171 : R [true, true, false, false, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk1172 : R [false, false, true, false, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk1173 : R [true, false, true, false, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk1174 : R [false, true, true, false, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk1175 : R [true, true, true, false, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk1176 : R [false, false, false, true, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk1177 : R [true, false, false, true, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk1178 : R [false, true, false, true, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk1179 : R [true, true, false, true, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk1180 : R [false, false, true, true, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk1181 : R [true, false, true, true, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk1182 : R [false, true, true, true, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk1183 : R [true, true, true, true, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk1184 : R [false, false, false, false, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk1185 : R [true, false, false, false, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk1186 : R [false, true, false, false, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk1187 : R [true, true, false, false, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk1188 : R [false, false, true, false, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk1189 : R [true, false, true, false, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk1190 : R [false, true, true, false, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk1191 : R [true, true, true, false, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk1192 : R [false, false, false, true, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk1193 : R [true, false, false, true, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk1194 : R [false, true, false, true, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk1195 : R [true, true, false, true, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk1196 : R [false, false, true, true, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk1197 : R [true, false, true, true, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk1198 : R [false, true, true, true, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk1199 : R [true, true, true, true, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk1200 : R [false, false, false, false, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk1201 : R [true, false, false, false, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk1202 : R [false, true, false, false, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk1203 : R [true, true, false, false, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk1204 : R [false, false, true, false, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk1205 : R [true, false, true, false, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk1206 : R [false, true, true, false, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk1207 : R [true, true, true, false, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk1208 : R [false, false, false, true, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk1209 : R [true, false, false, true, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk1210 : R [false, true, false, true, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk1211 : R [true, true, false, true, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk1212 : R [false, false, true, true, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk1213 : R [true, false, true, true, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk1214 : R [false, true, true, true, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk1215 : R [true, true, true, true, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk1216 : R [false, false, false, false, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk1217 : R [true, false, false, false, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk1218 : R [false, true, false, false, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk1219 : R [true, true, false, false, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk1220 : R [false, false, true, false, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk1221 : R [true, false, true, false, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk1222 : R [false, true, true, false, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk1223 : R [true, true, true, false, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk1224 : R [false, false, false, true, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk1225 : R [true, false, false, true, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk1226 : R [false, true, false, true, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk1227 : R [true, true, false, true, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk1228 : R [false, false, true, true, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk1229 : R [true, false, true, true, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk1230 : R [false, true, true, true, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk1231 : R [true, true, true, true, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk1232 : R [false, false, false, false, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk1233 : R [true, false, false, false, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk1234 : R [false, true, false, false, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk1235 : R [true, true, false, false, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk1236 : R [false, false, true, false, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk1237 : R [true, false, true, false, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk1238 : R [false, true, true, false, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk1239 : R [true, true, true, false, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk1240 : R [false, false, false, true, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk1241 : R [true, false, false, true, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk1242 : R [false, true, false, true, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk1243 : R [true, true, false, true, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk1244 : R [false, false, true, true, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk1245 : R [true, false, true, true, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk1246 : R [false, true, true, true, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk1247 : R [true, true, true, true, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk1248 : R [false, false, false, false, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk1249 : R [true, false, false, false, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk1250 : R [false, true, false, false, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk1251 : R [true, true, false, false, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk1252 : R [false, false, true, false, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk1253 : R [true, false, true, false, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk1254 : R [false, true, true, false, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk1255 : R [true, true, true, false, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk1256 : R [false, false, false, true, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk1257 : R [true, false, false, true, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk1258 : R [false, true, false, true, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk1259 : R [true, true, false, true, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk1260 : R [false, false, true, true, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk1261 : R [true, false, true, true, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk1262 : R [false, true, true, true, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk1263 : R [true, true, true, true, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk1264 : R [false, false, false, false, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk1265 : R [true, false, false, false, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk1266 : R [false, true, false, false, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk1267 : R [true, true, false, false, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk1268 : R [false, false, true, false, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk1269 : R [true, false, true, false, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk1270 : R [false, true, true, false, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk1271 : R [true, true, true, false, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk1272 : R [false, false, false, true, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk1273 : R [true, false, false, true, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk1274 : R [false, true, false, true, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk1275 : R [true, true, false, true, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk1276 : R [false, false, true, true, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk1277 : R [true, false, true, true, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk1278 : R [false, true, true, true, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk1279 : R [true, true, true, true, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk1280 : R [false, false, false, false, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk1281 : R [true, false, false, false, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk1282 : R [false, true, false, false, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk1283 : R [true, true, false, false, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk1284 : R [false, false, true, false, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk1285 : R [true, false, true, false, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk1286 : R [false, true, true, false, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk1287 : R [true, true, true, false, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk1288 : R [false, false, false, true, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk1289 : R [true, false, false, true, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk1290 : R [false, true, false, true, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk1291 : R [true, true, false, true, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk1292 : R [false, false, true, true, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk1293 : R [true, false, true, true, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk1294 : R [false, true, true, true, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk1295 : R [true, true, true, true, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk1296 : R [false, false, false, false, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk1297 : R [true, false, false, false, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk1298 : R [false, true, false, false, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk1299 : R [true, true, false, false, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk1300 : R [false, false, true, false, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk1301 : R [true, false, true, false, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk1302 : R [false, true, true, false, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk1303 : R [true, true, true, false, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk1304 : R [false, false, false, true, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk1305 : R [true, false, false, true, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk1306 : R [false, true, false, true, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk1307 : R [true, true, false, true, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk1308 : R [false, false, true, true, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk1309 : R [true, false, true, true, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk1310 : R [false, true, true, true, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk1311 : R [true, true, true, true, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk1312 : R [false, false, false, false, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk1313 : R [true, false, false, false, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk1314 : R [false, true, false, false, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk1315 : R [true, true, false, false, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk1316 : R [false, false, true, false, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk1317 : R [true, false, true, false, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk1318 : R [false, true, true, false, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk1319 : R [true, true, true, false, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk1320 : R [false, false, false, true, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk1321 : R [true, false, false, true, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk1322 : R [false, true, false, true, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk1323 : R [true, true, false, true, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk1324 : R [false, false, true, true, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk1325 : R [true, false, true, true, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk1326 : R [false, true, true, true, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk1327 : R [true, true, true, true, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk1328 : R [false, false, false, false, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk1329 : R [true, false, false, false, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk1330 : R [false, true, false, false, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk1331 : R [true, true, false, false, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk1332 : R [false, false, true, false, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk1333 : R [true, false, true, false, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk1334 : R [false, true, true, false, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk1335 : R [true, true, true, false, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk1336 : R [false, false, false, true, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk1337 : R [true, false, false, true, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk1338 : R [false, true, false, true, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk1339 : R [true, true, false, true, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk1340 : R [false, false, true, true, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk1341 : R [true, false, true, true, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk1342 : R [false, true, true, true, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk1343 : R [true, true, true, true, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk1344 : R [false, false, false, false, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk1345 : R [true, false, false, false, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk1346 : R [false, true, false, false, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk1347 : R [true, true, false, false, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk1348 : R [false, false, true, false, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk1349 : R [true, false, true, false, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk1350 : R [false, true, true, false, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk1351 : R [true, true, true, false, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk1352 : R [false, false, false, true, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk1353 : R [true, false, false, true, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk1354 : R [false, true, false, true, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk1355 : R [true, true, false, true, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk1356 : R [false, false, true, true, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk1357 : R [true, false, true, true, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk1358 : R [false, true, true, true, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk1359 : R [true, true, true, true, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk1360 : R [false, false, false, false, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk1361 : R [true, false, false, false, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk1362 : R [false, true, false, false, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk1363 : R [true, true, false, false, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk1364 : R [false, false, true, false, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk1365 : R [true, false, true, false, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk1366 : R [false, true, true, false, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk1367 : R [true, true, true, false, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk1368 : R [false, false, false, true, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk1369 : R [true, false, false, true, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk1370 : R [false, true, false, true, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk1371 : R [true, true, false, true, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk1372 : R [false, false, true, true, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk1373 : R [true, false, true, true, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk1374 : R [false, true, true, true, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk1375 : R [true, true, true, true, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk1376 : R [false, false, false, false, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk1377 : R [true, false, false, false, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk1378 : R [false, true, false, false, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk1379 : R [true, true, false, false, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk1380 : R [false, false, true, false, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk1381 : R [true, false, true, false, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk1382 : R [false, true, true, false, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk1383 : R [true, true, true, false, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk1384 : R [false, false, false, true, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk1385 : R [true, false, false, true, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk1386 : R [false, true, false, true, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk1387 : R [true, true, false, true, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk1388 : R [false, false, true, true, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk1389 : R [true, false, true, true, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk1390 : R [false, true, true, true, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk1391 : R [true, true, true, true, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk1392 : R [false, false, false, false, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk1393 : R [true, false, false, false, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk1394 : R [false, true, false, false, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk1395 : R [true, true, false, false, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk1396 : R [false, false, true, false, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk1397 : R [true, false, true, false, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk1398 : R [false, true, true, false, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk1399 : R [true, true, true, false, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk1400 : R [false, false, false, true, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk1401 : R [true, false, false, true, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk1402 : R [false, true, false, true, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk1403 : R [true, true, false, true, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk1404 : R [false, false, true, true, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk1405 : R [true, false, true, true, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk1406 : R [false, true, true, true, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk1407 : R [true, true, true, true, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk1408 : R [false, false, false, false, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk1409 : R [true, false, false, false, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk1410 : R [false, true, false, false, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk1411 : R [true, true, false, false, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk1412 : R [false, false, true, false, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk1413 : R [true, false, true, false, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk1414 : R [false, true, true, false, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk1415 : R [true, true, true, false, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk1416 : R [false, false, false, true, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk1417 : R [true, false, false, true, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk1418 : R [false, true, false, true, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk1419 : R [true, true, false, true, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk1420 : R [false, false, true, true, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk1421 : R [true, false, true, true, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk1422 : R [false, true, true, true, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk1423 : R [true, true, true, true, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk1424 : R [false, false, false, false, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk1425 : R [true, false, false, false, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk1426 : R [false, true, false, false, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk1427 : R [true, true, false, false, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk1428 : R [false, false, true, false, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk1429 : R [true, false, true, false, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk1430 : R [false, true, true, false, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk1431 : R [true, true, true, false, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk1432 : R [false, false, false, true, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk1433 : R [true, false, false, true, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk1434 : R [false, true, false, true, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk1435 : R [true, true, false, true, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk1436 : R [false, false, true, true, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk1437 : R [true, false, true, true, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk1438 : R [false, true, true, true, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk1439 : R [true, true, true, true, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk1440 : R [false, false, false, false, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk1441 : R [true, false, false, false, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk1442 : R [false, true, false, false, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk1443 : R [true, true, false, false, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk1444 : R [false, false, true, false, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk1445 : R [true, false, true, false, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk1446 : R [false, true, true, false, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk1447 : R [true, true, true, false, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk1448 : R [false, false, false, true, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk1449 : R [true, false, false, true, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk1450 : R [false, true, false, true, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk1451 : R [true, true, false, true, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk1452 : R [false, false, true, true, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk1453 : R [true, false, true, true, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk1454 : R [false, true, true, true, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk1455 : R [true, true, true, true, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk1456 : R [false, false, false, false, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk1457 : R [true, false, false, false, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk1458 : R [false, true, false, false, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk1459 : R [true, true, false, false, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk1460 : R [false, false, true, false, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk1461 : R [true, false, true, false, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk1462 : R [false, true, true, false, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk1463 : R [true, true, true, false, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk1464 : R [false, false, false, true, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk1465 : R [true, false, false, true, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk1466 : R [false, true, false, true, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk1467 : R [true, true, false, true, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk1468 : R [false, false, true, true, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk1469 : R [true, false, true, true, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk1470 : R [false, true, true, true, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk1471 : R [true, true, true, true, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk1472 : R [false, false, false, false, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk1473 : R [true, false, false, false, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk1474 : R [false, true, false, false, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk1475 : R [true, true, false, false, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk1476 : R [false, false, true, false, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk1477 : R [true, false, true, false, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk1478 : R [false, true, true, false, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk1479 : R [true, true, true, false, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk1480 : R [false, false, false, true, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk1481 : R [true, false, false, true, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk1482 : R [false, true, false, true, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk1483 : R [true, true, false, true, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk1484 : R [false, false, true, true, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk1485 : R [true, false, true, true, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk1486 : R [false, true, true, true, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk1487 : R [true, true, true, true, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk1488 : R [false, false, false, false, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk1489 : R [true, false, false, false, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk1490 : R [false, true, false, false, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk1491 : R [true, true, false, false, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk1492 : R [false, false, true, false, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk1493 : R [true, false, true, false, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk1494 : R [false, true, true, false, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk1495 : R [true, true, true, false, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk1496 : R [false, false, false, true, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk1497 : R [true, false, false, true, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk1498 : R [false, true, false, true, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk1499 : R [true, true, false, true, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk1500 : R [false, false, true, true, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk1501 : R [true, false, true, true, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk1502 : R [false, true, true, true, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk1503 : R [true, true, true, true, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk1504 : R [false, false, false, false, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk1505 : R [true, false, false, false, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk1506 : R [false, true, false, false, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk1507 : R [true, true, false, false, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk1508 : R [false, false, true, false, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk1509 : R [true, false, true, false, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk1510 : R [false, true, true, false, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk1511 : R [true, true, true, false, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk1512 : R [false, false, false, true, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk1513 : R [true, false, false, true, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk1514 : R [false, true, false, true, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk1515 : R [true, true, false, true, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk1516 : R [false, false, true, true, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk1517 : R [true, false, true, true, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk1518 : R [false, true, true, true, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk1519 : R [true, true, true, true, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk1520 : R [false, false, false, false, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk1521 : R [true, false, false, false, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk1522 : R [false, true, false, false, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk1523 : R [true, true, false, false, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk1524 : R [false, false, true, false, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk1525 : R [true, false, true, false, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk1526 : R [false, true, true, false, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk1527 : R [true, true, true, false, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk1528 : R [false, false, false, true, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk1529 : R [true, false, false, true, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk1530 : R [false, true, false, true, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk1531 : R [true, true, false, true, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk1532 : R [false, false, true, true, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk1533 : R [true, false, true, true, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk1534 : R [false, true, true, true, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk1535 : R [true, true, true, true, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk1536 : R [false, false, false, false, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk1537 : R [true, false, false, false, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk1538 : R [false, true, false, false, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk1539 : R [true, true, false, false, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk1540 : R [false, false, true, false, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk1541 : R [true, false, true, false, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk1542 : R [false, true, true, false, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk1543 : R [true, true, true, false, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk1544 : R [false, false, false, true, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk1545 : R [true, false, false, true, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk1546 : R [false, true, false, true, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk1547 : R [true, true, false, true, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk1548 : R [false, false, true, true, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk1549 : R [true, false, true, true, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk1550 : R [false, true, true, true, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk1551 : R [true, true, true, true, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk1552 : R [false, false, false, false, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk1553 : R [true, false, false, false, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk1554 : R [false, true, false, false, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk1555 : R [true, true, false, false, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk1556 : R [false, false, true, false, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk1557 : R [true, false, true, false, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk1558 : R [false, true, true, false, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk1559 : R [true, true, true, false, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk1560 : R [false, false, false, true, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk1561 : R [true, false, false, true, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk1562 : R [false, true, false, true, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk1563 : R [true, true, false, true, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk1564 : R [false, false, true, true, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk1565 : R [true, false, true, true, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk1566 : R [false, true, true, true, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk1567 : R [true, true, true, true, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk1568 : R [false, false, false, false, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk1569 : R [true, false, false, false, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk1570 : R [false, true, false, false, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk1571 : R [true, true, false, false, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk1572 : R [false, false, true, false, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk1573 : R [true, false, true, false, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk1574 : R [false, true, true, false, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk1575 : R [true, true, true, false, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk1576 : R [false, false, false, true, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk1577 : R [true, false, false, true, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk1578 : R [false, true, false, true, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk1579 : R [true, true, false, true, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk1580 : R [false, false, true, true, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk1581 : R [true, false, true, true, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk1582 : R [false, true, true, true, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk1583 : R [true, true, true, true, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk1584 : R [false, false, false, false, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk1585 : R [true, false, false, false, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk1586 : R [false, true, false, false, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk1587 : R [true, true, false, false, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk1588 : R [false, false, true, false, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk1589 : R [true, false, true, false, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk1590 : R [false, true, true, false, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk1591 : R [true, true, true, false, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk1592 : R [false, false, false, true, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk1593 : R [true, false, false, true, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk1594 : R [false, true, false, true, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk1595 : R [true, true, false, true, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk1596 : R [false, false, true, true, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk1597 : R [true, false, true, true, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk1598 : R [false, true, true, true, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk1599 : R [true, true, true, true, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk1600 : R [false, false, false, false, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk1601 : R [true, false, false, false, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk1602 : R [false, true, false, false, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk1603 : R [true, true, false, false, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk1604 : R [false, false, true, false, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk1605 : R [true, false, true, false, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk1606 : R [false, true, true, false, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk1607 : R [true, true, true, false, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk1608 : R [false, false, false, true, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk1609 : R [true, false, false, true, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk1610 : R [false, true, false, true, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk1611 : R [true, true, false, true, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk1612 : R [false, false, true, true, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk1613 : R [true, false, true, true, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk1614 : R [false, true, true, true, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk1615 : R [true, true, true, true, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk1616 : R [false, false, false, false, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk1617 : R [true, false, false, false, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk1618 : R [false, true, false, false, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk1619 : R [true, true, false, false, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk1620 : R [false, false, true, false, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk1621 : R [true, false, true, false, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk1622 : R [false, true, true, false, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk1623 : R [true, true, true, false, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk1624 : R [false, false, false, true, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk1625 : R [true, false, false, true, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk1626 : R [false, true, false, true, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk1627 : R [true, true, false, true, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk1628 : R [false, false, true, true, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk1629 : R [true, false, true, true, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk1630 : R [false, true, true, true, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk1631 : R [true, true, true, true, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk1632 : R [false, false, false, false, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk1633 : R [true, false, false, false, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk1634 : R [false, true, false, false, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk1635 : R [true, true, false, false, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk1636 : R [false, false, true, false, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk1637 : R [true, false, true, false, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk1638 : R [false, true, true, false, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk1639 : R [true, true, true, false, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk1640 : R [false, false, false, true, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk1641 : R [true, false, false, true, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk1642 : R [false, true, false, true, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk1643 : R [true, true, false, true, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk1644 : R [false, false, true, true, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk1645 : R [true, false, true, true, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk1646 : R [false, true, true, true, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk1647 : R [true, true, true, true, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk1648 : R [false, false, false, false, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk1649 : R [true, false, false, false, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk1650 : R [false, true, false, false, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk1651 : R [true, true, false, false, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk1652 : R [false, false, true, false, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk1653 : R [true, false, true, false, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk1654 : R [false, true, true, false, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk1655 : R [true, true, true, false, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk1656 : R [false, false, false, true, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk1657 : R [true, false, false, true, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk1658 : R [false, true, false, true, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk1659 : R [true, true, false, true, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk1660 : R [false, false, true, true, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk1661 : R [true, false, true, true, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk1662 : R [false, true, true, true, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk1663 : R [true, true, true, true, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk1664 : R [false, false, false, false, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk1665 : R [true, false, false, false, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk1666 : R [false, true, false, false, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk1667 : R [true, true, false, false, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk1668 : R [false, false, true, false, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk1669 : R [true, false, true, false, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk1670 : R [false, true, true, false, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk1671 : R [true, true, true, false, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk1672 : R [false, false, false, true, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk1673 : R [true, false, false, true, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk1674 : R [false, true, false, true, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk1675 : R [true, true, false, true, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk1676 : R [false, false, true, true, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk1677 : R [true, false, true, true, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk1678 : R [false, true, true, true, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk1679 : R [true, true, true, true, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk1680 : R [false, false, false, false, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk1681 : R [true, false, false, false, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk1682 : R [false, true, false, false, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk1683 : R [true, true, false, false, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk1684 : R [false, false, true, false, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk1685 : R [true, false, true, false, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk1686 : R [false, true, true, false, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk1687 : R [true, true, true, false, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk1688 : R [false, false, false, true, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk1689 : R [true, false, false, true, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk1690 : R [false, true, false, true, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk1691 : R [true, true, false, true, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk1692 : R [false, false, true, true, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk1693 : R [true, false, true, true, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk1694 : R [false, true, true, true, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk1695 : R [true, true, true, true, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk1696 : R [false, false, false, false, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk1697 : R [true, false, false, false, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk1698 : R [false, true, false, false, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk1699 : R [true, true, false, false, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk1700 : R [false, false, true, false, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk1701 : R [true, false, true, false, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk1702 : R [false, true, true, false, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk1703 : R [true, true, true, false, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk1704 : R [false, false, false, true, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk1705 : R [true, false, false, true, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk1706 : R [false, true, false, true, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk1707 : R [true, true, false, true, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk1708 : R [false, false, true, true, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk1709 : R [true, false, true, true, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk1710 : R [false, true, true, true, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk1711 : R [true, true, true, true, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk1712 : R [false, false, false, false, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk1713 : R [true, false, false, false, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk1714 : R [false, true, false, false, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk1715 : R [true, true, false, false, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk1716 : R [false, false, true, false, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk1717 : R [true, false, true, false, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk1718 : R [false, true, true, false, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk1719 : R [true, true, true, false, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk1720 : R [false, false, false, true, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk1721 : R [true, false, false, true, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk1722 : R [false, true, false, true, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk1723 : R [true, true, false, true, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk1724 : R [false, false, true, true, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk1725 : R [true, false, true, true, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk1726 : R [false, true, true, true, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk1727 : R [true, true, true, true, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk1728 : R [false, false, false, false, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk1729 : R [true, false, false, false, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk1730 : R [false, true, false, false, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk1731 : R [true, true, false, false, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk1732 : R [false, false, true, false, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk1733 : R [true, false, true, false, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk1734 : R [false, true, true, false, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk1735 : R [true, true, true, false, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk1736 : R [false, false, false, true, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk1737 : R [true, false, false, true, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk1738 : R [false, true, false, true, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk1739 : R [true, true, false, true, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk1740 : R [false, false, true, true, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk1741 : R [true, false, true, true, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk1742 : R [false, true, true, true, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk1743 : R [true, true, true, true, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk1744 : R [false, false, false, false, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk1745 : R [true, false, false, false, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk1746 : R [false, true, false, false, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk1747 : R [true, true, false, false, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk1748 : R [false, false, true, false, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk1749 : R [true, false, true, false, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk1750 : R [false, true, true, false, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk1751 : R [true, true, true, false, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk1752 : R [false, false, false, true, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk1753 : R [true, false, false, true, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk1754 : R [false, true, false, true, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk1755 : R [true, true, false, true, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk1756 : R [false, false, true, true, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk1757 : R [true, false, true, true, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk1758 : R [false, true, true, true, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk1759 : R [true, true, true, true, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk1760 : R [false, false, false, false, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk1761 : R [true, false, false, false, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk1762 : R [false, true, false, false, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk1763 : R [true, true, false, false, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk1764 : R [false, false, true, false, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk1765 : R [true, false, true, false, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk1766 : R [false, true, true, false, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk1767 : R [true, true, true, false, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk1768 : R [false, false, false, true, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk1769 : R [true, false, false, true, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk1770 : R [false, true, false, true, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk1771 : R [true, true, false, true, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk1772 : R [false, false, true, true, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk1773 : R [true, false, true, true, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk1774 : R [false, true, true, true, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk1775 : R [true, true, true, true, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk1776 : R [false, false, false, false, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk1777 : R [true, false, false, false, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk1778 : R [false, true, false, false, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk1779 : R [true, true, false, false, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk1780 : R [false, false, true, false, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk1781 : R [true, false, true, false, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk1782 : R [false, true, true, false, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk1783 : R [true, true, true, false, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk1784 : R [false, false, false, true, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk1785 : R [true, false, false, true, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk1786 : R [false, true, false, true, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk1787 : R [true, true, false, true, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk1788 : R [false, false, true, true, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk1789 : R [true, false, true, true, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk1790 : R [false, true, true, true, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk1791 : R [true, true, true, true, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk1792 : R [false, false, false, false, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk1793 : R [true, false, false, false, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk1794 : R [false, true, false, false, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk1795 : R [true, true, false, false, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk1796 : R [false, false, true, false, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk1797 : R [true, false, true, false, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk1798 : R [false, true, true, false, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk1799 : R [true, true, true, false, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk1800 : R [false, false, false, true, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk1801 : R [true, false, false, true, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk1802 : R [false, true, false, true, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk1803 : R [true, true, false, true, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk1804 : R [false, false, true, true, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk1805 : R [true, false, true, true, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk1806 : R [false, true, true, true, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk1807 : R [true, true, true, true, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk1808 : R [false, false, false, false, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk1809 : R [true, false, false, false, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk1810 : R [false, true, false, false, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk1811 : R [true, true, false, false, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk1812 : R [false, false, true, false, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk1813 : R [true, false, true, false, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk1814 : R [false, true, true, false, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk1815 : R [true, true, true, false, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk1816 : R [false, false, false, true, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk1817 : R [true, false, false, true, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk1818 : R [false, true, false, true, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk1819 : R [true, true, false, true, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk1820 : R [false, false, true, true, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk1821 : R [true, false, true, true, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk1822 : R [false, true, true, true, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk1823 : R [true, true, true, true, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk1824 : R [false, false, false, false, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk1825 : R [true, false, false, false, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk1826 : R [false, true, false, false, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk1827 : R [true, true, false, false, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk1828 : R [false, false, true, false, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk1829 : R [true, false, true, false, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk1830 : R [false, true, true, false, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk1831 : R [true, true, true, false, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk1832 : R [false, false, false, true, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk1833 : R [true, false, false, true, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk1834 : R [false, true, false, true, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk1835 : R [true, true, false, true, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk1836 : R [false, false, true, true, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk1837 : R [true, false, true, true, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk1838 : R [false, true, true, true, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk1839 : R [true, true, true, true, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk1840 : R [false, false, false, false, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk1841 : R [true, false, false, false, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk1842 : R [false, true, false, false, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk1843 : R [true, true, false, false, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk1844 : R [false, false, true, false, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk1845 : R [true, false, true, false, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk1846 : R [false, true, true, false, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk1847 : R [true, true, true, false, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk1848 : R [false, false, false, true, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk1849 : R [true, false, false, true, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk1850 : R [false, true, false, true, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk1851 : R [true, true, false, true, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk1852 : R [false, false, true, true, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk1853 : R [true, false, true, true, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk1854 : R [false, true, true, true, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk1855 : R [true, true, true, true, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk1856 : R [false, false, false, false, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk1857 : R [true, false, false, false, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk1858 : R [false, true, false, false, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk1859 : R [true, true, false, false, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk1860 : R [false, false, true, false, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk1861 : R [true, false, true, false, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk1862 : R [false, true, true, false, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk1863 : R [true, true, true, false, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk1864 : R [false, false, false, true, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk1865 : R [true, false, false, true, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk1866 : R [false, true, false, true, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk1867 : R [true, true, false, true, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk1868 : R [false, false, true, true, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk1869 : R [true, false, true, true, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk1870 : R [false, true, true, true, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk1871 : R [true, true, true, true, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk1872 : R [false, false, false, false, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk1873 : R [true, false, false, false, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk1874 : R [false, true, false, false, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk1875 : R [true, true, false, false, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk1876 : R [false, false, true, false, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk1877 : R [true, false, true, false, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk1878 : R [false, true, true, false, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk1879 : R [true, true, true, false, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk1880 : R [false, false, false, true, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk1881 : R [true, false, false, true, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk1882 : R [false, true, false, true, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk1883 : R [true, true, false, true, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk1884 : R [false, false, true, true, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk1885 : R [true, false, true, true, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk1886 : R [false, true, true, true, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk1887 : R [true, true, true, true, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk1888 : R [false, false, false, false, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk1889 : R [true, false, false, false, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk1890 : R [false, true, false, false, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk1891 : R [true, true, false, false, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk1892 : R [false, false, true, false, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk1893 : R [true, false, true, false, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk1894 : R [false, true, true, false, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk1895 : R [true, true, true, false, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk1896 : R [false, false, false, true, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk1897 : R [true, false, false, true, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk1898 : R [false, true, false, true, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk1899 : R [true, true, false, true, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk1900 : R [false, false, true, true, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk1901 : R [true, false, true, true, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk1902 : R [false, true, true, true, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk1903 : R [true, true, true, true, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk1904 : R [false, false, false, false, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk1905 : R [true, false, false, false, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk1906 : R [false, true, false, false, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk1907 : R [true, true, false, false, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk1908 : R [false, false, true, false, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk1909 : R [true, false, true, false, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk1910 : R [false, true, true, false, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk1911 : R [true, true, true, false, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk1912 : R [false, false, false, true, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk1913 : R [true, false, false, true, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk1914 : R [false, true, false, true, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk1915 : R [true, true, false, true, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk1916 : R [false, false, true, true, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk1917 : R [true, false, true, true, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk1918 : R [false, true, true, true, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk1919 : R [true, true, true, true, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk1920 : R [false, false, false, false, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk1921 : R [true, false, false, false, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk1922 : R [false, true, false, false, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk1923 : R [true, true, false, false, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk1924 : R [false, false, true, false, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk1925 : R [true, false, true, false, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk1926 : R [false, true, true, false, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk1927 : R [true, true, true, false, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk1928 : R [false, false, false, true, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk1929 : R [true, false, false, true, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk1930 : R [false, true, false, true, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk1931 : R [true, true, false, true, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk1932 : R [false, false, true, true, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk1933 : R [true, false, true, true, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk1934 : R [false, true, true, true, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk1935 : R [true, true, true, true, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk1936 : R [false, false, false, false, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk1937 : R [true, false, false, false, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk1938 : R [false, true, false, false, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk1939 : R [true, true, false, false, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk1940 : R [false, false, true, false, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk1941 : R [true, false, true, false, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk1942 : R [false, true, true, false, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk1943 : R [true, true, true, false, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk1944 : R [false, false, false, true, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk1945 : R [true, false, false, true, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk1946 : R [false, true, false, true, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk1947 : R [true, true, false, true, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk1948 : R [false, false, true, true, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk1949 : R [true, false, true, true, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk1950 : R [false, true, true, true, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk1951 : R [true, true, true, true, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk1952 : R [false, false, false, false, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk1953 : R [true, false, false, false, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk1954 : R [false, true, false, false, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk1955 : R [true, true, false, false, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk1956 : R [false, false, true, false, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk1957 : R [true, false, true, false, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk1958 : R [false, true, true, false, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk1959 : R [true, true, true, false, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk1960 : R [false, false, false, true, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk1961 : R [true, false, false, true, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk1962 : R [false, true, false, true, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk1963 : R [true, true, false, true, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk1964 : R [false, false, true, true, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk1965 : R [true, false, true, true, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk1966 : R [false, true, true, true, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk1967 : R [true, true, true, true, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk1968 : R [false, false, false, false, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk1969 : R [true, false, false, false, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk1970 : R [false, true, false, false, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk1971 : R [true, true, false, false, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk1972 : R [false, false, true, false, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk1973 : R [true, false, true, false, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk1974 : R [false, true, true, false, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk1975 : R [true, true, true, false, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk1976 : R [false, false, false, true, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk1977 : R [true, false, false, true, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk1978 : R [false, true, false, true, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk1979 : R [true, true, false, true, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk1980 : R [false, false, true, true, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk1981 : R [true, false, true, true, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk1982 : R [false, true, true, true, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk1983 : R [true, true, true, true, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk1984 : R [false, false, false, false, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk1985 : R [true, false, false, false, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk1986 : R [false, true, false, false, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk1987 : R [true, true, false, false, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk1988 : R [false, false, true, false, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk1989 : R [true, false, true, false, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk1990 : R [false, true, true, false, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk1991 : R [true, true, true, false, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk1992 : R [false, false, false, true, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk1993 : R [true, false, false, true, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk1994 : R [false, true, false, true, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk1995 : R [true, true, false, true, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk1996 : R [false, false, true, true, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk1997 : R [true, false, true, true, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk1998 : R [false, true, true, true, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk1999 : R [true, true, true, true, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk2000 : R [false, false, false, false, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk2001 : R [true, false, false, false, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk2002 : R [false, true, false, false, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk2003 : R [true, true, false, false, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk2004 : R [false, false, true, false, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk2005 : R [true, false, true, false, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk2006 : R [false, true, true, false, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk2007 : R [true, true, true, false, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk2008 : R [false, false, false, true, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk2009 : R [true, false, false, true, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk2010 : R [false, true, false, true, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk2011 : R [true, true, false, true, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk2012 : R [false, false, true, true, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk2013 : R [true, false, true, true, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk2014 : R [false, true, true, true, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk2015 : R [true, true, true, true, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk2016 : R [false, false, false, false, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk2017 : R [true, false, false, false, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk2018 : R [false, true, false, false, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk2019 : R [true, true, false, false, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk2020 : R [false, false, true, false, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk2021 : R [true, false, true, false, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk2022 : R [false, true, true, false, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk2023 : R [true, true, true, false, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk2024 : R [false, false, false, true, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk2025 : R [true, false, false, true, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk2026 : R [false, true, false, true, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk2027 : R [true, true, false, true, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk2028 : R [false, false, true, true, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk2029 : R [true, false, true, true, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk2030 : R [false, true, true, true, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk2031 : R [true, true, true, true, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk2032 : R [false, false, false, false, true, true, true, true, true, true, true] := by decide +kernel

theorem chunk2033 : R [true, false, false, false, true, true, true, true, true, true, true] := by decide +kernel

theorem chunk2034 : R [false, true, false, false, true, true, true, true, true, true, true] := by decide +kernel

theorem chunk2035 : R [true, true, false, false, true, true, true, true, true, true, true] := by decide +kernel

theorem chunk2036 : R [false, false, true, false, true, true, true, true, true, true, true] := by decide +kernel

theorem chunk2037 : R [true, false, true, false, true, true, true, true, true, true, true] := by decide +kernel

theorem chunk2038 : R [false, true, true, false, true, true, true, true, true, true, true] := by decide +kernel

theorem chunk2039 : R [true, true, true, false, true, true, true, true, true, true, true] := by decide +kernel

theorem chunk2040 : R [false, false, false, true, true, true, true, true, true, true, true] := by decide +kernel

theorem chunk2041 : R [true, false, false, true, true, true, true, true, true, true, true] := by decide +kernel

theorem chunk2042 : R [false, true, false, true, true, true, true, true, true, true, true] := by decide +kernel

theorem chunk2043 : R [true, true, false, true, true, true, true, true, true, true, true] := by decide +kernel

theorem chunk2044 : R [false, false, true, true, true, true, true, true, true, true, true] := by decide +kernel

theorem chunk2045 : R [true, false, true, true, true, true, true, true, true, true, true] := by decide +kernel

theorem chunk2046 : R [false, true, true, true, true, true, true, true, true, true, true] := by decide +kernel

theorem chunk2047 : R [true, true, true, true, true, true, true, true, true, true, true] := by decide +kernel

set_option maxRecDepth 100000 in
theorem allBitsK : allBits 11 = [[false, false, false, false, false, false, false, false, false, false, false], [true, false, false, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false, false, false], [true, true, false, false, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false, false, false], [true, false, true, false, false, false, false, false, false, false, false], [false, true, true, false, false, false, false, false, false, false, false], [true, true, true, false, false, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false, false, false], [true, false, false, true, false, false, false, false, false, false, false], [false, true, false, true, false, false, false, false, false, false, false], [true, true, false, true, false, false, false, false, false, false, false], [false, false, true, true, false, false, false, false, false, false, false], [true, false, true, true, false, false, false, false, false, false, false], [false, true, true, true, false, false, false, false, false, false, false], [true, true, true, true, false, false, false, false, false, false, false], [false, false, false, false, true, false, false, false, false, false, false], [true, false, false, false, true, false, false, false, false, false, false], [false, true, false, false, true, false, false, false, false, false, false], [true, true, false, false, true, false, false, false, false, false, false], [false, false, true, false, true, false, false, false, false, false, false], [true, false, true, false, true, false, false, false, false, false, false], [false, true, true, false, true, false, false, false, false, false, false], [true, true, true, false, true, false, false, false, false, false, false], [false, false, false, true, true, false, false, false, false, false, false], [true, false, false, true, true, false, false, false, false, false, false], [false, true, false, true, true, false, false, false, false, false, false], [true, true, false, true, true, false, false, false, false, false, false], [false, false, true, true, true, false, false, false, false, false, false], [true, false, true, true, true, false, false, false, false, false, false], [false, true, true, true, true, false, false, false, false, false, false], [true, true, true, true, true, false, false, false, false, false, false], [false, false, false, false, false, true, false, false, false, false, false], [true, false, false, false, false, true, false, false, false, false, false], [false, true, false, false, false, true, false, false, false, false, false], [true, true, false, false, false, true, false, false, false, false, false], [false, false, true, false, false, true, false, false, false, false, false], [true, false, true, false, false, true, false, false, false, false, false], [false, true, true, false, false, true, false, false, false, false, false], [true, true, true, false, false, true, false, false, false, false, false], [false, false, false, true, false, true, false, false, false, false, false], [true, false, false, true, false, true, false, false, false, false, false], [false, true, false, true, false, true, false, false, false, false, false], [true, true, false, true, false, true, false, false, false, false, false], [false, false, true, true, false, true, false, false, false, false, false], [true, false, true, true, false, true, false, false, false, false, false], [false, true, true, true, false, true, false, false, false, false, false], [true, true, true, true, false, true, false, false, false, false, false], [false, false, false, false, true, true, false, false, false, false, false], [true, false, false, false, true, true, false, false, false, false, false], [false, true, false, false, true, true, false, false, false, false, false], [true, true, false, false, true, true, false, false, false, false, false], [false, false, true, false, true, true, false, false, false, false, false], [true, false, true, false, true, true, false, false, false, false, false], [false, true, true, false, true, true, false, false, false, false, false], [true, true, true, false, true, true, false, false, false, false, false], [false, false, false, true, true, true, false, false, false, false, false], [true, false, false, true, true, true, false, false, false, false, false], [false, true, false, true, true, true, false, false, false, false, false], [true, true, false, true, true, true, false, false, false, false, false], [false, false, true, true, true, true, false, false, false, false, false], [true, false, true, true, true, true, false, false, false, false, false], [false, true, true, true, true, true, false, false, false, false, false], [true, true, true, true, true, true, false, false, false, false, false], [false, false, false, false, false, false, true, false, false, false, false], [true, false, false, false, false, false, true, false, false, false, false], [false, true, false, false, false, false, true, false, false, false, false], [true, true, false, false, false, false, true, false, false, false, false], [false, false, true, false, false, false, true, false, false, false, false], [true, false, true, false, false, false, true, false, false, false, false], [false, true, true, false, false, false, true, false, false, false, false], [true, true, true, false, false, false, true, false, false, false, false], [false, false, false, true, false, false, true, false, false, false, false], [true, false, false, true, false, false, true, false, false, false, false], [false, true, false, true, false, false, true, false, false, false, false], [true, true, false, true, false, false, true, false, false, false, false], [false, false, true, true, false, false, true, false, false, false, false], [true, false, true, true, false, false, true, false, false, false, false], [false, true, true, true, false, false, true, false, false, false, false], [true, true, true, true, false, false, true, false, false, false, false], [false, false, false, false, true, false, true, false, false, false, false], [true, false, false, false, true, false, true, false, false, false, false], [false, true, false, false, true, false, true, false, false, false, false], [true, true, false, false, true, false, true, false, false, false, false], [false, false, true, false, true, false, true, false, false, false, false], [true, false, true, false, true, false, true, false, false, false, false], [false, true, true, false, true, false, true, false, false, false, false], [true, true, true, false, true, false, true, false, false, false, false], [false, false, false, true, true, false, true, false, false, false, false], [true, false, false, true, true, false, true, false, false, false, false], [false, true, false, true, true, false, true, false, false, false, false], [true, true, false, true, true, false, true, false, false, false, false], [false, false, true, true, true, false, true, false, false, false, false], [true, false, true, true, true, false, true, false, false, false, false], [false, true, true, true, true, false, true, false, false, false, false], [true, true, true, true, true, false, true, false, false, false, false], [false, false, false, false, false, true, true, false, false, false, false], [true, false, false, false, false, true, true, false, false, false, false], [false, true, false, false, false, true, true, false, false, false, false], [true, true, false, false, false, true, true, false, false, false, false], [false, false, true, false, false, true, true, false, false, false, false], [true, false, true, false, false, true, true, false, false, false, false], [false, true, true, false, false, true, true, false, false, false, false], [true, true, true, false, false, true, true, false, false, false, false], [false, false, false, true, false, true, true, false, false, false, false], [true, false, false, true, false, true, true, false, false, false, false], [false, true, false, true, false, true, true, false, false, false, false], [true, true, false, true, false, true, true, false, false, false, false], [false, false, true, true, false, true, true, false, false, false, false], [true, false, true, true, false, true, true, false, false, false, false], [false, true, true, true, false, true, true, false, false, false, false], [true, true, true, true, false, true, true, false, false, false, false], [false, false, false, false, true, true, true, false, false, false, false], [true, false, false, false, true, true, true, false, false, false, false], [false, true, false, false, true, true, true, false, false, false, false], [true, true, false, false, true, true, true, false, false, false, false], [false, false, true, false, true, true, true, false, false, false, false], [true, false, true, false, true, true, true, false, false, false, false], [false, true, true, false, true, true, true, false, false, false, false], [true, true, true, false, true, true, true, false, false, false, false], [false, false, false, true, true, true, true, false, false, false, false], [true, false, false, true, true, true, true, false, false, false, false], [false, true, false, true, true, true, true, false, false, false, false], [true, true, false, true, true, true, true, false, false, false, false], [false, false, true, true, true, true, true, false, false, false, false], [true, false, true, true, true, true, true, false, false, false, false], [false, true, true, true, true, true, true, false, false, false, false], [true, true, true, true, true, true, true, false, false, false, false], [false, false, false, false, false, false, false, true, false, false, false], [true, false, false, false, false, false, false, true, false, false, false], [false, true, false, false, false, false, false, true, false, false, false], [true, true, false, false, false, false, false, true, false, false, false], [false, false, true, false, false, false, false, true, false, false, false], [true, false, true, false, false, false, false, true, false, false, false], [false, true, true, false, false, false, false, true, false, false, false], [true, true, true, false, false, false, false, true, false, false, false], [false, false, false, true, false, false, false, true, false, false, false], [true, false, false, true, false, false, false, true, false, false, false], [false, true, false, true, false, false, false, true, false, false, false], [true, true, false, true, false, false, false, true, false, false, false], [false, false, true, true, false, false, false, true, false, false, false], [true, false, true, true, false, false, false, true, false, false, false], [false, true, true, true, false, false, false, true, false, false, false], [true, true, true, true, false, false, false, true, false, false, false], [false, false, false, false, true, false, false, true, false, false, false], [true, false, false, false, true, false, false, true, false, false, false], [false, true, false, false, true, false, false, true, false, false, false], [true, true, false, false, true, false, false, true, false, false, false], [false, false, true, false, true, false, false, true, false, false, false], [true, false, true, false, true, false, false, true, false, false, false], [false, true, true, false, true, false, false, true, false, false, false], [true, true, true, false, true, false, false, true, false, false, false], [false, false, false, true, true, false, false, true, false, false, false], [true, false, false, true, true, false, false, true, false, false, false], [false, true, false, true, true, false, false, true, false, false, false], [true, true, false, true, true, false, false, true, false, false, false], [false, false, true, true, true, false, false, true, false, false, false], [true, false, true, true, true, false, false, true, false, false, false], [false, true, true, true, true, false, false, true, false, false, false], [true, true, true, true, true, false, false, true, false, false, false], [false, false, false, false, false, true, false, true, false, false, false], [true, false, false, false, false, true, false, true, false, false, false], [false, true, false, false, false, true, false, true, false, false, false], [true, true, false, false, false, true, false, true, false, false, false], [false, false, true, false, false, true, false, true, false, false, false], [true, false, true, false, false, true, false, true, false, false, false], [false, true, true, false, false, true, false, true, false, false, false], [true, true, true, false, false, true, false, true, false, false, false], [false, false, false, true, false, true, false, true, false, false, false], [true, false, false, true, false, true, false, true, false, false, false], [false, true, false, true, false, true, false, true, false, false, false], [true, true, false, true, false, true, false, true, false, false, false], [false, false, true, true, false, true, false, true, false, false, false], [true, false, true, true, false, true, false, true, false, false, false], [false, true, true, true, false, true, false, true, false, false, false], [true, true, true, true, false, true, false, true, false, false, false], [false, false, false, false, true, true, false, true, false, false, false], [true, false, false, false, true, true, false, true, false, false, false], [false, true, false, false, true, true, false, true, false, false, false], [true, true, false, false, true, true, false, true, false, false, false], [false, false, true, false, true, true, false, true, false, false, false], [true, false, true, false, true, true, false, true, false, false, false], [false, true, true, false, true, true, false, true, false, false, false], [true, true, true, false, true, true, false, true, false, false, false], [false, false, false, true, true, true, false, true, false, false, false], [true, false, false, true, true, true, false, true, false, false, false], [false, true, false, true, true, true, false, true, false, false, false], [true, true, false, true, true, true, false, true, false, false, false], [false, false, true, true, true, true, false, true, false, false, false], [true, false, true, true, true, true, false, true, false, false, false], [false, true, true, true, true, true, false, true, false, false, false], [true, true, true, true, true, true, false, true, false, false, false], [false, false, false, false, false, false, true, true, false, false, false], [true, false, false, false, false, false, true, true, false, false, false], [false, true, false, false, false, false, true, true, false, false, false], [true, true, false, false, false, false, true, true, false, false, false], [false, false, true, false, false, false, true, true, false, false, false], [true, false, true, false, false, false, true, true, false, false, false], [false, true, true, false, false, false, true, true, false, false, false], [true, true, true, false, false, false, true, true, false, false, false], [false, false, false, true, false, false, true, true, false, false, false], [true, false, false, true, false, false, true, true, false, false, false], [false, true, false, true, false, false, true, true, false, false, false], [true, true, false, true, false, false, true, true, false, false, false], [false, false, true, true, false, false, true, true, false, false, false], [true, false, true, true, false, false, true, true, false, false, false], [false, true, true, true, false, false, true, true, false, false, false], [true, true, true, true, false, false, true, true, false, false, false], [false, false, false, false, true, false, true, true, false, false, false], [true, false, false, false, true, false, true, true, false, false, false], [false, true, false, false, true, false, true, true, false, false, false], [true, true, false, false, true, false, true, true, false, false, false], [false, false, true, false, true, false, true, true, false, false, false], [true, false, true, false, true, false, true, true, false, false, false], [false, true, true, false, true, false, true, true, false, false, false], [true, true, true, false, true, false, true, true, false, false, false], [false, false, false, true, true, false, true, true, false, false, false], [true, false, false, true, true, false, true, true, false, false, false], [false, true, false, true, true, false, true, true, false, false, false], [true, true, false, true, true, false, true, true, false, false, false], [false, false, true, true, true, false, true, true, false, false, false], [true, false, true, true, true, false, true, true, false, false, false], [false, true, true, true, true, false, true, true, false, false, false], [true, true, true, true, true, false, true, true, false, false, false], [false, false, false, false, false, true, true, true, false, false, false], [true, false, false, false, false, true, true, true, false, false, false], [false, true, false, false, false, true, true, true, false, false, false], [true, true, false, false, false, true, true, true, false, false, false], [false, false, true, false, false, true, true, true, false, false, false], [true, false, true, false, false, true, true, true, false, false, false], [false, true, true, false, false, true, true, true, false, false, false], [true, true, true, false, false, true, true, true, false, false, false], [false, false, false, true, false, true, true, true, false, false, false], [true, false, false, true, false, true, true, true, false, false, false], [false, true, false, true, false, true, true, true, false, false, false], [true, true, false, true, false, true, true, true, false, false, false], [false, false, true, true, false, true, true, true, false, false, false], [true, false, true, true, false, true, true, true, false, false, false], [false, true, true, true, false, true, true, true, false, false, false], [true, true, true, true, false, true, true, true, false, false, false], [false, false, false, false, true, true, true, true, false, false, false], [true, false, false, false, true, true, true, true, false, false, false], [false, true, false, false, true, true, true, true, false, false, false], [true, true, false, false, true, true, true, true, false, false, false], [false, false, true, false, true, true, true, true, false, false, false], [true, false, true, false, true, true, true, true, false, false, false], [false, true, true, false, true, true, true, true, false, false, false], [true, true, true, false, true, true, true, true, false, false, false], [false, false, false, true, true, true, true, true, false, false, false], [true, false, false, true, true, true, true, true, false, false, false], [false, true, false, true, true, true, true, true, false, false, false], [true, true, false, true, true, true, true, true, false, false, false], [false, false, true, true, true, true, true, true, false, false, false], [true, false, true, true, true, true, true, true, false, false, false], [false, true, true, true, true, true, true, true, false, false, false], [true, true, true, true, true, true, true, true, false, false, false], [false, false, false, false, false, false, false, false, true, false, false], [true, false, false, false, false, false, false, false, true, false, false], [false, true, false, false, false, false, false, false, true, false, false], [true, true, false, false, false, false, false, false, true, false, false], [false, false, true, false, false, false, false, false, true, false, false], [true, false, true, false, false, false, false, false, true, false, false], [false, true, true, false, false, false, false, false, true, false, false], [true, true, true, false, false, false, false, false, true, false, false], [false, false, false, true, false, false, false, false, true, false, false], [true, false, false, true, false, false, false, false, true, false, false], [false, true, false, true, false, false, false, false, true, false, false], [true, true, false, true, false, false, false, false, true, false, false], [false, false, true, true, false, false, false, false, true, false, false], [true, false, true, true, false, false, false, false, true, false, false], [false, true, true, true, false, false, false, false, true, false, false], [true, true, true, true, false, false, false, false, true, false, false], [false, false, false, false, true, false, false, false, true, false, false], [true, false, false, false, true, false, false, false, true, false, false], [false, true, false, false, true, false, false, false, true, false, false], [true, true, false, false, true, false, false, false, true, false, false], [false, false, true, false, true, false, false, false, true, false, false], [true, false, true, false, true, false, false, false, true, false, false], [false, true, true, false, true, false, false, false, true, false, false], [true, true, true, false, true, false, false, false, true, false, false], [false, false, false, true, true, false, false, false, true, false, false], [true, false, false, true, true, false, false, false, true, false, false], [false, true, false, true, true, false, false, false, true, false, false], [true, true, false, true, true, false, false, false, true, false, false], [false, false, true, true, true, false, false, false, true, false, false], [true, false, true, true, true, false, false, false, true, false, false], [false, true, true, true, true, false, false, false, true, false, false], [true, true, true, true, true, false, false, false, true, false, false], [false, false, false, false, false, true, false, false, true, false, false], [true, false, false, false, false, true, false, false, true, false, false], [false, true, false, false, false, true, false, false, true, false, false], [true, true, false, false, false, true, false, false, true, false, false], [false, false, true, false, false, true, false, false, true, false, false], [true, false, true, false, false, true, false, false, true, false, false], [false, true, true, false, false, true, false, false, true, false, false], [true, true, true, false, false, true, false, false, true, false, false], [false, false, false, true, false, true, false, false, true, false, false], [true, false, false, true, false, true, false, false, true, false, false], [false, true, false, true, false, true, false, false, true, false, false], [true, true, false, true, false, true, false, false, true, false, false], [false, false, true, true, false, true, false, false, true, false, false], [true, false, true, true, false, true, false, false, true, false, false], [false, true, true, true, false, true, false, false, true, false, false], [true, true, true, true, false, true, false, false, true, false, false], [false, false, false, false, true, true, false, false, true, false, false], [true, false, false, false, true, true, false, false, true, false, false], [false, true, false, false, true, true, false, false, true, false, false], [true, true, false, false, true, true, false, false, true, false, false], [false, false, true, false, true, true, false, false, true, false, false], [true, false, true, false, true, true, false, false, true, false, false], [false, true, true, false, true, true, false, false, true, false, false], [true, true, true, false, true, true, false, false, true, false, false], [false, false, false, true, true, true, false, false, true, false, false], [true, false, false, true, true, true, false, false, true, false, false], [false, true, false, true, true, true, false, false, true, false, false], [true, true, false, true, true, true, false, false, true, false, false], [false, false, true, true, true, true, false, false, true, false, false], [true, false, true, true, true, true, false, false, true, false, false], [false, true, true, true, true, true, false, false, true, false, false], [true, true, true, true, true, true, false, false, true, false, false], [false, false, false, false, false, false, true, false, true, false, false], [true, false, false, false, false, false, true, false, true, false, false], [false, true, false, false, false, false, true, false, true, false, false], [true, true, false, false, false, false, true, false, true, false, false], [false, false, true, false, false, false, true, false, true, false, false], [true, false, true, false, false, false, true, false, true, false, false], [false, true, true, false, false, false, true, false, true, false, false], [true, true, true, false, false, false, true, false, true, false, false], [false, false, false, true, false, false, true, false, true, false, false], [true, false, false, true, false, false, true, false, true, false, false], [false, true, false, true, false, false, true, false, true, false, false], [true, true, false, true, false, false, true, false, true, false, false], [false, false, true, true, false, false, true, false, true, false, false], [true, false, true, true, false, false, true, false, true, false, false], [false, true, true, true, false, false, true, false, true, false, false], [true, true, true, true, false, false, true, false, true, false, false], [false, false, false, false, true, false, true, false, true, false, false], [true, false, false, false, true, false, true, false, true, false, false], [false, true, false, false, true, false, true, false, true, false, false], [true, true, false, false, true, false, true, false, true, false, false], [false, false, true, false, true, false, true, false, true, false, false], [true, false, true, false, true, false, true, false, true, false, false], [false, true, true, false, true, false, true, false, true, false, false], [true, true, true, false, true, false, true, false, true, false, false], [false, false, false, true, true, false, true, false, true, false, false], [true, false, false, true, true, false, true, false, true, false, false], [false, true, false, true, true, false, true, false, true, false, false], [true, true, false, true, true, false, true, false, true, false, false], [false, false, true, true, true, false, true, false, true, false, false], [true, false, true, true, true, false, true, false, true, false, false], [false, true, true, true, true, false, true, false, true, false, false], [true, true, true, true, true, false, true, false, true, false, false], [false, false, false, false, false, true, true, false, true, false, false], [true, false, false, false, false, true, true, false, true, false, false], [false, true, false, false, false, true, true, false, true, false, false], [true, true, false, false, false, true, true, false, true, false, false], [false, false, true, false, false, true, true, false, true, false, false], [true, false, true, false, false, true, true, false, true, false, false], [false, true, true, false, false, true, true, false, true, false, false], [true, true, true, false, false, true, true, false, true, false, false], [false, false, false, true, false, true, true, false, true, false, false], [true, false, false, true, false, true, true, false, true, false, false], [false, true, false, true, false, true, true, false, true, false, false], [true, true, false, true, false, true, true, false, true, false, false], [false, false, true, true, false, true, true, false, true, false, false], [true, false, true, true, false, true, true, false, true, false, false], [false, true, true, true, false, true, true, false, true, false, false], [true, true, true, true, false, true, true, false, true, false, false], [false, false, false, false, true, true, true, false, true, false, false], [true, false, false, false, true, true, true, false, true, false, false], [false, true, false, false, true, true, true, false, true, false, false], [true, true, false, false, true, true, true, false, true, false, false], [false, false, true, false, true, true, true, false, true, false, false], [true, false, true, false, true, true, true, false, true, false, false], [false, true, true, false, true, true, true, false, true, false, false], [true, true, true, false, true, true, true, false, true, false, false], [false, false, false, true, true, true, true, false, true, false, false], [true, false, false, true, true, true, true, false, true, false, false], [false, true, false, true, true, true, true, false, true, false, false], [true, true, false, true, true, true, true, false, true, false, false], [false, false, true, true, true, true, true, false, true, false, false], [true, false, true, true, true, true, true, false, true, false, false], [false, true, true, true, true, true, true, false, true, false, false], [true, true, true, true, true, true, true, false, true, false, false], [false, false, false, false, false, false, false, true, true, false, false], [true, false, false, false, false, false, false, true, true, false, false], [false, true, false, false, false, false, false, true, true, false, false], [true, true, false, false, false, false, false, true, true, false, false], [false, false, true, false, false, false, false, true, true, false, false], [true, false, true, false, false, false, false, true, true, false, false], [false, true, true, false, false, false, false, true, true, false, false], [true, true, true, false, false, false, false, true, true, false, false], [false, false, false, true, false, false, false, true, true, false, false], [true, false, false, true, false, false, false, true, true, false, false], [false, true, false, true, false, false, false, true, true, false, false], [true, true, false, true, false, false, false, true, true, false, false], [false, false, true, true, false, false, false, true, true, false, false], [true, false, true, true, false, false, false, true, true, false, false], [false, true, true, true, false, false, false, true, true, false, false], [true, true, true, true, false, false, false, true, true, false, false], [false, false, false, false, true, false, false, true, true, false, false], [true, false, false, false, true, false, false, true, true, false, false], [false, true, false, false, true, false, false, true, true, false, false], [true, true, false, false, true, false, false, true, true, false, false], [false, false, true, false, true, false, false, true, true, false, false], [true, false, true, false, true, false, false, true, true, false, false], [false, true, true, false, true, false, false, true, true, false, false], [true, true, true, false, true, false, false, true, true, false, false], [false, false, false, true, true, false, false, true, true, false, false], [true, false, false, true, true, false, false, true, true, false, false], [false, true, false, true, true, false, false, true, true, false, false], [true, true, false, true, true, false, false, true, true, false, false], [false, false, true, true, true, false, false, true, true, false, false], [true, false, true, true, true, false, false, true, true, false, false], [false, true, true, true, true, false, false, true, true, false, false], [true, true, true, true, true, false, false, true, true, false, false], [false, false, false, false, false, true, false, true, true, false, false], [true, false, false, false, false, true, false, true, true, false, false], [false, true, false, false, false, true, false, true, true, false, false], [true, true, false, false, false, true, false, true, true, false, false], [false, false, true, false, false, true, false, true, true, false, false], [true, false, true, false, false, true, false, true, true, false, false], [false, true, true, false, false, true, false, true, true, false, false], [true, true, true, false, false, true, false, true, true, false, false], [false, false, false, true, false, true, false, true, true, false, false], [true, false, false, true, false, true, false, true, true, false, false], [false, true, false, true, false, true, false, true, true, false, false], [true, true, false, true, false, true, false, true, true, false, false], [false, false, true, true, false, true, false, true, true, false, false], [true, false, true, true, false, true, false, true, true, false, false], [false, true, true, true, false, true, false, true, true, false, false], [true, true, true, true, false, true, false, true, true, false, false], [false, false, false, false, true, true, false, true, true, false, false], [true, false, false, false, true, true, false, true, true, false, false], [false, true, false, false, true, true, false, true, true, false, false], [true, true, false, false, true, true, false, true, true, false, false], [false, false, true, false, true, true, false, true, true, false, false], [true, false, true, false, true, true, false, true, true, false, false], [false, true, true, false, true, true, false, true, true, false, false], [true, true, true, false, true, true, false, true, true, false, false], [false, false, false, true, true, true, false, true, true, false, false], [true, false, false, true, true, true, false, true, true, false, false], [false, true, false, true, true, true, false, true, true, false, false], [true, true, false, true, true, true, false, true, true, false, false], [false, false, true, true, true, true, false, true, true, false, false], [true, false, true, true, true, true, false, true, true, false, false], [false, true, true, true, true, true, false, true, true, false, false], [true, true, true, true, true, true, false, true, true, false, false], [false, false, false, false, false, false, true, true, true, false, false], [true, false, false, false, false, false, true, true, true, false, false], [false, true, false, false, false, false, true, true, true, false, false], [true, true, false, false, false, false, true, true, true, false, false], [false, false, true, false, false, false, true, true, true, false, false], [true, false, true, false, false, false, true, true, true, false, false], [false, true, true, false, false, false, true, true, true, false, false], [true, true, true, false, false, false, true, true, true, false, false], [false, false, false, true, false, false, true, true, true, false, false], [true, false, false, true, false, false, true, true, true, false, false], [false, true, false, true, false, false, true, true, true, false, false], [true, true, false, true, false, false, true, true, true, false, false], [false, false, true, true, false, false, true, true, true, false, false], [true, false, true, true, false, false, true, true, true, false, false], [false, true, true, true, false, false, true, true, true, false, false], [true, true, true, true, false, false, true, true, true, false, false], [false, false, false, false, true, false, true, true, true, false, false], [true, false, false, false, true, false, true, true, true, false, false], [false, true, false, false, true, false, true, true, true, false, false], [true, true, false, false, true, false, true, true, true, false, false], [false, false, true, false, true, false, true, true, true, false, false], [true, false, true, false, true, false, true, true, true, false, false], [false, true, true, false, true, false, true, true, true, false, false], [true, true, true, false, true, false, true, true, true, false, false], [false, false, false, true, true, false, true, true, true, false, false], [true, false, false, true, true, false, true, true, true, false, false], [false, true, false, true, true, false, true, true, true, false, false], [true, true, false, true, true, false, true, true, true, false, false], [false, false, true, true, true, false, true, true, true, false, false], [true, false, true, true, true, false, true, true, true, false, false], [false, true, true, true, true, false, true, true, true, false, false], [true, true, true, true, true, false, true, true, true, false, false], [false, false, false, false, false, true, true, true, true, false, false], [true, false, false, false, false, true, true, true, true, false, false], [false, true, false, false, false, true, true, true, true, false, false], [true, true, false, false, false, true, true, true, true, false, false], [false, false, true, false, false, true, true, true, true, false, false], [true, false, true, false, false, true, true, true, true, false, false], [false, true, true, false, false, true, true, true, true, false, false], [true, true, true, false, false, true, true, true, true, false, false], [false, false, false, true, false, true, true, true, true, false, false], [true, false, false, true, false, true, true, true, true, false, false], [false, true, false, true, false, true, true, true, true, false, false], [true, true, false, true, false, true, true, true, true, false, false], [false, false, true, true, false, true, true, true, true, false, false], [true, false, true, true, false, true, true, true, true, false, false], [false, true, true, true, false, true, true, true, true, false, false], [true, true, true, true, false, true, true, true, true, false, false], [false, false, false, false, true, true, true, true, true, false, false], [true, false, false, false, true, true, true, true, true, false, false], [false, true, false, false, true, true, true, true, true, false, false], [true, true, false, false, true, true, true, true, true, false, false], [false, false, true, false, true, true, true, true, true, false, false], [true, false, true, false, true, true, true, true, true, false, false], [false, true, true, false, true, true, true, true, true, false, false], [true, true, true, false, true, true, true, true, true, false, false], [false, false, false, true, true, true, true, true, true, false, false], [true, false, false, true, true, true, true, true, true, false, false], [false, true, false, true, true, true, true, true, true, false, false], [true, true, false, true, true, true, true, true, true, false, false], [false, false, true, true, true, true, true, true, true, false, false], [true, false, true, true, true, true, true, true, true, false, false], [false, true, true, true, true, true, true, true, true, false, false], [true, true, true, true, true, true, true, true, true, false, false], [false, false, false, false, false, false, false, false, false, true, false], [true, false, false, false, false, false, false, false, false, true, false], [false, true, false, false, false, false, false, false, false, true, false], [true, true, false, false, false, false, false, false, false, true, false], [false, false, true, false, false, false, false, false, false, true, false], [true, false, true, false, false, false, false, false, false, true, false], [false, true, true, false, false, false, false, false, false, true, false], [true, true, true, false, false, false, false, false, false, true, false], [false, false, false, true, false, false, false, false, false, true, false], [true, false, false, true, false, false, false, false, false, true, false], [false, true, false, true, false, false, false, false, false, true, false], [true, true, false, true, false, false, false, false, false, true, false], [false, false, true, true, false, false, false, false, false, true, false], [true, false, true, true, false, false, false, false, false, true, false], [false, true, true, true, false, false, false, false, false, true, false], [true, true, true, true, false, false, false, false, false, true, false], [false, false, false, false, true, false, false, false, false, true, false], [true, false, false, false, true, false, false, false, false, true, false], [false, true, false, false, true, false, false, false, false, true, false], [true, true, false, false, true, false, false, false, false, true, false], [false, false, true, false, true, false, false, false, false, true, false], [true, false, true, false, true, false, false, false, false, true, false], [false, true, true, false, true, false, false, false, false, true, false], [true, true, true, false, true, false, false, false, false, true, false], [false, false, false, true, true, false, false, false, false, true, false], [true, false, false, true, true, false, false, false, false, true, false], [false, true, false, true, true, false, false, false, false, true, false], [true, true, false, true, true, false, false, false, false, true, false], [false, false, true, true, true, false, false, false, false, true, false], [true, false, true, true, true, false, false, false, false, true, false], [false, true, true, true, true, false, false, false, false, true, false], [true, true, true, true, true, false, false, false, false, true, false], [false, false, false, false, false, true, false, false, false, true, false], [true, false, false, false, false, true, false, false, false, true, false], [false, true, false, false, false, true, false, false, false, true, false], [true, true, false, false, false, true, false, false, false, true, false], [false, false, true, false, false, true, false, false, false, true, false], [true, false, true, false, false, true, false, false, false, true, false], [false, true, true, false, false, true, false, false, false, true, false], [true, true, true, false, false, true, false, false, false, true, false], [false, false, false, true, false, true, false, false, false, true, false], [true, false, false, true, false, true, false, false, false, true, false], [false, true, false, true, false, true, false, false, false, true, false], [true, true, false, true, false, true, false, false, false, true, false], [false, false, true, true, false, true, false, false, false, true, false], [true, false, true, true, false, true, false, false, false, true, false], [false, true, true, true, false, true, false, false, false, true, false], [true, true, true, true, false, true, false, false, false, true, false], [false, false, false, false, true, true, false, false, false, true, false], [true, false, false, false, true, true, false, false, false, true, false], [false, true, false, false, true, true, false, false, false, true, false], [true, true, false, false, true, true, false, false, false, true, false], [false, false, true, false, true, true, false, false, false, true, false], [true, false, true, false, true, true, false, false, false, true, false], [false, true, true, false, true, true, false, false, false, true, false], [true, true, true, false, true, true, false, false, false, true, false], [false, false, false, true, true, true, false, false, false, true, false], [true, false, false, true, true, true, false, false, false, true, false], [false, true, false, true, true, true, false, false, false, true, false], [true, true, false, true, true, true, false, false, false, true, false], [false, false, true, true, true, true, false, false, false, true, false], [true, false, true, true, true, true, false, false, false, true, false], [false, true, true, true, true, true, false, false, false, true, false], [true, true, true, true, true, true, false, false, false, true, false], [false, false, false, false, false, false, true, false, false, true, false], [true, false, false, false, false, false, true, false, false, true, false], [false, true, false, false, false, false, true, false, false, true, false], [true, true, false, false, false, false, true, false, false, true, false], [false, false, true, false, false, false, true, false, false, true, false], [true, false, true, false, false, false, true, false, false, true, false], [false, true, true, false, false, false, true, false, false, true, false], [true, true, true, false, false, false, true, false, false, true, false], [false, false, false, true, false, false, true, false, false, true, false], [true, false, false, true, false, false, true, false, false, true, false], [false, true, false, true, false, false, true, false, false, true, false], [true, true, false, true, false, false, true, false, false, true, false], [false, false, true, true, false, false, true, false, false, true, false], [true, false, true, true, false, false, true, false, false, true, false], [false, true, true, true, false, false, true, false, false, true, false], [true, true, true, true, false, false, true, false, false, true, false], [false, false, false, false, true, false, true, false, false, true, false], [true, false, false, false, true, false, true, false, false, true, false], [false, true, false, false, true, false, true, false, false, true, false], [true, true, false, false, true, false, true, false, false, true, false], [false, false, true, false, true, false, true, false, false, true, false], [true, false, true, false, true, false, true, false, false, true, false], [false, true, true, false, true, false, true, false, false, true, false], [true, true, true, false, true, false, true, false, false, true, false], [false, false, false, true, true, false, true, false, false, true, false], [true, false, false, true, true, false, true, false, false, true, false], [false, true, false, true, true, false, true, false, false, true, false], [true, true, false, true, true, false, true, false, false, true, false], [false, false, true, true, true, false, true, false, false, true, false], [true, false, true, true, true, false, true, false, false, true, false], [false, true, true, true, true, false, true, false, false, true, false], [true, true, true, true, true, false, true, false, false, true, false], [false, false, false, false, false, true, true, false, false, true, false], [true, false, false, false, false, true, true, false, false, true, false], [false, true, false, false, false, true, true, false, false, true, false], [true, true, false, false, false, true, true, false, false, true, false], [false, false, true, false, false, true, true, false, false, true, false], [true, false, true, false, false, true, true, false, false, true, false], [false, true, true, false, false, true, true, false, false, true, false], [true, true, true, false, false, true, true, false, false, true, false], [false, false, false, true, false, true, true, false, false, true, false], [true, false, false, true, false, true, true, false, false, true, false], [false, true, false, true, false, true, true, false, false, true, false], [true, true, false, true, false, true, true, false, false, true, false], [false, false, true, true, false, true, true, false, false, true, false], [true, false, true, true, false, true, true, false, false, true, false], [false, true, true, true, false, true, true, false, false, true, false], [true, true, true, true, false, true, true, false, false, true, false], [false, false, false, false, true, true, true, false, false, true, false], [true, false, false, false, true, true, true, false, false, true, false], [false, true, false, false, true, true, true, false, false, true, false], [true, true, false, false, true, true, true, false, false, true, false], [false, false, true, false, true, true, true, false, false, true, false], [true, false, true, false, true, true, true, false, false, true, false], [false, true, true, false, true, true, true, false, false, true, false], [true, true, true, false, true, true, true, false, false, true, false], [false, false, false, true, true, true, true, false, false, true, false], [true, false, false, true, true, true, true, false, false, true, false], [false, true, false, true, true, true, true, false, false, true, false], [true, true, false, true, true, true, true, false, false, true, false], [false, false, true, true, true, true, true, false, false, true, false], [true, false, true, true, true, true, true, false, false, true, false], [false, true, true, true, true, true, true, false, false, true, false], [true, true, true, true, true, true, true, false, false, true, false], [false, false, false, false, false, false, false, true, false, true, false], [true, false, false, false, false, false, false, true, false, true, false], [false, true, false, false, false, false, false, true, false, true, false], [true, true, false, false, false, false, false, true, false, true, false], [false, false, true, false, false, false, false, true, false, true, false], [true, false, true, false, false, false, false, true, false, true, false], [false, true, true, false, false, false, false, true, false, true, false], [true, true, true, false, false, false, false, true, false, true, false], [false, false, false, true, false, false, false, true, false, true, false], [true, false, false, true, false, false, false, true, false, true, false], [false, true, false, true, false, false, false, true, false, true, false], [true, true, false, true, false, false, false, true, false, true, false], [false, false, true, true, false, false, false, true, false, true, false], [true, false, true, true, false, false, false, true, false, true, false], [false, true, true, true, false, false, false, true, false, true, false], [true, true, true, true, false, false, false, true, false, true, false], [false, false, false, false, true, false, false, true, false, true, false], [true, false, false, false, true, false, false, true, false, true, false], [false, true, false, false, true, false, false, true, false, true, false], [true, true, false, false, true, false, false, true, false, true, false], [false, false, true, false, true, false, false, true, false, true, false], [true, false, true, false, true, false, false, true, false, true, false], [false, true, true, false, true, false, false, true, false, true, false], [true, true, true, false, true, false, false, true, false, true, false], [false, false, false, true, true, false, false, true, false, true, false], [true, false, false, true, true, false, false, true, false, true, false], [false, true, false, true, true, false, false, true, false, true, false], [true, true, false, true, true, false, false, true, false, true, false], [false, false, true, true, true, false, false, true, false, true, false], [true, false, true, true, true, false, false, true, false, true, false], [false, true, true, true, true, false, false, true, false, true, false], [true, true, true, true, true, false, false, true, false, true, false], [false, false, false, false, false, true, false, true, false, true, false], [true, false, false, false, false, true, false, true, false, true, false], [false, true, false, false, false, true, false, true, false, true, false], [true, true, false, false, false, true, false, true, false, true, false], [false, false, true, false, false, true, false, true, false, true, false], [true, false, true, false, false, true, false, true, false, true, false], [false, true, true, false, false, true, false, true, false, true, false], [true, true, true, false, false, true, false, true, false, true, false], [false, false, false, true, false, true, false, true, false, true, false], [true, false, false, true, false, true, false, true, false, true, false], [false, true, false, true, false, true, false, true, false, true, false], [true, true, false, true, false, true, false, true, false, true, false], [false, false, true, true, false, true, false, true, false, true, false], [true, false, true, true, false, true, false, true, false, true, false], [false, true, true, true, false, true, false, true, false, true, false], [true, true, true, true, false, true, false, true, false, true, false], [false, false, false, false, true, true, false, true, false, true, false], [true, false, false, false, true, true, false, true, false, true, false], [false, true, false, false, true, true, false, true, false, true, false], [true, true, false, false, true, true, false, true, false, true, false], [false, false, true, false, true, true, false, true, false, true, false], [true, false, true, false, true, true, false, true, false, true, false], [false, true, true, false, true, true, false, true, false, true, false], [true, true, true, false, true, true, false, true, false, true, false], [false, false, false, true, true, true, false, true, false, true, false], [true, false, false, true, true, true, false, true, false, true, false], [false, true, false, true, true, true, false, true, false, true, false], [true, true, false, true, true, true, false, true, false, true, false], [false, false, true, true, true, true, false, true, false, true, false], [true, false, true, true, true, true, false, true, false, true, false], [false, true, true, true, true, true, false, true, false, true, false], [true, true, true, true, true, true, false, true, false, true, false], [false, false, false, false, false, false, true, true, false, true, false], [true, false, false, false, false, false, true, true, false, true, false], [false, true, false, false, false, false, true, true, false, true, false], [true, true, false, false, false, false, true, true, false, true, false], [false, false, true, false, false, false, true, true, false, true, false], [true, false, true, false, false, false, true, true, false, true, false], [false, true, true, false, false, false, true, true, false, true, false], [true, true, true, false, false, false, true, true, false, true, false], [false, false, false, true, false, false, true, true, false, true, false], [true, false, false, true, false, false, true, true, false, true, false], [false, true, false, true, false, false, true, true, false, true, false], [true, true, false, true, false, false, true, true, false, true, false], [false, false, true, true, false, false, true, true, false, true, false], [true, false, true, true, false, false, true, true, false, true, false], [false, true, true, true, false, false, true, true, false, true, false], [true, true, true, true, false, false, true, true, false, true, false], [false, false, false, false, true, false, true, true, false, true, false], [true, false, false, false, true, false, true, true, false, true, false], [false, true, false, false, true, false, true, true, false, true, false], [true, true, false, false, true, false, true, true, false, true, false], [false, false, true, false, true, false, true, true, false, true, false], [true, false, true, false, true, false, true, true, false, true, false], [false, true, true, false, true, false, true, true, false, true, false], [true, true, true, false, true, false, true, true, false, true, false], [false, false, false, true, true, false, true, true, false, true, false], [true, false, false, true, true, false, true, true, false, true, false], [false, true, false, true, true, false, true, true, false, true, false], [true, true, false, true, true, false, true, true, false, true, false], [false, false, true, true, true, false, true, true, false, true, false], [true, false, true, true, true, false, true, true, false, true, false], [false, true, true, true, true, false, true, true, false, true, false], [true, true, true, true, true, false, true, true, false, true, false], [false, false, false, false, false, true, true, true, false, true, false], [true, false, false, false, false, true, true, true, false, true, false], [false, true, false, false, false, true, true, true, false, true, false], [true, true, false, false, false, true, true, true, false, true, false], [false, false, true, false, false, true, true, true, false, true, false], [true, false, true, false, false, true, true, true, false, true, false], [false, true, true, false, false, true, true, true, false, true, false], [true, true, true, false, false, true, true, true, false, true, false], [false, false, false, true, false, true, true, true, false, true, false], [true, false, false, true, false, true, true, true, false, true, false], [false, true, false, true, false, true, true, true, false, true, false], [true, true, false, true, false, true, true, true, false, true, false], [false, false, true, true, false, true, true, true, false, true, false], [true, false, true, true, false, true, true, true, false, true, false], [false, true, true, true, false, true, true, true, false, true, false], [true, true, true, true, false, true, true, true, false, true, false], [false, false, false, false, true, true, true, true, false, true, false], [true, false, false, false, true, true, true, true, false, true, false], [false, true, false, false, true, true, true, true, false, true, false], [true, true, false, false, true, true, true, true, false, true, false], [false, false, true, false, true, true, true, true, false, true, false], [true, false, true, false, true, true, true, true, false, true, false], [false, true, true, false, true, true, true, true, false, true, false], [true, true, true, false, true, true, true, true, false, true, false], [false, false, false, true, true, true, true, true, false, true, false], [true, false, false, true, true, true, true, true, false, true, false], [false, true, false, true, true, true, true, true, false, true, false], [true, true, false, true, true, true, true, true, false, true, false], [false, false, true, true, true, true, true, true, false, true, false], [true, false, true, true, true, true, true, true, false, true, false], [false, true, true, true, true, true, true, true, false, true, false], [true, true, true, true, true, true, true, true, false, true, false], [false, false, false, false, false, false, false, false, true, true, false], [true, false, false, false, false, false, false, false, true, true, false], [false, true, false, false, false, false, false, false, true, true, false], [true, true, false, false, false, false, false, false, true, true, false], [false, false, true, false, false, false, false, false, true, true, false], [true, false, true, false, false, false, false, false, true, true, false], [false, true, true, false, false, false, false, false, true, true, false], [true, true, true, false, false, false, false, false, true, true, false], [false, false, false, true, false, false, false, false, true, true, false], [true, false, false, true, false, false, false, false, true, true, false], [false, true, false, true, false, false, false, false, true, true, false], [true, true, false, true, false, false, false, false, true, true, false], [false, false, true, true, false, false, false, false, true, true, false], [true, false, true, true, false, false, false, false, true, true, false], [false, true, true, true, false, false, false, false, true, true, false], [true, true, true, true, false, false, false, false, true, true, false], [false, false, false, false, true, false, false, false, true, true, false], [true, false, false, false, true, false, false, false, true, true, false], [false, true, false, false, true, false, false, false, true, true, false], [true, true, false, false, true, false, false, false, true, true, false], [false, false, true, false, true, false, false, false, true, true, false], [true, false, true, false, true, false, false, false, true, true, false], [false, true, true, false, true, false, false, false, true, true, false], [true, true, true, false, true, false, false, false, true, true, false], [false, false, false, true, true, false, false, false, true, true, false], [true, false, false, true, true, false, false, false, true, true, false], [false, true, false, true, true, false, false, false, true, true, false], [true, true, false, true, true, false, false, false, true, true, false], [false, false, true, true, true, false, false, false, true, true, false], [true, false, true, true, true, false, false, false, true, true, false], [false, true, true, true, true, false, false, false, true, true, false], [true, true, true, true, true, false, false, false, true, true, false], [false, false, false, false, false, true, false, false, true, true, false], [true, false, false, false, false, true, false, false, true, true, false], [false, true, false, false, false, true, false, false, true, true, false], [true, true, false, false, false, true, false, false, true, true, false], [false, false, true, false, false, true, false, false, true, true, false], [true, false, true, false, false, true, false, false, true, true, false], [false, true, true, false, false, true, false, false, true, true, false], [true, true, true, false, false, true, false, false, true, true, false], [false, false, false, true, false, true, false, false, true, true, false], [true, false, false, true, false, true, false, false, true, true, false], [false, true, false, true, false, true, false, false, true, true, false], [true, true, false, true, false, true, false, false, true, true, false], [false, false, true, true, false, true, false, false, true, true, false], [true, false, true, true, false, true, false, false, true, true, false], [false, true, true, true, false, true, false, false, true, true, false], [true, true, true, true, false, true, false, false, true, true, false], [false, false, false, false, true, true, false, false, true, true, false], [true, false, false, false, true, true, false, false, true, true, false], [false, true, false, false, true, true, false, false, true, true, false], [true, true, false, false, true, true, false, false, true, true, false], [false, false, true, false, true, true, false, false, true, true, false], [true, false, true, false, true, true, false, false, true, true, false], [false, true, true, false, true, true, false, false, true, true, false], [true, true, true, false, true, true, false, false, true, true, false], [false, false, false, true, true, true, false, false, true, true, false], [true, false, false, true, true, true, false, false, true, true, false], [false, true, false, true, true, true, false, false, true, true, false], [true, true, false, true, true, true, false, false, true, true, false], [false, false, true, true, true, true, false, false, true, true, false], [true, false, true, true, true, true, false, false, true, true, false], [false, true, true, true, true, true, false, false, true, true, false], [true, true, true, true, true, true, false, false, true, true, false], [false, false, false, false, false, false, true, false, true, true, false], [true, false, false, false, false, false, true, false, true, true, false], [false, true, false, false, false, false, true, false, true, true, false], [true, true, false, false, false, false, true, false, true, true, false], [false, false, true, false, false, false, true, false, true, true, false], [true, false, true, false, false, false, true, false, true, true, false], [false, true, true, false, false, false, true, false, true, true, false], [true, true, true, false, false, false, true, false, true, true, false], [false, false, false, true, false, false, true, false, true, true, false], [true, false, false, true, false, false, true, false, true, true, false], [false, true, false, true, false, false, true, false, true, true, false], [true, true, false, true, false, false, true, false, true, true, false], [false, false, true, true, false, false, true, false, true, true, false], [true, false, true, true, false, false, true, false, true, true, false], [false, true, true, true, false, false, true, false, true, true, false], [true, true, true, true, false, false, true, false, true, true, false], [false, false, false, false, true, false, true, false, true, true, false], [true, false, false, false, true, false, true, false, true, true, false], [false, true, false, false, true, false, true, false, true, true, false], [true, true, false, false, true, false, true, false, true, true, false], [false, false, true, false, true, false, true, false, true, true, false], [true, false, true, false, true, false, true, false, true, true, false], [false, true, true, false, true, false, true, false, true, true, false], [true, true, true, false, true, false, true, false, true, true, false], [false, false, false, true, true, false, true, false, true, true, false], [true, false, false, true, true, false, true, false, true, true, false], [false, true, false, true, true, false, true, false, true, true, false], [true, true, false, true, true, false, true, false, true, true, false], [false, false, true, true, true, false, true, false, true, true, false], [true, false, true, true, true, false, true, false, true, true, false], [false, true, true, true, true, false, true, false, true, true, false], [true, true, true, true, true, false, true, false, true, true, false], [false, false, false, false, false, true, true, false, true, true, false], [true, false, false, false, false, true, true, false, true, true, false], [false, true, false, false, false, true, true, false, true, true, false], [true, true, false, false, false, true, true, false, true, true, false], [false, false, true, false, false, true, true, false, true, true, false], [true, false, true, false, false, true, true, false, true, true, false], [false, true, true, false, false, true, true, false, true, true, false], [true, true, true, false, false, true, true, false, true, true, false], [false, false, false, true, false, true, true, false, true, true, false], [true, false, false, true, false, true, true, false, true, true, false], [false, true, false, true, false, true, true, false, true, true, false], [true, true, false, true, false, true, true, false, true, true, false], [false, false, true, true, false, true, true, false, true, true, false], [true, false, true, true, false, true, true, false, true, true, false], [false, true, true, true, false, true, true, false, true, true, false], [true, true, true, true, false, true, true, false, true, true, false], [false, false, false, false, true, true, true, false, true, true, false], [true, false, false, false, true, true, true, false, true, true, false], [false, true, false, false, true, true, true, false, true, true, false], [true, true, false, false, true, true, true, false, true, true, false], [false, false, true, false, true, true, true, false, true, true, false], [true, false, true, false, true, true, true, false, true, true, false], [false, true, true, false, true, true, true, false, true, true, false], [true, true, true, false, true, true, true, false, true, true, false], [false, false, false, true, true, true, true, false, true, true, false], [true, false, false, true, true, true, true, false, true, true, false], [false, true, false, true, true, true, true, false, true, true, false], [true, true, false, true, true, true, true, false, true, true, false], [false, false, true, true, true, true, true, false, true, true, false], [true, false, true, true, true, true, true, false, true, true, false], [false, true, true, true, true, true, true, false, true, true, false], [true, true, true, true, true, true, true, false, true, true, false], [false, false, false, false, false, false, false, true, true, true, false], [true, false, false, false, false, false, false, true, true, true, false], [false, true, false, false, false, false, false, true, true, true, false], [true, true, false, false, false, false, false, true, true, true, false], [false, false, true, false, false, false, false, true, true, true, false], [true, false, true, false, false, false, false, true, true, true, false], [false, true, true, false, false, false, false, true, true, true, false], [true, true, true, false, false, false, false, true, true, true, false], [false, false, false, true, false, false, false, true, true, true, false], [true, false, false, true, false, false, false, true, true, true, false], [false, true, false, true, false, false, false, true, true, true, false], [true, true, false, true, false, false, false, true, true, true, false], [false, false, true, true, false, false, false, true, true, true, false], [true, false, true, true, false, false, false, true, true, true, false], [false, true, true, true, false, false, false, true, true, true, false], [true, true, true, true, false, false, false, true, true, true, false], [false, false, false, false, true, false, false, true, true, true, false], [true, false, false, false, true, false, false, true, true, true, false], [false, true, false, false, true, false, false, true, true, true, false], [true, true, false, false, true, false, false, true, true, true, false], [false, false, true, false, true, false, false, true, true, true, false], [true, false, true, false, true, false, false, true, true, true, false], [false, true, true, false, true, false, false, true, true, true, false], [true, true, true, false, true, false, false, true, true, true, false], [false, false, false, true, true, false, false, true, true, true, false], [true, false, false, true, true, false, false, true, true, true, false], [false, true, false, true, true, false, false, true, true, true, false], [true, true, false, true, true, false, false, true, true, true, false], [false, false, true, true, true, false, false, true, true, true, false], [true, false, true, true, true, false, false, true, true, true, false], [false, true, true, true, true, false, false, true, true, true, false], [true, true, true, true, true, false, false, true, true, true, false], [false, false, false, false, false, true, false, true, true, true, false], [true, false, false, false, false, true, false, true, true, true, false], [false, true, false, false, false, true, false, true, true, true, false], [true, true, false, false, false, true, false, true, true, true, false], [false, false, true, false, false, true, false, true, true, true, false], [true, false, true, false, false, true, false, true, true, true, false], [false, true, true, false, false, true, false, true, true, true, false], [true, true, true, false, false, true, false, true, true, true, false], [false, false, false, true, false, true, false, true, true, true, false], [true, false, false, true, false, true, false, true, true, true, false], [false, true, false, true, false, true, false, true, true, true, false], [true, true, false, true, false, true, false, true, true, true, false], [false, false, true, true, false, true, false, true, true, true, false], [true, false, true, true, false, true, false, true, true, true, false], [false, true, true, true, false, true, false, true, true, true, false], [true, true, true, true, false, true, false, true, true, true, false], [false, false, false, false, true, true, false, true, true, true, false], [true, false, false, false, true, true, false, true, true, true, false], [false, true, false, false, true, true, false, true, true, true, false], [true, true, false, false, true, true, false, true, true, true, false], [false, false, true, false, true, true, false, true, true, true, false], [true, false, true, false, true, true, false, true, true, true, false], [false, true, true, false, true, true, false, true, true, true, false], [true, true, true, false, true, true, false, true, true, true, false], [false, false, false, true, true, true, false, true, true, true, false], [true, false, false, true, true, true, false, true, true, true, false], [false, true, false, true, true, true, false, true, true, true, false], [true, true, false, true, true, true, false, true, true, true, false], [false, false, true, true, true, true, false, true, true, true, false], [true, false, true, true, true, true, false, true, true, true, false], [false, true, true, true, true, true, false, true, true, true, false], [true, true, true, true, true, true, false, true, true, true, false], [false, false, false, false, false, false, true, true, true, true, false], [true, false, false, false, false, false, true, true, true, true, false], [false, true, false, false, false, false, true, true, true, true, false], [true, true, false, false, false, false, true, true, true, true, false], [false, false, true, false, false, false, true, true, true, true, false], [true, false, true, false, false, false, true, true, true, true, false], [false, true, true, false, false, false, true, true, true, true, false], [true, true, true, false, false, false, true, true, true, true, false], [false, false, false, true, false, false, true, true, true, true, false], [true, false, false, true, false, false, true, true, true, true, false], [false, true, false, true, false, false, true, true, true, true, false], [true, true, false, true, false, false, true, true, true, true, false], [false, false, true, true, false, false, true, true, true, true, false], [true, false, true, true, false, false, true, true, true, true, false], [false, true, true, true, false, false, true, true, true, true, false], [true, true, true, true, false, false, true, true, true, true, false], [false, false, false, false, true, false, true, true, true, true, false], [true, false, false, false, true, false, true, true, true, true, false], [false, true, false, false, true, false, true, true, true, true, false], [true, true, false, false, true, false, true, true, true, true, false], [false, false, true, false, true, false, true, true, true, true, false], [true, false, true, false, true, false, true, true, true, true, false], [false, true, true, false, true, false, true, true, true, true, false], [true, true, true, false, true, false, true, true, true, true, false], [false, false, false, true, true, false, true, true, true, true, false], [true, false, false, true, true, false, true, true, true, true, false], [false, true, false, true, true, false, true, true, true, true, false], [true, true, false, true, true, false, true, true, true, true, false], [false, false, true, true, true, false, true, true, true, true, false], [true, false, true, true, true, false, true, true, true, true, false], [false, true, true, true, true, false, true, true, true, true, false], [true, true, true, true, true, false, true, true, true, true, false], [false, false, false, false, false, true, true, true, true, true, false], [true, false, false, false, false, true, true, true, true, true, false], [false, true, false, false, false, true, true, true, true, true, false], [true, true, false, false, false, true, true, true, true, true, false], [false, false, true, false, false, true, true, true, true, true, false], [true, false, true, false, false, true, true, true, true, true, false], [false, true, true, false, false, true, true, true, true, true, false], [true, true, true, false, false, true, true, true, true, true, false], [false, false, false, true, false, true, true, true, true, true, false], [true, false, false, true, false, true, true, true, true, true, false], [false, true, false, true, false, true, true, true, true, true, false], [true, true, false, true, false, true, true, true, true, true, false], [false, false, true, true, false, true, true, true, true, true, false], [true, false, true, true, false, true, true, true, true, true, false], [false, true, true, true, false, true, true, true, true, true, false], [true, true, true, true, false, true, true, true, true, true, false], [false, false, false, false, true, true, true, true, true, true, false], [true, false, false, false, true, true, true, true, true, true, false], [false, true, false, false, true, true, true, true, true, true, false], [true, true, false, false, true, true, true, true, true, true, false], [false, false, true, false, true, true, true, true, true, true, false], [true, false, true, false, true, true, true, true, true, true, false], [false, true, true, false, true, true, true, true, true, true, false], [true, true, true, false, true, true, true, true, true, true, false], [false, false, false, true, true, true, true, true, true, true, false], [true, false, false, true, true, true, true, true, true, true, false], [false, true, false, true, true, true, true, true, true, true, false], [true, true, false, true, true, true, true, true, true, true, false], [false, false, true, true, true, true, true, true, true, true, false], [true, false, true, true, true, true, true, true, true, true, false], [false, true, true, true, true, true, true, true, true, true, false], [true, true, true, true, true, true, true, true, true, true, false], [false, false, false, false, false, false, false, false, false, false, true], [true, false, false, false, false, false, false, false, false, false, true], [false, true, false, false, false, false, false, false, false, false, true], [true, true, false, false, false, false, false, false, false, false, true], [false, false, true, false, false, false, false, false, false, false, true], [true, false, true, false, false, false, false, false, false, false, true], [false, true, true, false, false, false, false, false, false, false, true], [true, true, true, false, false, false, false, false, false, false, true], [false, false, false, true, false, false, false, false, false, false, true], [true, false, false, true, false, false, false, false, false, false, true], [false, true, false, true, false, false, false, false, false, false, true], [true, true, false, true, false, false, false, false, false, false, true], [false, false, true, true, false, false, false, false, false, false, true], [true, false, true, true, false, false, false, false, false, false, true], [false, true, true, true, false, false, false, false, false, false, true], [true, true, true, true, false, false, false, false, false, false, true], [false, false, false, false, true, false, false, false, false, false, true], [true, false, false, false, true, false, false, false, false, false, true], [false, true, false, false, true, false, false, false, false, false, true], [true, true, false, false, true, false, false, false, false, false, true], [false, false, true, false, true, false, false, false, false, false, true], [true, false, true, false, true, false, false, false, false, false, true], [false, true, true, false, true, false, false, false, false, false, true], [true, true, true, false, true, false, false, false, false, false, true], [false, false, false, true, true, false, false, false, false, false, true], [true, false, false, true, true, false, false, false, false, false, true], [false, true, false, true, true, false, false, false, false, false, true], [true, true, false, true, true, false, false, false, false, false, true], [false, false, true, true, true, false, false, false, false, false, true], [true, false, true, true, true, false, false, false, false, false, true], [false, true, true, true, true, false, false, false, false, false, true], [true, true, true, true, true, false, false, false, false, false, true], [false, false, false, false, false, true, false, false, false, false, true], [true, false, false, false, false, true, false, false, false, false, true], [false, true, false, false, false, true, false, false, false, false, true], [true, true, false, false, false, true, false, false, false, false, true], [false, false, true, false, false, true, false, false, false, false, true], [true, false, true, false, false, true, false, false, false, false, true], [false, true, true, false, false, true, false, false, false, false, true], [true, true, true, false, false, true, false, false, false, false, true], [false, false, false, true, false, true, false, false, false, false, true], [true, false, false, true, false, true, false, false, false, false, true], [false, true, false, true, false, true, false, false, false, false, true], [true, true, false, true, false, true, false, false, false, false, true], [false, false, true, true, false, true, false, false, false, false, true], [true, false, true, true, false, true, false, false, false, false, true], [false, true, true, true, false, true, false, false, false, false, true], [true, true, true, true, false, true, false, false, false, false, true], [false, false, false, false, true, true, false, false, false, false, true], [true, false, false, false, true, true, false, false, false, false, true], [false, true, false, false, true, true, false, false, false, false, true], [true, true, false, false, true, true, false, false, false, false, true], [false, false, true, false, true, true, false, false, false, false, true], [true, false, true, false, true, true, false, false, false, false, true], [false, true, true, false, true, true, false, false, false, false, true], [true, true, true, false, true, true, false, false, false, false, true], [false, false, false, true, true, true, false, false, false, false, true], [true, false, false, true, true, true, false, false, false, false, true], [false, true, false, true, true, true, false, false, false, false, true], [true, true, false, true, true, true, false, false, false, false, true], [false, false, true, true, true, true, false, false, false, false, true], [true, false, true, true, true, true, false, false, false, false, true], [false, true, true, true, true, true, false, false, false, false, true], [true, true, true, true, true, true, false, false, false, false, true], [false, false, false, false, false, false, true, false, false, false, true], [true, false, false, false, false, false, true, false, false, false, true], [false, true, false, false, false, false, true, false, false, false, true], [true, true, false, false, false, false, true, false, false, false, true], [false, false, true, false, false, false, true, false, false, false, true], [true, false, true, false, false, false, true, false, false, false, true], [false, true, true, false, false, false, true, false, false, false, true], [true, true, true, false, false, false, true, false, false, false, true], [false, false, false, true, false, false, true, false, false, false, true], [true, false, false, true, false, false, true, false, false, false, true], [false, true, false, true, false, false, true, false, false, false, true], [true, true, false, true, false, false, true, false, false, false, true], [false, false, true, true, false, false, true, false, false, false, true], [true, false, true, true, false, false, true, false, false, false, true], [false, true, true, true, false, false, true, false, false, false, true], [true, true, true, true, false, false, true, false, false, false, true], [false, false, false, false, true, false, true, false, false, false, true], [true, false, false, false, true, false, true, false, false, false, true], [false, true, false, false, true, false, true, false, false, false, true], [true, true, false, false, true, false, true, false, false, false, true], [false, false, true, false, true, false, true, false, false, false, true], [true, false, true, false, true, false, true, false, false, false, true], [false, true, true, false, true, false, true, false, false, false, true], [true, true, true, false, true, false, true, false, false, false, true], [false, false, false, true, true, false, true, false, false, false, true], [true, false, false, true, true, false, true, false, false, false, true], [false, true, false, true, true, false, true, false, false, false, true], [true, true, false, true, true, false, true, false, false, false, true], [false, false, true, true, true, false, true, false, false, false, true], [true, false, true, true, true, false, true, false, false, false, true], [false, true, true, true, true, false, true, false, false, false, true], [true, true, true, true, true, false, true, false, false, false, true], [false, false, false, false, false, true, true, false, false, false, true], [true, false, false, false, false, true, true, false, false, false, true], [false, true, false, false, false, true, true, false, false, false, true], [true, true, false, false, false, true, true, false, false, false, true], [false, false, true, false, false, true, true, false, false, false, true], [true, false, true, false, false, true, true, false, false, false, true], [false, true, true, false, false, true, true, false, false, false, true], [true, true, true, false, false, true, true, false, false, false, true], [false, false, false, true, false, true, true, false, false, false, true], [true, false, false, true, false, true, true, false, false, false, true], [false, true, false, true, false, true, true, false, false, false, true], [true, true, false, true, false, true, true, false, false, false, true], [false, false, true, true, false, true, true, false, false, false, true], [true, false, true, true, false, true, true, false, false, false, true], [false, true, true, true, false, true, true, false, false, false, true], [true, true, true, true, false, true, true, false, false, false, true], [false, false, false, false, true, true, true, false, false, false, true], [true, false, false, false, true, true, true, false, false, false, true], [false, true, false, false, true, true, true, false, false, false, true], [true, true, false, false, true, true, true, false, false, false, true], [false, false, true, false, true, true, true, false, false, false, true], [true, false, true, false, true, true, true, false, false, false, true], [false, true, true, false, true, true, true, false, false, false, true], [true, true, true, false, true, true, true, false, false, false, true], [false, false, false, true, true, true, true, false, false, false, true], [true, false, false, true, true, true, true, false, false, false, true], [false, true, false, true, true, true, true, false, false, false, true], [true, true, false, true, true, true, true, false, false, false, true], [false, false, true, true, true, true, true, false, false, false, true], [true, false, true, true, true, true, true, false, false, false, true], [false, true, true, true, true, true, true, false, false, false, true], [true, true, true, true, true, true, true, false, false, false, true], [false, false, false, false, false, false, false, true, false, false, true], [true, false, false, false, false, false, false, true, false, false, true], [false, true, false, false, false, false, false, true, false, false, true], [true, true, false, false, false, false, false, true, false, false, true], [false, false, true, false, false, false, false, true, false, false, true], [true, false, true, false, false, false, false, true, false, false, true], [false, true, true, false, false, false, false, true, false, false, true], [true, true, true, false, false, false, false, true, false, false, true], [false, false, false, true, false, false, false, true, false, false, true], [true, false, false, true, false, false, false, true, false, false, true], [false, true, false, true, false, false, false, true, false, false, true], [true, true, false, true, false, false, false, true, false, false, true], [false, false, true, true, false, false, false, true, false, false, true], [true, false, true, true, false, false, false, true, false, false, true], [false, true, true, true, false, false, false, true, false, false, true], [true, true, true, true, false, false, false, true, false, false, true], [false, false, false, false, true, false, false, true, false, false, true], [true, false, false, false, true, false, false, true, false, false, true], [false, true, false, false, true, false, false, true, false, false, true], [true, true, false, false, true, false, false, true, false, false, true], [false, false, true, false, true, false, false, true, false, false, true], [true, false, true, false, true, false, false, true, false, false, true], [false, true, true, false, true, false, false, true, false, false, true], [true, true, true, false, true, false, false, true, false, false, true], [false, false, false, true, true, false, false, true, false, false, true], [true, false, false, true, true, false, false, true, false, false, true], [false, true, false, true, true, false, false, true, false, false, true], [true, true, false, true, true, false, false, true, false, false, true], [false, false, true, true, true, false, false, true, false, false, true], [true, false, true, true, true, false, false, true, false, false, true], [false, true, true, true, true, false, false, true, false, false, true], [true, true, true, true, true, false, false, true, false, false, true], [false, false, false, false, false, true, false, true, false, false, true], [true, false, false, false, false, true, false, true, false, false, true], [false, true, false, false, false, true, false, true, false, false, true], [true, true, false, false, false, true, false, true, false, false, true], [false, false, true, false, false, true, false, true, false, false, true], [true, false, true, false, false, true, false, true, false, false, true], [false, true, true, false, false, true, false, true, false, false, true], [true, true, true, false, false, true, false, true, false, false, true], [false, false, false, true, false, true, false, true, false, false, true], [true, false, false, true, false, true, false, true, false, false, true], [false, true, false, true, false, true, false, true, false, false, true], [true, true, false, true, false, true, false, true, false, false, true], [false, false, true, true, false, true, false, true, false, false, true], [true, false, true, true, false, true, false, true, false, false, true], [false, true, true, true, false, true, false, true, false, false, true], [true, true, true, true, false, true, false, true, false, false, true], [false, false, false, false, true, true, false, true, false, false, true], [true, false, false, false, true, true, false, true, false, false, true], [false, true, false, false, true, true, false, true, false, false, true], [true, true, false, false, true, true, false, true, false, false, true], [false, false, true, false, true, true, false, true, false, false, true], [true, false, true, false, true, true, false, true, false, false, true], [false, true, true, false, true, true, false, true, false, false, true], [true, true, true, false, true, true, false, true, false, false, true], [false, false, false, true, true, true, false, true, false, false, true], [true, false, false, true, true, true, false, true, false, false, true], [false, true, false, true, true, true, false, true, false, false, true], [true, true, false, true, true, true, false, true, false, false, true], [false, false, true, true, true, true, false, true, false, false, true], [true, false, true, true, true, true, false, true, false, false, true], [false, true, true, true, true, true, false, true, false, false, true], [true, true, true, true, true, true, false, true, false, false, true], [false, false, false, false, false, false, true, true, false, false, true], [true, false, false, false, false, false, true, true, false, false, true], [false, true, false, false, false, false, true, true, false, false, true], [true, true, false, false, false, false, true, true, false, false, true], [false, false, true, false, false, false, true, true, false, false, true], [true, false, true, false, false, false, true, true, false, false, true], [false, true, true, false, false, false, true, true, false, false, true], [true, true, true, false, false, false, true, true, false, false, true], [false, false, false, true, false, false, true, true, false, false, true], [true, false, false, true, false, false, true, true, false, false, true], [false, true, false, true, false, false, true, true, false, false, true], [true, true, false, true, false, false, true, true, false, false, true], [false, false, true, true, false, false, true, true, false, false, true], [true, false, true, true, false, false, true, true, false, false, true], [false, true, true, true, false, false, true, true, false, false, true], [true, true, true, true, false, false, true, true, false, false, true], [false, false, false, false, true, false, true, true, false, false, true], [true, false, false, false, true, false, true, true, false, false, true], [false, true, false, false, true, false, true, true, false, false, true], [true, true, false, false, true, false, true, true, false, false, true], [false, false, true, false, true, false, true, true, false, false, true], [true, false, true, false, true, false, true, true, false, false, true], [false, true, true, false, true, false, true, true, false, false, true], [true, true, true, false, true, false, true, true, false, false, true], [false, false, false, true, true, false, true, true, false, false, true], [true, false, false, true, true, false, true, true, false, false, true], [false, true, false, true, true, false, true, true, false, false, true], [true, true, false, true, true, false, true, true, false, false, true], [false, false, true, true, true, false, true, true, false, false, true], [true, false, true, true, true, false, true, true, false, false, true], [false, true, true, true, true, false, true, true, false, false, true], [true, true, true, true, true, false, true, true, false, false, true], [false, false, false, false, false, true, true, true, false, false, true], [true, false, false, false, false, true, true, true, false, false, true], [false, true, false, false, false, true, true, true, false, false, true], [true, true, false, false, false, true, true, true, false, false, true], [false, false, true, false, false, true, true, true, false, false, true], [true, false, true, false, false, true, true, true, false, false, true], [false, true, true, false, false, true, true, true, false, false, true], [true, true, true, false, false, true, true, true, false, false, true], [false, false, false, true, false, true, true, true, false, false, true], [true, false, false, true, false, true, true, true, false, false, true], [false, true, false, true, false, true, true, true, false, false, true], [true, true, false, true, false, true, true, true, false, false, true], [false, false, true, true, false, true, true, true, false, false, true], [true, false, true, true, false, true, true, true, false, false, true], [false, true, true, true, false, true, true, true, false, false, true], [true, true, true, true, false, true, true, true, false, false, true], [false, false, false, false, true, true, true, true, false, false, true], [true, false, false, false, true, true, true, true, false, false, true], [false, true, false, false, true, true, true, true, false, false, true], [true, true, false, false, true, true, true, true, false, false, true], [false, false, true, false, true, true, true, true, false, false, true], [true, false, true, false, true, true, true, true, false, false, true], [false, true, true, false, true, true, true, true, false, false, true], [true, true, true, false, true, true, true, true, false, false, true], [false, false, false, true, true, true, true, true, false, false, true], [true, false, false, true, true, true, true, true, false, false, true], [false, true, false, true, true, true, true, true, false, false, true], [true, true, false, true, true, true, true, true, false, false, true], [false, false, true, true, true, true, true, true, false, false, true], [true, false, true, true, true, true, true, true, false, false, true], [false, true, true, true, true, true, true, true, false, false, true], [true, true, true, true, true, true, true, true, false, false, true], [false, false, false, false, false, false, false, false, true, false, true], [true, false, false, false, false, false, false, false, true, false, true], [false, true, false, false, false, false, false, false, true, false, true], [true, true, false, false, false, false, false, false, true, false, true], [false, false, true, false, false, false, false, false, true, false, true], [true, false, true, false, false, false, false, false, true, false, true], [false, true, true, false, false, false, false, false, true, false, true], [true, true, true, false, false, false, false, false, true, false, true], [false, false, false, true, false, false, false, false, true, false, true], [true, false, false, true, false, false, false, false, true, false, true], [false, true, false, true, false, false, false, false, true, false, true], [true, true, false, true, false, false, false, false, true, false, true], [false, false, true, true, false, false, false, false, true, false, true], [true, false, true, true, false, false, false, false, true, false, true], [false, true, true, true, false, false, false, false, true, false, true], [true, true, true, true, false, false, false, false, true, false, true], [false, false, false, false, true, false, false, false, true, false, true], [true, false, false, false, true, false, false, false, true, false, true], [false, true, false, false, true, false, false, false, true, false, true], [true, true, false, false, true, false, false, false, true, false, true], [false, false, true, false, true, false, false, false, true, false, true], [true, false, true, false, true, false, false, false, true, false, true], [false, true, true, false, true, false, false, false, true, false, true], [true, true, true, false, true, false, false, false, true, false, true], [false, false, false, true, true, false, false, false, true, false, true], [true, false, false, true, true, false, false, false, true, false, true], [false, true, false, true, true, false, false, false, true, false, true], [true, true, false, true, true, false, false, false, true, false, true], [false, false, true, true, true, false, false, false, true, false, true], [true, false, true, true, true, false, false, false, true, false, true], [false, true, true, true, true, false, false, false, true, false, true], [true, true, true, true, true, false, false, false, true, false, true], [false, false, false, false, false, true, false, false, true, false, true], [true, false, false, false, false, true, false, false, true, false, true], [false, true, false, false, false, true, false, false, true, false, true], [true, true, false, false, false, true, false, false, true, false, true], [false, false, true, false, false, true, false, false, true, false, true], [true, false, true, false, false, true, false, false, true, false, true], [false, true, true, false, false, true, false, false, true, false, true], [true, true, true, false, false, true, false, false, true, false, true], [false, false, false, true, false, true, false, false, true, false, true], [true, false, false, true, false, true, false, false, true, false, true], [false, true, false, true, false, true, false, false, true, false, true], [true, true, false, true, false, true, false, false, true, false, true], [false, false, true, true, false, true, false, false, true, false, true], [true, false, true, true, false, true, false, false, true, false, true], [false, true, true, true, false, true, false, false, true, false, true], [true, true, true, true, false, true, false, false, true, false, true], [false, false, false, false, true, true, false, false, true, false, true], [true, false, false, false, true, true, false, false, true, false, true], [false, true, false, false, true, true, false, false, true, false, true], [true, true, false, false, true, true, false, false, true, false, true], [false, false, true, false, true, true, false, false, true, false, true], [true, false, true, false, true, true, false, false, true, false, true], [false, true, true, false, true, true, false, false, true, false, true], [true, true, true, false, true, true, false, false, true, false, true], [false, false, false, true, true, true, false, false, true, false, true], [true, false, false, true, true, true, false, false, true, false, true], [false, true, false, true, true, true, false, false, true, false, true], [true, true, false, true, true, true, false, false, true, false, true], [false, false, true, true, true, true, false, false, true, false, true], [true, false, true, true, true, true, false, false, true, false, true], [false, true, true, true, true, true, false, false, true, false, true], [true, true, true, true, true, true, false, false, true, false, true], [false, false, false, false, false, false, true, false, true, false, true], [true, false, false, false, false, false, true, false, true, false, true], [false, true, false, false, false, false, true, false, true, false, true], [true, true, false, false, false, false, true, false, true, false, true], [false, false, true, false, false, false, true, false, true, false, true], [true, false, true, false, false, false, true, false, true, false, true], [false, true, true, false, false, false, true, false, true, false, true], [true, true, true, false, false, false, true, false, true, false, true], [false, false, false, true, false, false, true, false, true, false, true], [true, false, false, true, false, false, true, false, true, false, true], [false, true, false, true, false, false, true, false, true, false, true], [true, true, false, true, false, false, true, false, true, false, true], [false, false, true, true, false, false, true, false, true, false, true], [true, false, true, true, false, false, true, false, true, false, true], [false, true, true, true, false, false, true, false, true, false, true], [true, true, true, true, false, false, true, false, true, false, true], [false, false, false, false, true, false, true, false, true, false, true], [true, false, false, false, true, false, true, false, true, false, true], [false, true, false, false, true, false, true, false, true, false, true], [true, true, false, false, true, false, true, false, true, false, true], [false, false, true, false, true, false, true, false, true, false, true], [true, false, true, false, true, false, true, false, true, false, true], [false, true, true, false, true, false, true, false, true, false, true], [true, true, true, false, true, false, true, false, true, false, true], [false, false, false, true, true, false, true, false, true, false, true], [true, false, false, true, true, false, true, false, true, false, true], [false, true, false, true, true, false, true, false, true, false, true], [true, true, false, true, true, false, true, false, true, false, true], [false, false, true, true, true, false, true, false, true, false, true], [true, false, true, true, true, false, true, false, true, false, true], [false, true, true, true, true, false, true, false, true, false, true], [true, true, true, true, true, false, true, false, true, false, true], [false, false, false, false, false, true, true, false, true, false, true], [true, false, false, false, false, true, true, false, true, false, true], [false, true, false, false, false, true, true, false, true, false, true], [true, true, false, false, false, true, true, false, true, false, true], [false, false, true, false, false, true, true, false, true, false, true], [true, false, true, false, false, true, true, false, true, false, true], [false, true, true, false, false, true, true, false, true, false, true], [true, true, true, false, false, true, true, false, true, false, true], [false, false, false, true, false, true, true, false, true, false, true], [true, false, false, true, false, true, true, false, true, false, true], [false, true, false, true, false, true, true, false, true, false, true], [true, true, false, true, false, true, true, false, true, false, true], [false, false, true, true, false, true, true, false, true, false, true], [true, false, true, true, false, true, true, false, true, false, true], [false, true, true, true, false, true, true, false, true, false, true], [true, true, true, true, false, true, true, false, true, false, true], [false, false, false, false, true, true, true, false, true, false, true], [true, false, false, false, true, true, true, false, true, false, true], [false, true, false, false, true, true, true, false, true, false, true], [true, true, false, false, true, true, true, false, true, false, true], [false, false, true, false, true, true, true, false, true, false, true], [true, false, true, false, true, true, true, false, true, false, true], [false, true, true, false, true, true, true, false, true, false, true], [true, true, true, false, true, true, true, false, true, false, true], [false, false, false, true, true, true, true, false, true, false, true], [true, false, false, true, true, true, true, false, true, false, true], [false, true, false, true, true, true, true, false, true, false, true], [true, true, false, true, true, true, true, false, true, false, true], [false, false, true, true, true, true, true, false, true, false, true], [true, false, true, true, true, true, true, false, true, false, true], [false, true, true, true, true, true, true, false, true, false, true], [true, true, true, true, true, true, true, false, true, false, true], [false, false, false, false, false, false, false, true, true, false, true], [true, false, false, false, false, false, false, true, true, false, true], [false, true, false, false, false, false, false, true, true, false, true], [true, true, false, false, false, false, false, true, true, false, true], [false, false, true, false, false, false, false, true, true, false, true], [true, false, true, false, false, false, false, true, true, false, true], [false, true, true, false, false, false, false, true, true, false, true], [true, true, true, false, false, false, false, true, true, false, true], [false, false, false, true, false, false, false, true, true, false, true], [true, false, false, true, false, false, false, true, true, false, true], [false, true, false, true, false, false, false, true, true, false, true], [true, true, false, true, false, false, false, true, true, false, true], [false, false, true, true, false, false, false, true, true, false, true], [true, false, true, true, false, false, false, true, true, false, true], [false, true, true, true, false, false, false, true, true, false, true], [true, true, true, true, false, false, false, true, true, false, true], [false, false, false, false, true, false, false, true, true, false, true], [true, false, false, false, true, false, false, true, true, false, true], [false, true, false, false, true, false, false, true, true, false, true], [true, true, false, false, true, false, false, true, true, false, true], [false, false, true, false, true, false, false, true, true, false, true], [true, false, true, false, true, false, false, true, true, false, true], [false, true, true, false, true, false, false, true, true, false, true], [true, true, true, false, true, false, false, true, true, false, true], [false, false, false, true, true, false, false, true, true, false, true], [true, false, false, true, true, false, false, true, true, false, true], [false, true, false, true, true, false, false, true, true, false, true], [true, true, false, true, true, false, false, true, true, false, true], [false, false, true, true, true, false, false, true, true, false, true], [true, false, true, true, true, false, false, true, true, false, true], [false, true, true, true, true, false, false, true, true, false, true], [true, true, true, true, true, false, false, true, true, false, true], [false, false, false, false, false, true, false, true, true, false, true], [true, false, false, false, false, true, false, true, true, false, true], [false, true, false, false, false, true, false, true, true, false, true], [true, true, false, false, false, true, false, true, true, false, true], [false, false, true, false, false, true, false, true, true, false, true], [true, false, true, false, false, true, false, true, true, false, true], [false, true, true, false, false, true, false, true, true, false, true], [true, true, true, false, false, true, false, true, true, false, true], [false, false, false, true, false, true, false, true, true, false, true], [true, false, false, true, false, true, false, true, true, false, true], [false, true, false, true, false, true, false, true, true, false, true], [true, true, false, true, false, true, false, true, true, false, true], [false, false, true, true, false, true, false, true, true, false, true], [true, false, true, true, false, true, false, true, true, false, true], [false, true, true, true, false, true, false, true, true, false, true], [true, true, true, true, false, true, false, true, true, false, true], [false, false, false, false, true, true, false, true, true, false, true], [true, false, false, false, true, true, false, true, true, false, true], [false, true, false, false, true, true, false, true, true, false, true], [true, true, false, false, true, true, false, true, true, false, true], [false, false, true, false, true, true, false, true, true, false, true], [true, false, true, false, true, true, false, true, true, false, true], [false, true, true, false, true, true, false, true, true, false, true], [true, true, true, false, true, true, false, true, true, false, true], [false, false, false, true, true, true, false, true, true, false, true], [true, false, false, true, true, true, false, true, true, false, true], [false, true, false, true, true, true, false, true, true, false, true], [true, true, false, true, true, true, false, true, true, false, true], [false, false, true, true, true, true, false, true, true, false, true], [true, false, true, true, true, true, false, true, true, false, true], [false, true, true, true, true, true, false, true, true, false, true], [true, true, true, true, true, true, false, true, true, false, true], [false, false, false, false, false, false, true, true, true, false, true], [true, false, false, false, false, false, true, true, true, false, true], [false, true, false, false, false, false, true, true, true, false, true], [true, true, false, false, false, false, true, true, true, false, true], [false, false, true, false, false, false, true, true, true, false, true], [true, false, true, false, false, false, true, true, true, false, true], [false, true, true, false, false, false, true, true, true, false, true], [true, true, true, false, false, false, true, true, true, false, true], [false, false, false, true, false, false, true, true, true, false, true], [true, false, false, true, false, false, true, true, true, false, true], [false, true, false, true, false, false, true, true, true, false, true], [true, true, false, true, false, false, true, true, true, false, true], [false, false, true, true, false, false, true, true, true, false, true], [true, false, true, true, false, false, true, true, true, false, true], [false, true, true, true, false, false, true, true, true, false, true], [true, true, true, true, false, false, true, true, true, false, true], [false, false, false, false, true, false, true, true, true, false, true], [true, false, false, false, true, false, true, true, true, false, true], [false, true, false, false, true, false, true, true, true, false, true], [true, true, false, false, true, false, true, true, true, false, true], [false, false, true, false, true, false, true, true, true, false, true], [true, false, true, false, true, false, true, true, true, false, true], [false, true, true, false, true, false, true, true, true, false, true], [true, true, true, false, true, false, true, true, true, false, true], [false, false, false, true, true, false, true, true, true, false, true], [true, false, false, true, true, false, true, true, true, false, true], [false, true, false, true, true, false, true, true, true, false, true], [true, true, false, true, true, false, true, true, true, false, true], [false, false, true, true, true, false, true, true, true, false, true], [true, false, true, true, true, false, true, true, true, false, true], [false, true, true, true, true, false, true, true, true, false, true], [true, true, true, true, true, false, true, true, true, false, true], [false, false, false, false, false, true, true, true, true, false, true], [true, false, false, false, false, true, true, true, true, false, true], [false, true, false, false, false, true, true, true, true, false, true], [true, true, false, false, false, true, true, true, true, false, true], [false, false, true, false, false, true, true, true, true, false, true], [true, false, true, false, false, true, true, true, true, false, true], [false, true, true, false, false, true, true, true, true, false, true], [true, true, true, false, false, true, true, true, true, false, true], [false, false, false, true, false, true, true, true, true, false, true], [true, false, false, true, false, true, true, true, true, false, true], [false, true, false, true, false, true, true, true, true, false, true], [true, true, false, true, false, true, true, true, true, false, true], [false, false, true, true, false, true, true, true, true, false, true], [true, false, true, true, false, true, true, true, true, false, true], [false, true, true, true, false, true, true, true, true, false, true], [true, true, true, true, false, true, true, true, true, false, true], [false, false, false, false, true, true, true, true, true, false, true], [true, false, false, false, true, true, true, true, true, false, true], [false, true, false, false, true, true, true, true, true, false, true], [true, true, false, false, true, true, true, true, true, false, true], [false, false, true, false, true, true, true, true, true, false, true], [true, false, true, false, true, true, true, true, true, false, true], [false, true, true, false, true, true, true, true, true, false, true], [true, true, true, false, true, true, true, true, true, false, true], [false, false, false, true, true, true, true, true, true, false, true], [true, false, false, true, true, true, true, true, true, false, true], [false, true, false, true, true, true, true, true, true, false, true], [true, true, false, true, true, true, true, true, true, false, true], [false, false, true, true, true, true, true, true, true, false, true], [true, false, true, true, true, true, true, true, true, false, true], [false, true, true, true, true, true, true, true, true, false, true], [true, true, true, true, true, true, true, true, true, false, true], [false, false, false, false, false, false, false, false, false, true, true], [true, false, false, false, false, false, false, false, false, true, true], [false, true, false, false, false, false, false, false, false, true, true], [true, true, false, false, false, false, false, false, false, true, true], [false, false, true, false, false, false, false, false, false, true, true], [true, false, true, false, false, false, false, false, false, true, true], [false, true, true, false, false, false, false, false, false, true, true], [true, true, true, false, false, false, false, false, false, true, true], [false, false, false, true, false, false, false, false, false, true, true], [true, false, false, true, false, false, false, false, false, true, true], [false, true, false, true, false, false, false, false, false, true, true], [true, true, false, true, false, false, false, false, false, true, true], [false, false, true, true, false, false, false, false, false, true, true], [true, false, true, true, false, false, false, false, false, true, true], [false, true, true, true, false, false, false, false, false, true, true], [true, true, true, true, false, false, false, false, false, true, true], [false, false, false, false, true, false, false, false, false, true, true], [true, false, false, false, true, false, false, false, false, true, true], [false, true, false, false, true, false, false, false, false, true, true], [true, true, false, false, true, false, false, false, false, true, true], [false, false, true, false, true, false, false, false, false, true, true], [true, false, true, false, true, false, false, false, false, true, true], [false, true, true, false, true, false, false, false, false, true, true], [true, true, true, false, true, false, false, false, false, true, true], [false, false, false, true, true, false, false, false, false, true, true], [true, false, false, true, true, false, false, false, false, true, true], [false, true, false, true, true, false, false, false, false, true, true], [true, true, false, true, true, false, false, false, false, true, true], [false, false, true, true, true, false, false, false, false, true, true], [true, false, true, true, true, false, false, false, false, true, true], [false, true, true, true, true, false, false, false, false, true, true], [true, true, true, true, true, false, false, false, false, true, true], [false, false, false, false, false, true, false, false, false, true, true], [true, false, false, false, false, true, false, false, false, true, true], [false, true, false, false, false, true, false, false, false, true, true], [true, true, false, false, false, true, false, false, false, true, true], [false, false, true, false, false, true, false, false, false, true, true], [true, false, true, false, false, true, false, false, false, true, true], [false, true, true, false, false, true, false, false, false, true, true], [true, true, true, false, false, true, false, false, false, true, true], [false, false, false, true, false, true, false, false, false, true, true], [true, false, false, true, false, true, false, false, false, true, true], [false, true, false, true, false, true, false, false, false, true, true], [true, true, false, true, false, true, false, false, false, true, true], [false, false, true, true, false, true, false, false, false, true, true], [true, false, true, true, false, true, false, false, false, true, true], [false, true, true, true, false, true, false, false, false, true, true], [true, true, true, true, false, true, false, false, false, true, true], [false, false, false, false, true, true, false, false, false, true, true], [true, false, false, false, true, true, false, false, false, true, true], [false, true, false, false, true, true, false, false, false, true, true], [true, true, false, false, true, true, false, false, false, true, true], [false, false, true, false, true, true, false, false, false, true, true], [true, false, true, false, true, true, false, false, false, true, true], [false, true, true, false, true, true, false, false, false, true, true], [true, true, true, false, true, true, false, false, false, true, true], [false, false, false, true, true, true, false, false, false, true, true], [true, false, false, true, true, true, false, false, false, true, true], [false, true, false, true, true, true, false, false, false, true, true], [true, true, false, true, true, true, false, false, false, true, true], [false, false, true, true, true, true, false, false, false, true, true], [true, false, true, true, true, true, false, false, false, true, true], [false, true, true, true, true, true, false, false, false, true, true], [true, true, true, true, true, true, false, false, false, true, true], [false, false, false, false, false, false, true, false, false, true, true], [true, false, false, false, false, false, true, false, false, true, true], [false, true, false, false, false, false, true, false, false, true, true], [true, true, false, false, false, false, true, false, false, true, true], [false, false, true, false, false, false, true, false, false, true, true], [true, false, true, false, false, false, true, false, false, true, true], [false, true, true, false, false, false, true, false, false, true, true], [true, true, true, false, false, false, true, false, false, true, true], [false, false, false, true, false, false, true, false, false, true, true], [true, false, false, true, false, false, true, false, false, true, true], [false, true, false, true, false, false, true, false, false, true, true], [true, true, false, true, false, false, true, false, false, true, true], [false, false, true, true, false, false, true, false, false, true, true], [true, false, true, true, false, false, true, false, false, true, true], [false, true, true, true, false, false, true, false, false, true, true], [true, true, true, true, false, false, true, false, false, true, true], [false, false, false, false, true, false, true, false, false, true, true], [true, false, false, false, true, false, true, false, false, true, true], [false, true, false, false, true, false, true, false, false, true, true], [true, true, false, false, true, false, true, false, false, true, true], [false, false, true, false, true, false, true, false, false, true, true], [true, false, true, false, true, false, true, false, false, true, true], [false, true, true, false, true, false, true, false, false, true, true], [true, true, true, false, true, false, true, false, false, true, true], [false, false, false, true, true, false, true, false, false, true, true], [true, false, false, true, true, false, true, false, false, true, true], [false, true, false, true, true, false, true, false, false, true, true], [true, true, false, true, true, false, true, false, false, true, true], [false, false, true, true, true, false, true, false, false, true, true], [true, false, true, true, true, false, true, false, false, true, true], [false, true, true, true, true, false, true, false, false, true, true], [true, true, true, true, true, false, true, false, false, true, true], [false, false, false, false, false, true, true, false, false, true, true], [true, false, false, false, false, true, true, false, false, true, true], [false, true, false, false, false, true, true, false, false, true, true], [true, true, false, false, false, true, true, false, false, true, true], [false, false, true, false, false, true, true, false, false, true, true], [true, false, true, false, false, true, true, false, false, true, true], [false, true, true, false, false, true, true, false, false, true, true], [true, true, true, false, false, true, true, false, false, true, true], [false, false, false, true, false, true, true, false, false, true, true], [true, false, false, true, false, true, true, false, false, true, true], [false, true, false, true, false, true, true, false, false, true, true], [true, true, false, true, false, true, true, false, false, true, true], [false, false, true, true, false, true, true, false, false, true, true], [true, false, true, true, false, true, true, false, false, true, true], [false, true, true, true, false, true, true, false, false, true, true], [true, true, true, true, false, true, true, false, false, true, true], [false, false, false, false, true, true, true, false, false, true, true], [true, false, false, false, true, true, true, false, false, true, true], [false, true, false, false, true, true, true, false, false, true, true], [true, true, false, false, true, true, true, false, false, true, true], [false, false, true, false, true, true, true, false, false, true, true], [true, false, true, false, true, true, true, false, false, true, true], [false, true, true, false, true, true, true, false, false, true, true], [true, true, true, false, true, true, true, false, false, true, true], [false, false, false, true, true, true, true, false, false, true, true], [true, false, false, true, true, true, true, false, false, true, true], [false, true, false, true, true, true, true, false, false, true, true], [true, true, false, true, true, true, true, false, false, true, true], [false, false, true, true, true, true, true, false, false, true, true], [true, false, true, true, true, true, true, false, false, true, true], [false, true, true, true, true, true, true, false, false, true, true], [true, true, true, true, true, true, true, false, false, true, true], [false, false, false, false, false, false, false, true, false, true, true], [true, false, false, false, false, false, false, true, false, true, true], [false, true, false, false, false, false, false, true, false, true, true], [true, true, false, false, false, false, false, true, false, true, true], [false, false, true, false, false, false, false, true, false, true, true], [true, false, true, false, false, false, false, true, false, true, true], [false, true, true, false, false, false, false, true, false, true, true], [true, true, true, false, false, false, false, true, false, true, true], [false, false, false, true, false, false, false, true, false, true, true], [true, false, false, true, false, false, false, true, false, true, true], [false, true, false, true, false, false, false, true, false, true, true], [true, true, false, true, false, false, false, true, false, true, true], [false, false, true, true, false, false, false, true, false, true, true], [true, false, true, true, false, false, false, true, false, true, true], [false, true, true, true, false, false, false, true, false, true, true], [true, true, true, true, false, false, false, true, false, true, true], [false, false, false, false, true, false, false, true, false, true, true], [true, false, false, false, true, false, false, true, false, true, true], [false, true, false, false, true, false, false, true, false, true, true], [true, true, false, false, true, false, false, true, false, true, true], [false, false, true, false, true, false, false, true, false, true, true], [true, false, true, false, true, false, false, true, false, true, true], [false, true, true, false, true, false, false, true, false, true, true], [true, true, true, false, true, false, false, true, false, true, true], [false, false, false, true, true, false, false, true, false, true, true], [true, false, false, true, true, false, false, true, false, true, true], [false, true, false, true, true, false, false, true, false, true, true], [true, true, false, true, true, false, false, true, false, true, true], [false, false, true, true, true, false, false, true, false, true, true], [true, false, true, true, true, false, false, true, false, true, true], [false, true, true, true, true, false, false, true, false, true, true], [true, true, true, true, true, false, false, true, false, true, true], [false, false, false, false, false, true, false, true, false, true, true], [true, false, false, false, false, true, false, true, false, true, true], [false, true, false, false, false, true, false, true, false, true, true], [true, true, false, false, false, true, false, true, false, true, true], [false, false, true, false, false, true, false, true, false, true, true], [true, false, true, false, false, true, false, true, false, true, true], [false, true, true, false, false, true, false, true, false, true, true], [true, true, true, false, false, true, false, true, false, true, true], [false, false, false, true, false, true, false, true, false, true, true], [true, false, false, true, false, true, false, true, false, true, true], [false, true, false, true, false, true, false, true, false, true, true], [true, true, false, true, false, true, false, true, false, true, true], [false, false, true, true, false, true, false, true, false, true, true], [true, false, true, true, false, true, false, true, false, true, true], [false, true, true, true, false, true, false, true, false, true, true], [true, true, true, true, false, true, false, true, false, true, true], [false, false, false, false, true, true, false, true, false, true, true], [true, false, false, false, true, true, false, true, false, true, true], [false, true, false, false, true, true, false, true, false, true, true], [true, true, false, false, true, true, false, true, false, true, true], [false, false, true, false, true, true, false, true, false, true, true], [true, false, true, false, true, true, false, true, false, true, true], [false, true, true, false, true, true, false, true, false, true, true], [true, true, true, false, true, true, false, true, false, true, true], [false, false, false, true, true, true, false, true, false, true, true], [true, false, false, true, true, true, false, true, false, true, true], [false, true, false, true, true, true, false, true, false, true, true], [true, true, false, true, true, true, false, true, false, true, true], [false, false, true, true, true, true, false, true, false, true, true], [true, false, true, true, true, true, false, true, false, true, true], [false, true, true, true, true, true, false, true, false, true, true], [true, true, true, true, true, true, false, true, false, true, true], [false, false, false, false, false, false, true, true, false, true, true], [true, false, false, false, false, false, true, true, false, true, true], [false, true, false, false, false, false, true, true, false, true, true], [true, true, false, false, false, false, true, true, false, true, true], [false, false, true, false, false, false, true, true, false, true, true], [true, false, true, false, false, false, true, true, false, true, true], [false, true, true, false, false, false, true, true, false, true, true], [true, true, true, false, false, false, true, true, false, true, true], [false, false, false, true, false, false, true, true, false, true, true], [true, false, false, true, false, false, true, true, false, true, true], [false, true, false, true, false, false, true, true, false, true, true], [true, true, false, true, false, false, true, true, false, true, true], [false, false, true, true, false, false, true, true, false, true, true], [true, false, true, true, false, false, true, true, false, true, true], [false, true, true, true, false, false, true, true, false, true, true], [true, true, true, true, false, false, true, true, false, true, true], [false, false, false, false, true, false, true, true, false, true, true], [true, false, false, false, true, false, true, true, false, true, true], [false, true, false, false, true, false, true, true, false, true, true], [true, true, false, false, true, false, true, true, false, true, true], [false, false, true, false, true, false, true, true, false, true, true], [true, false, true, false, true, false, true, true, false, true, true], [false, true, true, false, true, false, true, true, false, true, true], [true, true, true, false, true, false, true, true, false, true, true], [false, false, false, true, true, false, true, true, false, true, true], [true, false, false, true, true, false, true, true, false, true, true], [false, true, false, true, true, false, true, true, false, true, true], [true, true, false, true, true, false, true, true, false, true, true], [false, false, true, true, true, false, true, true, false, true, true], [true, false, true, true, true, false, true, true, false, true, true], [false, true, true, true, true, false, true, true, false, true, true], [true, true, true, true, true, false, true, true, false, true, true], [false, false, false, false, false, true, true, true, false, true, true], [true, false, false, false, false, true, true, true, false, true, true], [false, true, false, false, false, true, true, true, false, true, true], [true, true, false, false, false, true, true, true, false, true, true], [false, false, true, false, false, true, true, true, false, true, true], [true, false, true, false, false, true, true, true, false, true, true], [false, true, true, false, false, true, true, true, false, true, true], [true, true, true, false, false, true, true, true, false, true, true], [false, false, false, true, false, true, true, true, false, true, true], [true, false, false, true, false, true, true, true, false, true, true], [false, true, false, true, false, true, true, true, false, true, true], [true, true, false, true, false, true, true, true, false, true, true], [false, false, true, true, false, true, true, true, false, true, true], [true, false, true, true, false, true, true, true, false, true, true], [false, true, true, true, false, true, true, true, false, true, true], [true, true, true, true, false, true, true, true, false, true, true], [false, false, false, false, true, true, true, true, false, true, true], [true, false, false, false, true, true, true, true, false, true, true], [false, true, false, false, true, true, true, true, false, true, true], [true, true, false, false, true, true, true, true, false, true, true], [false, false, true, false, true, true, true, true, false, true, true], [true, false, true, false, true, true, true, true, false, true, true], [false, true, true, false, true, true, true, true, false, true, true], [true, true, true, false, true, true, true, true, false, true, true], [false, false, false, true, true, true, true, true, false, true, true], [true, false, false, true, true, true, true, true, false, true, true], [false, true, false, true, true, true, true, true, false, true, true], [true, true, false, true, true, true, true, true, false, true, true], [false, false, true, true, true, true, true, true, false, true, true], [true, false, true, true, true, true, true, true, false, true, true], [false, true, true, true, true, true, true, true, false, true, true], [true, true, true, true, true, true, true, true, false, true, true], [false, false, false, false, false, false, false, false, true, true, true], [true, false, false, false, false, false, false, false, true, true, true], [false, true, false, false, false, false, false, false, true, true, true], [true, true, false, false, false, false, false, false, true, true, true], [false, false, true, false, false, false, false, false, true, true, true], [true, false, true, false, false, false, false, false, true, true, true], [false, true, true, false, false, false, false, false, true, true, true], [true, true, true, false, false, false, false, false, true, true, true], [false, false, false, true, false, false, false, false, true, true, true], [true, false, false, true, false, false, false, false, true, true, true], [false, true, false, true, false, false, false, false, true, true, true], [true, true, false, true, false, false, false, false, true, true, true], [false, false, true, true, false, false, false, false, true, true, true], [true, false, true, true, false, false, false, false, true, true, true], [false, true, true, true, false, false, false, false, true, true, true], [true, true, true, true, false, false, false, false, true, true, true], [false, false, false, false, true, false, false, false, true, true, true], [true, false, false, false, true, false, false, false, true, true, true], [false, true, false, false, true, false, false, false, true, true, true], [true, true, false, false, true, false, false, false, true, true, true], [false, false, true, false, true, false, false, false, true, true, true], [true, false, true, false, true, false, false, false, true, true, true], [false, true, true, false, true, false, false, false, true, true, true], [true, true, true, false, true, false, false, false, true, true, true], [false, false, false, true, true, false, false, false, true, true, true], [true, false, false, true, true, false, false, false, true, true, true], [false, true, false, true, true, false, false, false, true, true, true], [true, true, false, true, true, false, false, false, true, true, true], [false, false, true, true, true, false, false, false, true, true, true], [true, false, true, true, true, false, false, false, true, true, true], [false, true, true, true, true, false, false, false, true, true, true], [true, true, true, true, true, false, false, false, true, true, true], [false, false, false, false, false, true, false, false, true, true, true], [true, false, false, false, false, true, false, false, true, true, true], [false, true, false, false, false, true, false, false, true, true, true], [true, true, false, false, false, true, false, false, true, true, true], [false, false, true, false, false, true, false, false, true, true, true], [true, false, true, false, false, true, false, false, true, true, true], [false, true, true, false, false, true, false, false, true, true, true], [true, true, true, false, false, true, false, false, true, true, true], [false, false, false, true, false, true, false, false, true, true, true], [true, false, false, true, false, true, false, false, true, true, true], [false, true, false, true, false, true, false, false, true, true, true], [true, true, false, true, false, true, false, false, true, true, true], [false, false, true, true, false, true, false, false, true, true, true], [true, false, true, true, false, true, false, false, true, true, true], [false, true, true, true, false, true, false, false, true, true, true], [true, true, true, true, false, true, false, false, true, true, true], [false, false, false, false, true, true, false, false, true, true, true], [true, false, false, false, true, true, false, false, true, true, true], [false, true, false, false, true, true, false, false, true, true, true], [true, true, false, false, true, true, false, false, true, true, true], [false, false, true, false, true, true, false, false, true, true, true], [true, false, true, false, true, true, false, false, true, true, true], [false, true, true, false, true, true, false, false, true, true, true], [true, true, true, false, true, true, false, false, true, true, true], [false, false, false, true, true, true, false, false, true, true, true], [true, false, false, true, true, true, false, false, true, true, true], [false, true, false, true, true, true, false, false, true, true, true], [true, true, false, true, true, true, false, false, true, true, true], [false, false, true, true, true, true, false, false, true, true, true], [true, false, true, true, true, true, false, false, true, true, true], [false, true, true, true, true, true, false, false, true, true, true], [true, true, true, true, true, true, false, false, true, true, true], [false, false, false, false, false, false, true, false, true, true, true], [true, false, false, false, false, false, true, false, true, true, true], [false, true, false, false, false, false, true, false, true, true, true], [true, true, false, false, false, false, true, false, true, true, true], [false, false, true, false, false, false, true, false, true, true, true], [true, false, true, false, false, false, true, false, true, true, true], [false, true, true, false, false, false, true, false, true, true, true], [true, true, true, false, false, false, true, false, true, true, true], [false, false, false, true, false, false, true, false, true, true, true], [true, false, false, true, false, false, true, false, true, true, true], [false, true, false, true, false, false, true, false, true, true, true], [true, true, false, true, false, false, true, false, true, true, true], [false, false, true, true, false, false, true, false, true, true, true], [true, false, true, true, false, false, true, false, true, true, true], [false, true, true, true, false, false, true, false, true, true, true], [true, true, true, true, false, false, true, false, true, true, true], [false, false, false, false, true, false, true, false, true, true, true], [true, false, false, false, true, false, true, false, true, true, true], [false, true, false, false, true, false, true, false, true, true, true], [true, true, false, false, true, false, true, false, true, true, true], [false, false, true, false, true, false, true, false, true, true, true], [true, false, true, false, true, false, true, false, true, true, true], [false, true, true, false, true, false, true, false, true, true, true], [true, true, true, false, true, false, true, false, true, true, true], [false, false, false, true, true, false, true, false, true, true, true], [true, false, false, true, true, false, true, false, true, true, true], [false, true, false, true, true, false, true, false, true, true, true], [true, true, false, true, true, false, true, false, true, true, true], [false, false, true, true, true, false, true, false, true, true, true], [true, false, true, true, true, false, true, false, true, true, true], [false, true, true, true, true, false, true, false, true, true, true], [true, true, true, true, true, false, true, false, true, true, true], [false, false, false, false, false, true, true, false, true, true, true], [true, false, false, false, false, true, true, false, true, true, true], [false, true, false, false, false, true, true, false, true, true, true], [true, true, false, false, false, true, true, false, true, true, true], [false, false, true, false, false, true, true, false, true, true, true], [true, false, true, false, false, true, true, false, true, true, true], [false, true, true, false, false, true, true, false, true, true, true], [true, true, true, false, false, true, true, false, true, true, true], [false, false, false, true, false, true, true, false, true, true, true], [true, false, false, true, false, true, true, false, true, true, true], [false, true, false, true, false, true, true, false, true, true, true], [true, true, false, true, false, true, true, false, true, true, true], [false, false, true, true, false, true, true, false, true, true, true], [true, false, true, true, false, true, true, false, true, true, true], [false, true, true, true, false, true, true, false, true, true, true], [true, true, true, true, false, true, true, false, true, true, true], [false, false, false, false, true, true, true, false, true, true, true], [true, false, false, false, true, true, true, false, true, true, true], [false, true, false, false, true, true, true, false, true, true, true], [true, true, false, false, true, true, true, false, true, true, true], [false, false, true, false, true, true, true, false, true, true, true], [true, false, true, false, true, true, true, false, true, true, true], [false, true, true, false, true, true, true, false, true, true, true], [true, true, true, false, true, true, true, false, true, true, true], [false, false, false, true, true, true, true, false, true, true, true], [true, false, false, true, true, true, true, false, true, true, true], [false, true, false, true, true, true, true, false, true, true, true], [true, true, false, true, true, true, true, false, true, true, true], [false, false, true, true, true, true, true, false, true, true, true], [true, false, true, true, true, true, true, false, true, true, true], [false, true, true, true, true, true, true, false, true, true, true], [true, true, true, true, true, true, true, false, true, true, true], [false, false, false, false, false, false, false, true, true, true, true], [true, false, false, false, false, false, false, true, true, true, true], [false, true, false, false, false, false, false, true, true, true, true], [true, true, false, false, false, false, false, true, true, true, true], [false, false, true, false, false, false, false, true, true, true, true], [true, false, true, false, false, false, false, true, true, true, true], [false, true, true, false, false, false, false, true, true, true, true], [true, true, true, false, false, false, false, true, true, true, true], [false, false, false, true, false, false, false, true, true, true, true], [true, false, false, true, false, false, false, true, true, true, true], [false, true, false, true, false, false, false, true, true, true, true], [true, true, false, true, false, false, false, true, true, true, true], [false, false, true, true, false, false, false, true, true, true, true], [true, false, true, true, false, false, false, true, true, true, true], [false, true, true, true, false, false, false, true, true, true, true], [true, true, true, true, false, false, false, true, true, true, true], [false, false, false, false, true, false, false, true, true, true, true], [true, false, false, false, true, false, false, true, true, true, true], [false, true, false, false, true, false, false, true, true, true, true], [true, true, false, false, true, false, false, true, true, true, true], [false, false, true, false, true, false, false, true, true, true, true], [true, false, true, false, true, false, false, true, true, true, true], [false, true, true, false, true, false, false, true, true, true, true], [true, true, true, false, true, false, false, true, true, true, true], [false, false, false, true, true, false, false, true, true, true, true], [true, false, false, true, true, false, false, true, true, true, true], [false, true, false, true, true, false, false, true, true, true, true], [true, true, false, true, true, false, false, true, true, true, true], [false, false, true, true, true, false, false, true, true, true, true], [true, false, true, true, true, false, false, true, true, true, true], [false, true, true, true, true, false, false, true, true, true, true], [true, true, true, true, true, false, false, true, true, true, true], [false, false, false, false, false, true, false, true, true, true, true], [true, false, false, false, false, true, false, true, true, true, true], [false, true, false, false, false, true, false, true, true, true, true], [true, true, false, false, false, true, false, true, true, true, true], [false, false, true, false, false, true, false, true, true, true, true], [true, false, true, false, false, true, false, true, true, true, true], [false, true, true, false, false, true, false, true, true, true, true], [true, true, true, false, false, true, false, true, true, true, true], [false, false, false, true, false, true, false, true, true, true, true], [true, false, false, true, false, true, false, true, true, true, true], [false, true, false, true, false, true, false, true, true, true, true], [true, true, false, true, false, true, false, true, true, true, true], [false, false, true, true, false, true, false, true, true, true, true], [true, false, true, true, false, true, false, true, true, true, true], [false, true, true, true, false, true, false, true, true, true, true], [true, true, true, true, false, true, false, true, true, true, true], [false, false, false, false, true, true, false, true, true, true, true], [true, false, false, false, true, true, false, true, true, true, true], [false, true, false, false, true, true, false, true, true, true, true], [true, true, false, false, true, true, false, true, true, true, true], [false, false, true, false, true, true, false, true, true, true, true], [true, false, true, false, true, true, false, true, true, true, true], [false, true, true, false, true, true, false, true, true, true, true], [true, true, true, false, true, true, false, true, true, true, true], [false, false, false, true, true, true, false, true, true, true, true], [true, false, false, true, true, true, false, true, true, true, true], [false, true, false, true, true, true, false, true, true, true, true], [true, true, false, true, true, true, false, true, true, true, true], [false, false, true, true, true, true, false, true, true, true, true], [true, false, true, true, true, true, false, true, true, true, true], [false, true, true, true, true, true, false, true, true, true, true], [true, true, true, true, true, true, false, true, true, true, true], [false, false, false, false, false, false, true, true, true, true, true], [true, false, false, false, false, false, true, true, true, true, true], [false, true, false, false, false, false, true, true, true, true, true], [true, true, false, false, false, false, true, true, true, true, true], [false, false, true, false, false, false, true, true, true, true, true], [true, false, true, false, false, false, true, true, true, true, true], [false, true, true, false, false, false, true, true, true, true, true], [true, true, true, false, false, false, true, true, true, true, true], [false, false, false, true, false, false, true, true, true, true, true], [true, false, false, true, false, false, true, true, true, true, true], [false, true, false, true, false, false, true, true, true, true, true], [true, true, false, true, false, false, true, true, true, true, true], [false, false, true, true, false, false, true, true, true, true, true], [true, false, true, true, false, false, true, true, true, true, true], [false, true, true, true, false, false, true, true, true, true, true], [true, true, true, true, false, false, true, true, true, true, true], [false, false, false, false, true, false, true, true, true, true, true], [true, false, false, false, true, false, true, true, true, true, true], [false, true, false, false, true, false, true, true, true, true, true], [true, true, false, false, true, false, true, true, true, true, true], [false, false, true, false, true, false, true, true, true, true, true], [true, false, true, false, true, false, true, true, true, true, true], [false, true, true, false, true, false, true, true, true, true, true], [true, true, true, false, true, false, true, true, true, true, true], [false, false, false, true, true, false, true, true, true, true, true], [true, false, false, true, true, false, true, true, true, true, true], [false, true, false, true, true, false, true, true, true, true, true], [true, true, false, true, true, false, true, true, true, true, true], [false, false, true, true, true, false, true, true, true, true, true], [true, false, true, true, true, false, true, true, true, true, true], [false, true, true, true, true, false, true, true, true, true, true], [true, true, true, true, true, false, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true, true], [true, false, false, false, false, true, true, true, true, true, true], [false, true, false, false, false, true, true, true, true, true, true], [true, true, false, false, false, true, true, true, true, true, true], [false, false, true, false, false, true, true, true, true, true, true], [true, false, true, false, false, true, true, true, true, true, true], [false, true, true, false, false, true, true, true, true, true, true], [true, true, true, false, false, true, true, true, true, true, true], [false, false, false, true, false, true, true, true, true, true, true], [true, false, false, true, false, true, true, true, true, true, true], [false, true, false, true, false, true, true, true, true, true, true], [true, true, false, true, false, true, true, true, true, true, true], [false, false, true, true, false, true, true, true, true, true, true], [true, false, true, true, false, true, true, true, true, true, true], [false, true, true, true, false, true, true, true, true, true, true], [true, true, true, true, false, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true], [true, false, false, false, true, true, true, true, true, true, true], [false, true, false, false, true, true, true, true, true, true, true], [true, true, false, false, true, true, true, true, true, true, true], [false, false, true, false, true, true, true, true, true, true, true], [true, false, true, false, true, true, true, true, true, true, true], [false, true, true, false, true, true, true, true, true, true, true], [true, true, true, false, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true, true], [true, false, false, true, true, true, true, true, true, true, true], [false, true, false, true, true, true, true, true, true, true, true], [true, true, false, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true, true], [true, false, true, true, true, true, true, true, true, true, true], [false, true, true, true, true, true, true, true, true, true, true], [true, true, true, true, true, true, true, true, true, true, true]] := by decide +kernel

set_option maxRecDepth 100000 in
theorem all_chunks : ∀ p ∈ allBits 11, R p := by
  rw [allBitsK]
  exact List.forall_mem_cons.2 ⟨chunk0, List.forall_mem_cons.2 ⟨chunk1, List.forall_mem_cons.2 ⟨chunk2, List.forall_mem_cons.2 ⟨chunk3, List.forall_mem_cons.2 ⟨chunk4, List.forall_mem_cons.2 ⟨chunk5, List.forall_mem_cons.2 ⟨chunk6, List.forall_mem_cons.2 ⟨chunk7, List.forall_mem_cons.2 ⟨chunk8, List.forall_mem_cons.2 ⟨chunk9, List.forall_mem_cons.2 ⟨chunk10, List.forall_mem_cons.2 ⟨chunk11, List.forall_mem_cons.2 ⟨chunk12, List.forall_mem_cons.2 ⟨chunk13, List.forall_mem_cons.2 ⟨chunk14, List.forall_mem_cons.2 ⟨chunk15, List.forall_mem_cons.2 ⟨chunk16, List.forall_mem_cons.2 ⟨chunk17, List.forall_mem_cons.2 ⟨chunk18, List.forall_mem_cons.2 ⟨chunk19, List.forall_mem_cons.2 ⟨chunk20, List.forall_mem_cons.2 ⟨chunk21, List.forall_mem_cons.2 ⟨chunk22, List.forall_mem_cons.2 ⟨chunk23, List.forall_mem_cons.2 ⟨chunk24, List.forall_mem_cons.2 ⟨chunk25, List.forall_mem_cons.2 ⟨chunk26, List.forall_mem_cons.2 ⟨chunk27, List.forall_mem_cons.2 ⟨chunk28, List.forall_mem_cons.2 ⟨chunk29, List.forall_mem_cons.2 ⟨chunk30, List.forall_mem_cons.2 ⟨chunk31, List.forall_mem_cons.2 ⟨chunk32, List.forall_mem_cons.2 ⟨chunk33, List.forall_mem_cons.2 ⟨chunk34, List.forall_mem_cons.2 ⟨chunk35, List.forall_mem_cons.2 ⟨chunk36, List.forall_mem_cons.2 ⟨chunk37, List.forall_mem_cons.2 ⟨chunk38, List.forall_mem_cons.2 ⟨chunk39, List.forall_mem_cons.2 ⟨chunk40, List.forall_mem_cons.2 ⟨chunk41, List.forall_mem_cons.2 ⟨chunk42, List.forall_mem_cons.2 ⟨chunk43, List.forall_mem_cons.2 ⟨chunk44, List.forall_mem_cons.2 ⟨chunk45, List.forall_mem_cons.2 ⟨chunk46, List.forall_mem_cons.2 ⟨chunk47, List.forall_mem_cons.2 ⟨chunk48, List.forall_mem_cons.2 ⟨chunk49, List.forall_mem_cons.2 ⟨chunk50, List.forall_mem_cons.2 ⟨chunk51, List.forall_mem_cons.2 ⟨chunk52, List.forall_mem_cons.2 ⟨chunk53, List.forall_mem_cons.2 ⟨chunk54, List.forall_mem_cons.2 ⟨chunk55, List.forall_mem_cons.2 ⟨chunk56, List.forall_mem_cons.2 ⟨chunk57, List.forall_mem_cons.2 ⟨chunk58, List.forall_mem_cons.2 ⟨chunk59, List.forall_mem_cons.2 ⟨chunk60, List.forall_mem_cons.2 ⟨chunk61, List.forall_mem_cons.2 ⟨chunk62, List.forall_mem_cons.2 ⟨chunk63, List.forall_mem_cons.2 ⟨chunk64, List.forall_mem_cons.2 ⟨chunk65, List.forall_mem_cons.2 ⟨chunk66, List.forall_mem_cons.2 ⟨chunk67, List.forall_mem_cons.2 ⟨chunk68, List.forall_mem_cons.2 ⟨chunk69, List.forall_mem_cons.2 ⟨chunk70, List.forall_mem_cons.2 ⟨chunk71, List.forall_mem_cons.2 ⟨chunk72, List.forall_mem_cons.2 ⟨chunk73, List.forall_mem_cons.2 ⟨chunk74, List.forall_mem_cons.2 ⟨chunk75, List.forall_mem_cons.2 ⟨chunk76, List.forall_mem_cons.2 ⟨chunk77, List.forall_mem_cons.2 ⟨chunk78, List.forall_mem_cons.2 ⟨chunk79, List.forall_mem_cons.2 ⟨chunk80, List.forall_mem_cons.2 ⟨chunk81, List.forall_mem_cons.2 ⟨chunk82, List.forall_mem_cons.2 ⟨chunk83, List.forall_mem_cons.2 ⟨chunk84, List.forall_mem_cons.2 ⟨chunk85, List.forall_mem_cons.2 ⟨chunk86, List.forall_mem_cons.2 ⟨chunk87, List.forall_mem_cons.2 ⟨chunk88, List.forall_mem_cons.2 ⟨chunk89, List.forall_mem_cons.2 ⟨chunk90, List.forall_mem_cons.2 ⟨chunk91, List.forall_mem_cons.2 ⟨chunk92, List.forall_mem_cons.2 ⟨chunk93, List.forall_mem_cons.2 ⟨chunk94, List.forall_mem_cons.2 ⟨chunk95, List.forall_mem_cons.2 ⟨chunk96, List.forall_mem_cons.2 ⟨chunk97, List.forall_mem_cons.2 ⟨chunk98, List.forall_mem_cons.2 ⟨chunk99, List.forall_mem_cons.2 ⟨chunk100, List.forall_mem_cons.2 ⟨chunk101, List.forall_mem_cons.2 ⟨chunk102, List.forall_mem_cons.2 ⟨chunk103, List.forall_mem_cons.2 ⟨chunk104, List.forall_mem_cons.2 ⟨chunk105, List.forall_mem_cons.2 ⟨chunk106, List.forall_mem_cons.2 ⟨chunk107, List.forall_mem_cons.2 ⟨chunk108, List.forall_mem_cons.2 ⟨chunk109, List.forall_mem_cons.2 ⟨chunk110, List.forall_mem_cons.2 ⟨chunk111, List.forall_mem_cons.2 ⟨chunk112, List.forall_mem_cons.2 ⟨chunk113, List.forall_mem_cons.2 ⟨chunk114, List.forall_mem_cons.2 ⟨chunk115, List.forall_mem_cons.2 ⟨chunk116, List.forall_mem_cons.2 ⟨chunk117, List.forall_mem_cons.2 ⟨chunk118, List.forall_mem_cons.2 ⟨chunk119, List.forall_mem_cons.2 ⟨chunk120, List.forall_mem_cons.2 ⟨chunk121, List.forall_mem_cons.2 ⟨chunk122, List.forall_mem_cons.2 ⟨chunk123, List.forall_mem_cons.2 ⟨chunk124, List.forall_mem_cons.2 ⟨chunk125, List.forall_mem_cons.2 ⟨chunk126, List.forall_mem_cons.2 ⟨chunk127, List.forall_mem_cons.2 ⟨chunk128, List.forall_mem_cons.2 ⟨chunk129, List.forall_mem_cons.2 ⟨chunk130, List.forall_mem_cons.2 ⟨chunk131, List.forall_mem_cons.2 ⟨chunk132, List.forall_mem_cons.2 ⟨chunk133, List.forall_mem_cons.2 ⟨chunk134, List.forall_mem_cons.2 ⟨chunk135, List.forall_mem_cons.2 ⟨chunk136, List.forall_mem_cons.2 ⟨chunk137, List.forall_mem_cons.2 ⟨chunk138, List.forall_mem_cons.2 ⟨chunk139, List.forall_mem_cons.2 ⟨chunk140, List.forall_mem_cons.2 ⟨chunk141, List.forall_mem_cons.2 ⟨chunk142, List.forall_mem_cons.2 ⟨chunk143, List.forall_mem_cons.2 ⟨chunk144, List.forall_mem_cons.2 ⟨chunk145, List.forall_mem_cons.2 ⟨chunk146, List.forall_mem_cons.2 ⟨chunk147, List.forall_mem_cons.2 ⟨chunk148, List.forall_mem_cons.2 ⟨chunk149, List.forall_mem_cons.2 ⟨chunk150, List.forall_mem_cons.2 ⟨chunk151, List.forall_mem_cons.2 ⟨chunk152, List.forall_mem_cons.2 ⟨chunk153, List.forall_mem_cons.2 ⟨chunk154, List.forall_mem_cons.2 ⟨chunk155, List.forall_mem_cons.2 ⟨chunk156, List.forall_mem_cons.2 ⟨chunk157, List.forall_mem_cons.2 ⟨chunk158, List.forall_mem_cons.2 ⟨chunk159, List.forall_mem_cons.2 ⟨chunk160, List.forall_mem_cons.2 ⟨chunk161, List.forall_mem_cons.2 ⟨chunk162, List.forall_mem_cons.2 ⟨chunk163, List.forall_mem_cons.2 ⟨chunk164, List.forall_mem_cons.2 ⟨chunk165, List.forall_mem_cons.2 ⟨chunk166, List.forall_mem_cons.2 ⟨chunk167, List.forall_mem_cons.2 ⟨chunk168, List.forall_mem_cons.2 ⟨chunk169, List.forall_mem_cons.2 ⟨chunk170, List.forall_mem_cons.2 ⟨chunk171, List.forall_mem_cons.2 ⟨chunk172, List.forall_mem_cons.2 ⟨chunk173, List.forall_mem_cons.2 ⟨chunk174, List.forall_mem_cons.2 ⟨chunk175, List.forall_mem_cons.2 ⟨chunk176, List.forall_mem_cons.2 ⟨chunk177, List.forall_mem_cons.2 ⟨chunk178, List.forall_mem_cons.2 ⟨chunk179, List.forall_mem_cons.2 ⟨chunk180, List.forall_mem_cons.2 ⟨chunk181, List.forall_mem_cons.2 ⟨chunk182, List.forall_mem_cons.2 ⟨chunk183, List.forall_mem_cons.2 ⟨chunk184, List.forall_mem_cons.2 ⟨chunk185, List.forall_mem_cons.2 ⟨chunk186, List.forall_mem_cons.2 ⟨chunk187, List.forall_mem_cons.2 ⟨chunk188, List.forall_mem_cons.2 ⟨chunk189, List.forall_mem_cons.2 ⟨chunk190, List.forall_mem_cons.2 ⟨chunk191, List.forall_mem_cons.2 ⟨chunk192, List.forall_mem_cons.2 ⟨chunk193, List.forall_mem_cons.2 ⟨chunk194, List.forall_mem_cons.2 ⟨chunk195, List.forall_mem_cons.2 ⟨chunk196, List.forall_mem_cons.2 ⟨chunk197, List.forall_mem_cons.2 ⟨chunk198, List.forall_mem_cons.2 ⟨chunk199, List.forall_mem_cons.2 ⟨chunk200, List.forall_mem_cons.2 ⟨chunk201, List.forall_mem_cons.2 ⟨chunk202, List.forall_mem_cons.2 ⟨chunk203, List.forall_mem_cons.2 ⟨chunk204, List.forall_mem_cons.2 ⟨chunk205, List.forall_mem_cons.2 ⟨chunk206, List.forall_mem_cons.2 ⟨chunk207, List.forall_mem_cons.2 ⟨chunk208, List.forall_mem_cons.2 ⟨chunk209, List.forall_mem_cons.2 ⟨chunk210, List.forall_mem_cons.2 ⟨chunk211, List.forall_mem_cons.2 ⟨chunk212, List.forall_mem_cons.2 ⟨chunk213, List.forall_mem_cons.2 ⟨chunk214, List.forall_mem_cons.2 ⟨chunk215, List.forall_mem_cons.2 ⟨chunk216, List.forall_mem_cons.2 ⟨chunk217, List.forall_mem_cons.2 ⟨chunk218, List.forall_mem_cons.2 ⟨chunk219, List.forall_mem_cons.2 ⟨chunk220, List.forall_mem_cons.2 ⟨chunk221, List.forall_mem_cons.2 ⟨chunk222, List.forall_mem_cons.2 ⟨chunk223, List.forall_mem_cons.2 ⟨chunk224, List.forall_mem_cons.2 ⟨chunk225, List.forall_mem_cons.2 ⟨chunk226, List.forall_mem_cons.2 ⟨chunk227, List.forall_mem_cons.2 ⟨chunk228, List.forall_mem_cons.2 ⟨chunk229, List.forall_mem_cons.2 ⟨chunk230, List.forall_mem_cons.2 ⟨chunk231, List.forall_mem_cons.2 ⟨chunk232, List.forall_mem_cons.2 ⟨chunk233, List.forall_mem_cons.2 ⟨chunk234, List.forall_mem_cons.2 ⟨chunk235, List.forall_mem_cons.2 ⟨chunk236, List.forall_mem_cons.2 ⟨chunk237, List.forall_mem_cons.2 ⟨chunk238, List.forall_mem_cons.2 ⟨chunk239, List.forall_mem_cons.2 ⟨chunk240, List.forall_mem_cons.2 ⟨chunk241, List.forall_mem_cons.2 ⟨chunk242, List.forall_mem_cons.2 ⟨chunk243, List.forall_mem_cons.2 ⟨chunk244, List.forall_mem_cons.2 ⟨chunk245, List.forall_mem_cons.2 ⟨chunk246, List.forall_mem_cons.2 ⟨chunk247, List.forall_mem_cons.2 ⟨chunk248, List.forall_mem_cons.2 ⟨chunk249, List.forall_mem_cons.2 ⟨chunk250, List.forall_mem_cons.2 ⟨chunk251, List.forall_mem_cons.2 ⟨chunk252, List.forall_mem_cons.2 ⟨chunk253, List.forall_mem_cons.2 ⟨chunk254, List.forall_mem_cons.2 ⟨chunk255, List.forall_mem_cons.2 ⟨chunk256, List.forall_mem_cons.2 ⟨chunk257, List.forall_mem_cons.2 ⟨chunk258, List.forall_mem_cons.2 ⟨chunk259, List.forall_mem_cons.2 ⟨chunk260, List.forall_mem_cons.2 ⟨chunk261, List.forall_mem_cons.2 ⟨chunk262, List.forall_mem_cons.2 ⟨chunk263, List.forall_mem_cons.2 ⟨chunk264, List.forall_mem_cons.2 ⟨chunk265, List.forall_mem_cons.2 ⟨chunk266, List.forall_mem_cons.2 ⟨chunk267, List.forall_mem_cons.2 ⟨chunk268, List.forall_mem_cons.2 ⟨chunk269, List.forall_mem_cons.2 ⟨chunk270, List.forall_mem_cons.2 ⟨chunk271, List.forall_mem_cons.2 ⟨chunk272, List.forall_mem_cons.2 ⟨chunk273, List.forall_mem_cons.2 ⟨chunk274, List.forall_mem_cons.2 ⟨chunk275, List.forall_mem_cons.2 ⟨chunk276, List.forall_mem_cons.2 ⟨chunk277, List.forall_mem_cons.2 ⟨chunk278, List.forall_mem_cons.2 ⟨chunk279, List.forall_mem_cons.2 ⟨chunk280, List.forall_mem_cons.2 ⟨chunk281, List.forall_mem_cons.2 ⟨chunk282, List.forall_mem_cons.2 ⟨chunk283, List.forall_mem_cons.2 ⟨chunk284, List.forall_mem_cons.2 ⟨chunk285, List.forall_mem_cons.2 ⟨chunk286, List.forall_mem_cons.2 ⟨chunk287, List.forall_mem_cons.2 ⟨chunk288, List.forall_mem_cons.2 ⟨chunk289, List.forall_mem_cons.2 ⟨chunk290, List.forall_mem_cons.2 ⟨chunk291, List.forall_mem_cons.2 ⟨chunk292, List.forall_mem_cons.2 ⟨chunk293, List.forall_mem_cons.2 ⟨chunk294, List.forall_mem_cons.2 ⟨chunk295, List.forall_mem_cons.2 ⟨chunk296, List.forall_mem_cons.2 ⟨chunk297, List.forall_mem_cons.2 ⟨chunk298, List.forall_mem_cons.2 ⟨chunk299, List.forall_mem_cons.2 ⟨chunk300, List.forall_mem_cons.2 ⟨chunk301, List.forall_mem_cons.2 ⟨chunk302, List.forall_mem_cons.2 ⟨chunk303, List.forall_mem_cons.2 ⟨chunk304, List.forall_mem_cons.2 ⟨chunk305, List.forall_mem_cons.2 ⟨chunk306, List.forall_mem_cons.2 ⟨chunk307, List.forall_mem_cons.2 ⟨chunk308, List.forall_mem_cons.2 ⟨chunk309, List.forall_mem_cons.2 ⟨chunk310, List.forall_mem_cons.2 ⟨chunk311, List.forall_mem_cons.2 ⟨chunk312, List.forall_mem_cons.2 ⟨chunk313, List.forall_mem_cons.2 ⟨chunk314, List.forall_mem_cons.2 ⟨chunk315, List.forall_mem_cons.2 ⟨chunk316, List.forall_mem_cons.2 ⟨chunk317, List.forall_mem_cons.2 ⟨chunk318, List.forall_mem_cons.2 ⟨chunk319, List.forall_mem_cons.2 ⟨chunk320, List.forall_mem_cons.2 ⟨chunk321, List.forall_mem_cons.2 ⟨chunk322, List.forall_mem_cons.2 ⟨chunk323, List.forall_mem_cons.2 ⟨chunk324, List.forall_mem_cons.2 ⟨chunk325, List.forall_mem_cons.2 ⟨chunk326, List.forall_mem_cons.2 ⟨chunk327, List.forall_mem_cons.2 ⟨chunk328, List.forall_mem_cons.2 ⟨chunk329, List.forall_mem_cons.2 ⟨chunk330, List.forall_mem_cons.2 ⟨chunk331, List.forall_mem_cons.2 ⟨chunk332, List.forall_mem_cons.2 ⟨chunk333, List.forall_mem_cons.2 ⟨chunk334, List.forall_mem_cons.2 ⟨chunk335, List.forall_mem_cons.2 ⟨chunk336, List.forall_mem_cons.2 ⟨chunk337, List.forall_mem_cons.2 ⟨chunk338, List.forall_mem_cons.2 ⟨chunk339, List.forall_mem_cons.2 ⟨chunk340, List.forall_mem_cons.2 ⟨chunk341, List.forall_mem_cons.2 ⟨chunk342, List.forall_mem_cons.2 ⟨chunk343, List.forall_mem_cons.2 ⟨chunk344, List.forall_mem_cons.2 ⟨chunk345, List.forall_mem_cons.2 ⟨chunk346, List.forall_mem_cons.2 ⟨chunk347, List.forall_mem_cons.2 ⟨chunk348, List.forall_mem_cons.2 ⟨chunk349, List.forall_mem_cons.2 ⟨chunk350, List.forall_mem_cons.2 ⟨chunk351, List.forall_mem_cons.2 ⟨chunk352, List.forall_mem_cons.2 ⟨chunk353, List.forall_mem_cons.2 ⟨chunk354, List.forall_mem_cons.2 ⟨chunk355, List.forall_mem_cons.2 ⟨chunk356, List.forall_mem_cons.2 ⟨chunk357, List.forall_mem_cons.2 ⟨chunk358, List.forall_mem_cons.2 ⟨chunk359, List.forall_mem_cons.2 ⟨chunk360, List.forall_mem_cons.2 ⟨chunk361, List.forall_mem_cons.2 ⟨chunk362, List.forall_mem_cons.2 ⟨chunk363, List.forall_mem_cons.2 ⟨chunk364, List.forall_mem_cons.2 ⟨chunk365, List.forall_mem_cons.2 ⟨chunk366, List.forall_mem_cons.2 ⟨chunk367, List.forall_mem_cons.2 ⟨chunk368, List.forall_mem_cons.2 ⟨chunk369, List.forall_mem_cons.2 ⟨chunk370, List.forall_mem_cons.2 ⟨chunk371, List.forall_mem_cons.2 ⟨chunk372, List.forall_mem_cons.2 ⟨chunk373, List.forall_mem_cons.2 ⟨chunk374, List.forall_mem_cons.2 ⟨chunk375, List.forall_mem_cons.2 ⟨chunk376, List.forall_mem_cons.2 ⟨chunk377, List.forall_mem_cons.2 ⟨chunk378, List.forall_mem_cons.2 ⟨chunk379, List.forall_mem_cons.2 ⟨chunk380, List.forall_mem_cons.2 ⟨chunk381, List.forall_mem_cons.2 ⟨chunk382, List.forall_mem_cons.2 ⟨chunk383, List.forall_mem_cons.2 ⟨chunk384, List.forall_mem_cons.2 ⟨chunk385, List.forall_mem_cons.2 ⟨chunk386, List.forall_mem_cons.2 ⟨chunk387, List.forall_mem_cons.2 ⟨chunk388, List.forall_mem_cons.2 ⟨chunk389, List.forall_mem_cons.2 ⟨chunk390, List.forall_mem_cons.2 ⟨chunk391, List.forall_mem_cons.2 ⟨chunk392, List.forall_mem_cons.2 ⟨chunk393, List.forall_mem_cons.2 ⟨chunk394, List.forall_mem_cons.2 ⟨chunk395, List.forall_mem_cons.2 ⟨chunk396, List.forall_mem_cons.2 ⟨chunk397, List.forall_mem_cons.2 ⟨chunk398, List.forall_mem_cons.2 ⟨chunk399, List.forall_mem_cons.2 ⟨chunk400, List.forall_mem_cons.2 ⟨chunk401, List.forall_mem_cons.2 ⟨chunk402, List.forall_mem_cons.2 ⟨chunk403, List.forall_mem_cons.2 ⟨chunk404, List.forall_mem_cons.2 ⟨chunk405, List.forall_mem_cons.2 ⟨chunk406, List.forall_mem_cons.2 ⟨chunk407, List.forall_mem_cons.2 ⟨chunk408, List.forall_mem_cons.2 ⟨chunk409, List.forall_mem_cons.2 ⟨chunk410, List.forall_mem_cons.2 ⟨chunk411, List.forall_mem_cons.2 ⟨chunk412, List.forall_mem_cons.2 ⟨chunk413, List.forall_mem_cons.2 ⟨chunk414, List.forall_mem_cons.2 ⟨chunk415, List.forall_mem_cons.2 ⟨chunk416, List.forall_mem_cons.2 ⟨chunk417, List.forall_mem_cons.2 ⟨chunk418, List.forall_mem_cons.2 ⟨chunk419, List.forall_mem_cons.2 ⟨chunk420, List.forall_mem_cons.2 ⟨chunk421, List.forall_mem_cons.2 ⟨chunk422, List.forall_mem_cons.2 ⟨chunk423, List.forall_mem_cons.2 ⟨chunk424, List.forall_mem_cons.2 ⟨chunk425, List.forall_mem_cons.2 ⟨chunk426, List.forall_mem_cons.2 ⟨chunk427, List.forall_mem_cons.2 ⟨chunk428, List.forall_mem_cons.2 ⟨chunk429, List.forall_mem_cons.2 ⟨chunk430, List.forall_mem_cons.2 ⟨chunk431, List.forall_mem_cons.2 ⟨chunk432, List.forall_mem_cons.2 ⟨chunk433, List.forall_mem_cons.2 ⟨chunk434, List.forall_mem_cons.2 ⟨chunk435, List.forall_mem_cons.2 ⟨chunk436, List.forall_mem_cons.2 ⟨chunk437, List.forall_mem_cons.2 ⟨chunk438, List.forall_mem_cons.2 ⟨chunk439, List.forall_mem_cons.2 ⟨chunk440, List.forall_mem_cons.2 ⟨chunk441, List.forall_mem_cons.2 ⟨chunk442, List.forall_mem_cons.2 ⟨chunk443, List.forall_mem_cons.2 ⟨chunk444, List.forall_mem_cons.2 ⟨chunk445, List.forall_mem_cons.2 ⟨chunk446, List.forall_mem_cons.2 ⟨chunk447, List.forall_mem_cons.2 ⟨chunk448, List.forall_mem_cons.2 ⟨chunk449, List.forall_mem_cons.2 ⟨chunk450, List.forall_mem_cons.2 ⟨chunk451, List.forall_mem_cons.2 ⟨chunk452, List.forall_mem_cons.2 ⟨chunk453, List.forall_mem_cons.2 ⟨chunk454, List.forall_mem_cons.2 ⟨chunk455, List.forall_mem_cons.2 ⟨chunk456, List.forall_mem_cons.2 ⟨chunk457, List.forall_mem_cons.2 ⟨chunk458, List.forall_mem_cons.2 ⟨chunk459, List.forall_mem_cons.2 ⟨chunk460, List.forall_mem_cons.2 ⟨chunk461, List.forall_mem_cons.2 ⟨chunk462, List.forall_mem_cons.2 ⟨chunk463, List.forall_mem_cons.2 ⟨chunk464, List.forall_mem_cons.2 ⟨chunk465, List.forall_mem_cons.2 ⟨chunk466, List.forall_mem_cons.2 ⟨chunk467, List.forall_mem_cons.2 ⟨chunk468, List.forall_mem_cons.2 ⟨chunk469, List.forall_mem_cons.2 ⟨chunk470, List.forall_mem_cons.2 ⟨chunk471, List.forall_mem_cons.2 ⟨chunk472, List.forall_mem_cons.2 ⟨chunk473, List.forall_mem_cons.2 ⟨chunk474, List.forall_mem_cons.2 ⟨chunk475, List.forall_mem_cons.2 ⟨chunk476, List.forall_mem_cons.2 ⟨chunk477, List.forall_mem_cons.2 ⟨chunk478, List.forall_mem_cons.2 ⟨chunk479, List.forall_mem_cons.2 ⟨chunk480, List.forall_mem_cons.2 ⟨chunk481, List.forall_mem_cons.2 ⟨chunk482, List.forall_mem_cons.2 ⟨chunk483, List.forall_mem_cons.2 ⟨chunk484, List.forall_mem_cons.2 ⟨chunk485, List.forall_mem_cons.2 ⟨chunk486, List.forall_mem_cons.2 ⟨chunk487, List.forall_mem_cons.2 ⟨chunk488, List.forall_mem_cons.2 ⟨chunk489, List.forall_mem_cons.2 ⟨chunk490, List.forall_mem_cons.2 ⟨chunk491, List.forall_mem_cons.2 ⟨chunk492, List.forall_mem_cons.2 ⟨chunk493, List.forall_mem_cons.2 ⟨chunk494, List.forall_mem_cons.2 ⟨chunk495, List.forall_mem_cons.2 ⟨chunk496, List.forall_mem_cons.2 ⟨chunk497, List.forall_mem_cons.2 ⟨chunk498, List.forall_mem_cons.2 ⟨chunk499, List.forall_mem_cons.2 ⟨chunk500, List.forall_mem_cons.2 ⟨chunk501, List.forall_mem_cons.2 ⟨chunk502, List.forall_mem_cons.2 ⟨chunk503, List.forall_mem_cons.2 ⟨chunk504, List.forall_mem_cons.2 ⟨chunk505, List.forall_mem_cons.2 ⟨chunk506, List.forall_mem_cons.2 ⟨chunk507, List.forall_mem_cons.2 ⟨chunk508, List.forall_mem_cons.2 ⟨chunk509, List.forall_mem_cons.2 ⟨chunk510, List.forall_mem_cons.2 ⟨chunk511, List.forall_mem_cons.2 ⟨chunk512, List.forall_mem_cons.2 ⟨chunk513, List.forall_mem_cons.2 ⟨chunk514, List.forall_mem_cons.2 ⟨chunk515, List.forall_mem_cons.2 ⟨chunk516, List.forall_mem_cons.2 ⟨chunk517, List.forall_mem_cons.2 ⟨chunk518, List.forall_mem_cons.2 ⟨chunk519, List.forall_mem_cons.2 ⟨chunk520, List.forall_mem_cons.2 ⟨chunk521, List.forall_mem_cons.2 ⟨chunk522, List.forall_mem_cons.2 ⟨chunk523, List.forall_mem_cons.2 ⟨chunk524, List.forall_mem_cons.2 ⟨chunk525, List.forall_mem_cons.2 ⟨chunk526, List.forall_mem_cons.2 ⟨chunk527, List.forall_mem_cons.2 ⟨chunk528, List.forall_mem_cons.2 ⟨chunk529, List.forall_mem_cons.2 ⟨chunk530, List.forall_mem_cons.2 ⟨chunk531, List.forall_mem_cons.2 ⟨chunk532, List.forall_mem_cons.2 ⟨chunk533, List.forall_mem_cons.2 ⟨chunk534, List.forall_mem_cons.2 ⟨chunk535, List.forall_mem_cons.2 ⟨chunk536, List.forall_mem_cons.2 ⟨chunk537, List.forall_mem_cons.2 ⟨chunk538, List.forall_mem_cons.2 ⟨chunk539, List.forall_mem_cons.2 ⟨chunk540, List.forall_mem_cons.2 ⟨chunk541, List.forall_mem_cons.2 ⟨chunk542, List.forall_mem_cons.2 ⟨chunk543, List.forall_mem_cons.2 ⟨chunk544, List.forall_mem_cons.2 ⟨chunk545, List.forall_mem_cons.2 ⟨chunk546, List.forall_mem_cons.2 ⟨chunk547, List.forall_mem_cons.2 ⟨chunk548, List.forall_mem_cons.2 ⟨chunk549, List.forall_mem_cons.2 ⟨chunk550, List.forall_mem_cons.2 ⟨chunk551, List.forall_mem_cons.2 ⟨chunk552, List.forall_mem_cons.2 ⟨chunk553, List.forall_mem_cons.2 ⟨chunk554, List.forall_mem_cons.2 ⟨chunk555, List.forall_mem_cons.2 ⟨chunk556, List.forall_mem_cons.2 ⟨chunk557, List.forall_mem_cons.2 ⟨chunk558, List.forall_mem_cons.2 ⟨chunk559, List.forall_mem_cons.2 ⟨chunk560, List.forall_mem_cons.2 ⟨chunk561, List.forall_mem_cons.2 ⟨chunk562, List.forall_mem_cons.2 ⟨chunk563, List.forall_mem_cons.2 ⟨chunk564, List.forall_mem_cons.2 ⟨chunk565, List.forall_mem_cons.2 ⟨chunk566, List.forall_mem_cons.2 ⟨chunk567, List.forall_mem_cons.2 ⟨chunk568, List.forall_mem_cons.2 ⟨chunk569, List.forall_mem_cons.2 ⟨chunk570, List.forall_mem_cons.2 ⟨chunk571, List.forall_mem_cons.2 ⟨chunk572, List.forall_mem_cons.2 ⟨chunk573, List.forall_mem_cons.2 ⟨chunk574, List.forall_mem_cons.2 ⟨chunk575, List.forall_mem_cons.2 ⟨chunk576, List.forall_mem_cons.2 ⟨chunk577, List.forall_mem_cons.2 ⟨chunk578, List.forall_mem_cons.2 ⟨chunk579, List.forall_mem_cons.2 ⟨chunk580, List.forall_mem_cons.2 ⟨chunk581, List.forall_mem_cons.2 ⟨chunk582, List.forall_mem_cons.2 ⟨chunk583, List.forall_mem_cons.2 ⟨chunk584, List.forall_mem_cons.2 ⟨chunk585, List.forall_mem_cons.2 ⟨chunk586, List.forall_mem_cons.2 ⟨chunk587, List.forall_mem_cons.2 ⟨chunk588, List.forall_mem_cons.2 ⟨chunk589, List.forall_mem_cons.2 ⟨chunk590, List.forall_mem_cons.2 ⟨chunk591, List.forall_mem_cons.2 ⟨chunk592, List.forall_mem_cons.2 ⟨chunk593, List.forall_mem_cons.2 ⟨chunk594, List.forall_mem_cons.2 ⟨chunk595, List.forall_mem_cons.2 ⟨chunk596, List.forall_mem_cons.2 ⟨chunk597, List.forall_mem_cons.2 ⟨chunk598, List.forall_mem_cons.2 ⟨chunk599, List.forall_mem_cons.2 ⟨chunk600, List.forall_mem_cons.2 ⟨chunk601, List.forall_mem_cons.2 ⟨chunk602, List.forall_mem_cons.2 ⟨chunk603, List.forall_mem_cons.2 ⟨chunk604, List.forall_mem_cons.2 ⟨chunk605, List.forall_mem_cons.2 ⟨chunk606, List.forall_mem_cons.2 ⟨chunk607, List.forall_mem_cons.2 ⟨chunk608, List.forall_mem_cons.2 ⟨chunk609, List.forall_mem_cons.2 ⟨chunk610, List.forall_mem_cons.2 ⟨chunk611, List.forall_mem_cons.2 ⟨chunk612, List.forall_mem_cons.2 ⟨chunk613, List.forall_mem_cons.2 ⟨chunk614, List.forall_mem_cons.2 ⟨chunk615, List.forall_mem_cons.2 ⟨chunk616, List.forall_mem_cons.2 ⟨chunk617, List.forall_mem_cons.2 ⟨chunk618, List.forall_mem_cons.2 ⟨chunk619, List.forall_mem_cons.2 ⟨chunk620, List.forall_mem_cons.2 ⟨chunk621, List.forall_mem_cons.2 ⟨chunk622, List.forall_mem_cons.2 ⟨chunk623, List.forall_mem_cons.2 ⟨chunk624, List.forall_mem_cons.2 ⟨chunk625, List.forall_mem_cons.2 ⟨chunk626, List.forall_mem_cons.2 ⟨chunk627, List.forall_mem_cons.2 ⟨chunk628, List.forall_mem_cons.2 ⟨chunk629, List.forall_mem_cons.2 ⟨chunk630, List.forall_mem_cons.2 ⟨chunk631, List.forall_mem_cons.2 ⟨chunk632, List.forall_mem_cons.2 ⟨chunk633, List.forall_mem_cons.2 ⟨chunk634, List.forall_mem_cons.2 ⟨chunk635, List.forall_mem_cons.2 ⟨chunk636, List.forall_mem_cons.2 ⟨chunk637, List.forall_mem_cons.2 ⟨chunk638, List.forall_mem_cons.2 ⟨chunk639, List.forall_mem_cons.2 ⟨chunk640, List.forall_mem_cons.2 ⟨chunk641, List.forall_mem_cons.2 ⟨chunk642, List.forall_mem_cons.2 ⟨chunk643, List.forall_mem_cons.2 ⟨chunk644, List.forall_mem_cons.2 ⟨chunk645, List.forall_mem_cons.2 ⟨chunk646, List.forall_mem_cons.2 ⟨chunk647, List.forall_mem_cons.2 ⟨chunk648, List.forall_mem_cons.2 ⟨chunk649, List.forall_mem_cons.2 ⟨chunk650, List.forall_mem_cons.2 ⟨chunk651, List.forall_mem_cons.2 ⟨chunk652, List.forall_mem_cons.2 ⟨chunk653, List.forall_mem_cons.2 ⟨chunk654, List.forall_mem_cons.2 ⟨chunk655, List.forall_mem_cons.2 ⟨chunk656, List.forall_mem_cons.2 ⟨chunk657, List.forall_mem_cons.2 ⟨chunk658, List.forall_mem_cons.2 ⟨chunk659, List.forall_mem_cons.2 ⟨chunk660, List.forall_mem_cons.2 ⟨chunk661, List.forall_mem_cons.2 ⟨chunk662, List.forall_mem_cons.2 ⟨chunk663, List.forall_mem_cons.2 ⟨chunk664, List.forall_mem_cons.2 ⟨chunk665, List.forall_mem_cons.2 ⟨chunk666, List.forall_mem_cons.2 ⟨chunk667, List.forall_mem_cons.2 ⟨chunk668, List.forall_mem_cons.2 ⟨chunk669, List.forall_mem_cons.2 ⟨chunk670, List.forall_mem_cons.2 ⟨chunk671, List.forall_mem_cons.2 ⟨chunk672, List.forall_mem_cons.2 ⟨chunk673, List.forall_mem_cons.2 ⟨chunk674, List.forall_mem_cons.2 ⟨chunk675, List.forall_mem_cons.2 ⟨chunk676, List.forall_mem_cons.2 ⟨chunk677, List.forall_mem_cons.2 ⟨chunk678, List.forall_mem_cons.2 ⟨chunk679, List.forall_mem_cons.2 ⟨chunk680, List.forall_mem_cons.2 ⟨chunk681, List.forall_mem_cons.2 ⟨chunk682, List.forall_mem_cons.2 ⟨chunk683, List.forall_mem_cons.2 ⟨chunk684, List.forall_mem_cons.2 ⟨chunk685, List.forall_mem_cons.2 ⟨chunk686, List.forall_mem_cons.2 ⟨chunk687, List.forall_mem_cons.2 ⟨chunk688, List.forall_mem_cons.2 ⟨chunk689, List.forall_mem_cons.2 ⟨chunk690, List.forall_mem_cons.2 ⟨chunk691, List.forall_mem_cons.2 ⟨chunk692, List.forall_mem_cons.2 ⟨chunk693, List.forall_mem_cons.2 ⟨chunk694, List.forall_mem_cons.2 ⟨chunk695, List.forall_mem_cons.2 ⟨chunk696, List.forall_mem_cons.2 ⟨chunk697, List.forall_mem_cons.2 ⟨chunk698, List.forall_mem_cons.2 ⟨chunk699, List.forall_mem_cons.2 ⟨chunk700, List.forall_mem_cons.2 ⟨chunk701, List.forall_mem_cons.2 ⟨chunk702, List.forall_mem_cons.2 ⟨chunk703, List.forall_mem_cons.2 ⟨chunk704, List.forall_mem_cons.2 ⟨chunk705, List.forall_mem_cons.2 ⟨chunk706, List.forall_mem_cons.2 ⟨chunk707, List.forall_mem_cons.2 ⟨chunk708, List.forall_mem_cons.2 ⟨chunk709, List.forall_mem_cons.2 ⟨chunk710, List.forall_mem_cons.2 ⟨chunk711, List.forall_mem_cons.2 ⟨chunk712, List.forall_mem_cons.2 ⟨chunk713, List.forall_mem_cons.2 ⟨chunk714, List.forall_mem_cons.2 ⟨chunk715, List.forall_mem_cons.2 ⟨chunk716, List.forall_mem_cons.2 ⟨chunk717, List.forall_mem_cons.2 ⟨chunk718, List.forall_mem_cons.2 ⟨chunk719, List.forall_mem_cons.2 ⟨chunk720, List.forall_mem_cons.2 ⟨chunk721, List.forall_mem_cons.2 ⟨chunk722, List.forall_mem_cons.2 ⟨chunk723, List.forall_mem_cons.2 ⟨chunk724, List.forall_mem_cons.2 ⟨chunk725, List.forall_mem_cons.2 ⟨chunk726, List.forall_mem_cons.2 ⟨chunk727, List.forall_mem_cons.2 ⟨chunk728, List.forall_mem_cons.2 ⟨chunk729, List.forall_mem_cons.2 ⟨chunk730, List.forall_mem_cons.2 ⟨chunk731, List.forall_mem_cons.2 ⟨chunk732, List.forall_mem_cons.2 ⟨chunk733, List.forall_mem_cons.2 ⟨chunk734, List.forall_mem_cons.2 ⟨chunk735, List.forall_mem_cons.2 ⟨chunk736, List.forall_mem_cons.2 ⟨chunk737, List.forall_mem_cons.2 ⟨chunk738, List.forall_mem_cons.2 ⟨chunk739, List.forall_mem_cons.2 ⟨chunk740, List.forall_mem_cons.2 ⟨chunk741, List.forall_mem_cons.2 ⟨chunk742, List.forall_mem_cons.2 ⟨chunk743, List.forall_mem_cons.2 ⟨chunk744, List.forall_mem_cons.2 ⟨chunk745, List.forall_mem_cons.2 ⟨chunk746, List.forall_mem_cons.2 ⟨chunk747, List.forall_mem_cons.2 ⟨chunk748, List.forall_mem_cons.2 ⟨chunk749, List.forall_mem_cons.2 ⟨chunk750, List.forall_mem_cons.2 ⟨chunk751, List.forall_mem_cons.2 ⟨chunk752, List.forall_mem_cons.2 ⟨chunk753, List.forall_mem_cons.2 ⟨chunk754, List.forall_mem_cons.2 ⟨chunk755, List.forall_mem_cons.2 ⟨chunk756, List.forall_mem_cons.2 ⟨chunk757, List.forall_mem_cons.2 ⟨chunk758, List.forall_mem_cons.2 ⟨chunk759, List.forall_mem_cons.2 ⟨chunk760, List.forall_mem_cons.2 ⟨chunk761, List.forall_mem_cons.2 ⟨chunk762, List.forall_mem_cons.2 ⟨chunk763, List.forall_mem_cons.2 ⟨chunk764, List.forall_mem_cons.2 ⟨chunk765, List.forall_mem_cons.2 ⟨chunk766, List.forall_mem_cons.2 ⟨chunk767, List.forall_mem_cons.2 ⟨chunk768, List.forall_mem_cons.2 ⟨chunk769, List.forall_mem_cons.2 ⟨chunk770, List.forall_mem_cons.2 ⟨chunk771, List.forall_mem_cons.2 ⟨chunk772, List.forall_mem_cons.2 ⟨chunk773, List.forall_mem_cons.2 ⟨chunk774, List.forall_mem_cons.2 ⟨chunk775, List.forall_mem_cons.2 ⟨chunk776, List.forall_mem_cons.2 ⟨chunk777, List.forall_mem_cons.2 ⟨chunk778, List.forall_mem_cons.2 ⟨chunk779, List.forall_mem_cons.2 ⟨chunk780, List.forall_mem_cons.2 ⟨chunk781, List.forall_mem_cons.2 ⟨chunk782, List.forall_mem_cons.2 ⟨chunk783, List.forall_mem_cons.2 ⟨chunk784, List.forall_mem_cons.2 ⟨chunk785, List.forall_mem_cons.2 ⟨chunk786, List.forall_mem_cons.2 ⟨chunk787, List.forall_mem_cons.2 ⟨chunk788, List.forall_mem_cons.2 ⟨chunk789, List.forall_mem_cons.2 ⟨chunk790, List.forall_mem_cons.2 ⟨chunk791, List.forall_mem_cons.2 ⟨chunk792, List.forall_mem_cons.2 ⟨chunk793, List.forall_mem_cons.2 ⟨chunk794, List.forall_mem_cons.2 ⟨chunk795, List.forall_mem_cons.2 ⟨chunk796, List.forall_mem_cons.2 ⟨chunk797, List.forall_mem_cons.2 ⟨chunk798, List.forall_mem_cons.2 ⟨chunk799, List.forall_mem_cons.2 ⟨chunk800, List.forall_mem_cons.2 ⟨chunk801, List.forall_mem_cons.2 ⟨chunk802, List.forall_mem_cons.2 ⟨chunk803, List.forall_mem_cons.2 ⟨chunk804, List.forall_mem_cons.2 ⟨chunk805, List.forall_mem_cons.2 ⟨chunk806, List.forall_mem_cons.2 ⟨chunk807, List.forall_mem_cons.2 ⟨chunk808, List.forall_mem_cons.2 ⟨chunk809, List.forall_mem_cons.2 ⟨chunk810, List.forall_mem_cons.2 ⟨chunk811, List.forall_mem_cons.2 ⟨chunk812, List.forall_mem_cons.2 ⟨chunk813, List.forall_mem_cons.2 ⟨chunk814, List.forall_mem_cons.2 ⟨chunk815, List.forall_mem_cons.2 ⟨chunk816, List.forall_mem_cons.2 ⟨chunk817, List.forall_mem_cons.2 ⟨chunk818, List.forall_mem_cons.2 ⟨chunk819, List.forall_mem_cons.2 ⟨chunk820, List.forall_mem_cons.2 ⟨chunk821, List.forall_mem_cons.2 ⟨chunk822, List.forall_mem_cons.2 ⟨chunk823, List.forall_mem_cons.2 ⟨chunk824, List.forall_mem_cons.2 ⟨chunk825, List.forall_mem_cons.2 ⟨chunk826, List.forall_mem_cons.2 ⟨chunk827, List.forall_mem_cons.2 ⟨chunk828, List.forall_mem_cons.2 ⟨chunk829, List.forall_mem_cons.2 ⟨chunk830, List.forall_mem_cons.2 ⟨chunk831, List.forall_mem_cons.2 ⟨chunk832, List.forall_mem_cons.2 ⟨chunk833, List.forall_mem_cons.2 ⟨chunk834, List.forall_mem_cons.2 ⟨chunk835, List.forall_mem_cons.2 ⟨chunk836, List.forall_mem_cons.2 ⟨chunk837, List.forall_mem_cons.2 ⟨chunk838, List.forall_mem_cons.2 ⟨chunk839, List.forall_mem_cons.2 ⟨chunk840, List.forall_mem_cons.2 ⟨chunk841, List.forall_mem_cons.2 ⟨chunk842, List.forall_mem_cons.2 ⟨chunk843, List.forall_mem_cons.2 ⟨chunk844, List.forall_mem_cons.2 ⟨chunk845, List.forall_mem_cons.2 ⟨chunk846, List.forall_mem_cons.2 ⟨chunk847, List.forall_mem_cons.2 ⟨chunk848, List.forall_mem_cons.2 ⟨chunk849, List.forall_mem_cons.2 ⟨chunk850, List.forall_mem_cons.2 ⟨chunk851, List.forall_mem_cons.2 ⟨chunk852, List.forall_mem_cons.2 ⟨chunk853, List.forall_mem_cons.2 ⟨chunk854, List.forall_mem_cons.2 ⟨chunk855, List.forall_mem_cons.2 ⟨chunk856, List.forall_mem_cons.2 ⟨chunk857, List.forall_mem_cons.2 ⟨chunk858, List.forall_mem_cons.2 ⟨chunk859, List.forall_mem_cons.2 ⟨chunk860, List.forall_mem_cons.2 ⟨chunk861, List.forall_mem_cons.2 ⟨chunk862, List.forall_mem_cons.2 ⟨chunk863, List.forall_mem_cons.2 ⟨chunk864, List.forall_mem_cons.2 ⟨chunk865, List.forall_mem_cons.2 ⟨chunk866, List.forall_mem_cons.2 ⟨chunk867, List.forall_mem_cons.2 ⟨chunk868, List.forall_mem_cons.2 ⟨chunk869, List.forall_mem_cons.2 ⟨chunk870, List.forall_mem_cons.2 ⟨chunk871, List.forall_mem_cons.2 ⟨chunk872, List.forall_mem_cons.2 ⟨chunk873, List.forall_mem_cons.2 ⟨chunk874, List.forall_mem_cons.2 ⟨chunk875, List.forall_mem_cons.2 ⟨chunk876, List.forall_mem_cons.2 ⟨chunk877, List.forall_mem_cons.2 ⟨chunk878, List.forall_mem_cons.2 ⟨chunk879, List.forall_mem_cons.2 ⟨chunk880, List.forall_mem_cons.2 ⟨chunk881, List.forall_mem_cons.2 ⟨chunk882, List.forall_mem_cons.2 ⟨chunk883, List.forall_mem_cons.2 ⟨chunk884, List.forall_mem_cons.2 ⟨chunk885, List.forall_mem_cons.2 ⟨chunk886, List.forall_mem_cons.2 ⟨chunk887, List.forall_mem_cons.2 ⟨chunk888, List.forall_mem_cons.2 ⟨chunk889, List.forall_mem_cons.2 ⟨chunk890, List.forall_mem_cons.2 ⟨chunk891, List.forall_mem_cons.2 ⟨chunk892, List.forall_mem_cons.2 ⟨chunk893, List.forall_mem_cons.2 ⟨chunk894, List.forall_mem_cons.2 ⟨chunk895, List.forall_mem_cons.2 ⟨chunk896, List.forall_mem_cons.2 ⟨chunk897, List.forall_mem_cons.2 ⟨chunk898, List.forall_mem_cons.2 ⟨chunk899, List.forall_mem_cons.2 ⟨chunk900, List.forall_mem_cons.2 ⟨chunk901, List.forall_mem_cons.2 ⟨chunk902, List.forall_mem_cons.2 ⟨chunk903, List.forall_mem_cons.2 ⟨chunk904, List.forall_mem_cons.2 ⟨chunk905, List.forall_mem_cons.2 ⟨chunk906, List.forall_mem_cons.2 ⟨chunk907, List.forall_mem_cons.2 ⟨chunk908, List.forall_mem_cons.2 ⟨chunk909, List.forall_mem_cons.2 ⟨chunk910, List.forall_mem_cons.2 ⟨chunk911, List.forall_mem_cons.2 ⟨chunk912, List.forall_mem_cons.2 ⟨chunk913, List.forall_mem_cons.2 ⟨chunk914, List.forall_mem_cons.2 ⟨chunk915, List.forall_mem_cons.2 ⟨chunk916, List.forall_mem_cons.2 ⟨chunk917, List.forall_mem_cons.2 ⟨chunk918, List.forall_mem_cons.2 ⟨chunk919, List.forall_mem_cons.2 ⟨chunk920, List.forall_mem_cons.2 ⟨chunk921, List.forall_mem_cons.2 ⟨chunk922, List.forall_mem_cons.2 ⟨chunk923, List.forall_mem_cons.2 ⟨chunk924, List.forall_mem_cons.2 ⟨chunk925, List.forall_mem_cons.2 ⟨chunk926, List.forall_mem_cons.2 ⟨chunk927, List.forall_mem_cons.2 ⟨chunk928, List.forall_mem_cons.2 ⟨chunk929, List.forall_mem_cons.2 ⟨chunk930, List.forall_mem_cons.2 ⟨chunk931, List.forall_mem_cons.2 ⟨chunk932, List.forall_mem_cons.2 ⟨chunk933, List.forall_mem_cons.2 ⟨chunk934, List.forall_mem_cons.2 ⟨chunk935, List.forall_mem_cons.2 ⟨chunk936, List.forall_mem_cons.2 ⟨chunk937, List.forall_mem_cons.2 ⟨chunk938, List.forall_mem_cons.2 ⟨chunk939, List.forall_mem_cons.2 ⟨chunk940, List.forall_mem_cons.2 ⟨chunk941, List.forall_mem_cons.2 ⟨chunk942, List.forall_mem_cons.2 ⟨chunk943, List.forall_mem_cons.2 ⟨chunk944, List.forall_mem_cons.2 ⟨chunk945, List.forall_mem_cons.2 ⟨chunk946, List.forall_mem_cons.2 ⟨chunk947, List.forall_mem_cons.2 ⟨chunk948, List.forall_mem_cons.2 ⟨chunk949, List.forall_mem_cons.2 ⟨chunk950, List.forall_mem_cons.2 ⟨chunk951, List.forall_mem_cons.2 ⟨chunk952, List.forall_mem_cons.2 ⟨chunk953, List.forall_mem_cons.2 ⟨chunk954, List.forall_mem_cons.2 ⟨chunk955, List.forall_mem_cons.2 ⟨chunk956, List.forall_mem_cons.2 ⟨chunk957, List.forall_mem_cons.2 ⟨chunk958, List.forall_mem_cons.2 ⟨chunk959, List.forall_mem_cons.2 ⟨chunk960, List.forall_mem_cons.2 ⟨chunk961, List.forall_mem_cons.2 ⟨chunk962, List.forall_mem_cons.2 ⟨chunk963, List.forall_mem_cons.2 ⟨chunk964, List.forall_mem_cons.2 ⟨chunk965, List.forall_mem_cons.2 ⟨chunk966, List.forall_mem_cons.2 ⟨chunk967, List.forall_mem_cons.2 ⟨chunk968, List.forall_mem_cons.2 ⟨chunk969, List.forall_mem_cons.2 ⟨chunk970, List.forall_mem_cons.2 ⟨chunk971, List.forall_mem_cons.2 ⟨chunk972, List.forall_mem_cons.2 ⟨chunk973, List.forall_mem_cons.2 ⟨chunk974, List.forall_mem_cons.2 ⟨chunk975, List.forall_mem_cons.2 ⟨chunk976, List.forall_mem_cons.2 ⟨chunk977, List.forall_mem_cons.2 ⟨chunk978, List.forall_mem_cons.2 ⟨chunk979, List.forall_mem_cons.2 ⟨chunk980, List.forall_mem_cons.2 ⟨chunk981, List.forall_mem_cons.2 ⟨chunk982, List.forall_mem_cons.2 ⟨chunk983, List.forall_mem_cons.2 ⟨chunk984, List.forall_mem_cons.2 ⟨chunk985, List.forall_mem_cons.2 ⟨chunk986, List.forall_mem_cons.2 ⟨chunk987, List.forall_mem_cons.2 ⟨chunk988, List.forall_mem_cons.2 ⟨chunk989, List.forall_mem_cons.2 ⟨chunk990, List.forall_mem_cons.2 ⟨chunk991, List.forall_mem_cons.2 ⟨chunk992, List.forall_mem_cons.2 ⟨chunk993, List.forall_mem_cons.2 ⟨chunk994, List.forall_mem_cons.2 ⟨chunk995, List.forall_mem_cons.2 ⟨chunk996, List.forall_mem_cons.2 ⟨chunk997, List.forall_mem_cons.2 ⟨chunk998, List.forall_mem_cons.2 ⟨chunk999, List.forall_mem_cons.2 ⟨chunk1000, List.forall_mem_cons.2 ⟨chunk1001, List.forall_mem_cons.2 ⟨chunk1002, List.forall_mem_cons.2 ⟨chunk1003, List.forall_mem_cons.2 ⟨chunk1004, List.forall_mem_cons.2 ⟨chunk1005, List.forall_mem_cons.2 ⟨chunk1006, List.forall_mem_cons.2 ⟨chunk1007, List.forall_mem_cons.2 ⟨chunk1008, List.forall_mem_cons.2 ⟨chunk1009, List.forall_mem_cons.2 ⟨chunk1010, List.forall_mem_cons.2 ⟨chunk1011, List.forall_mem_cons.2 ⟨chunk1012, List.forall_mem_cons.2 ⟨chunk1013, List.forall_mem_cons.2 ⟨chunk1014, List.forall_mem_cons.2 ⟨chunk1015, List.forall_mem_cons.2 ⟨chunk1016, List.forall_mem_cons.2 ⟨chunk1017, List.forall_mem_cons.2 ⟨chunk1018, List.forall_mem_cons.2 ⟨chunk1019, List.forall_mem_cons.2 ⟨chunk1020, List.forall_mem_cons.2 ⟨chunk1021, List.forall_mem_cons.2 ⟨chunk1022, List.forall_mem_cons.2 ⟨chunk1023, List.forall_mem_cons.2 ⟨chunk1024, List.forall_mem_cons.2 ⟨chunk1025, List.forall_mem_cons.2 ⟨chunk1026, List.forall_mem_cons.2 ⟨chunk1027, List.forall_mem_cons.2 ⟨chunk1028, List.forall_mem_cons.2 ⟨chunk1029, List.forall_mem_cons.2 ⟨chunk1030, List.forall_mem_cons.2 ⟨chunk1031, List.forall_mem_cons.2 ⟨chunk1032, List.forall_mem_cons.2 ⟨chunk1033, List.forall_mem_cons.2 ⟨chunk1034, List.forall_mem_cons.2 ⟨chunk1035, List.forall_mem_cons.2 ⟨chunk1036, List.forall_mem_cons.2 ⟨chunk1037, List.forall_mem_cons.2 ⟨chunk1038, List.forall_mem_cons.2 ⟨chunk1039, List.forall_mem_cons.2 ⟨chunk1040, List.forall_mem_cons.2 ⟨chunk1041, List.forall_mem_cons.2 ⟨chunk1042, List.forall_mem_cons.2 ⟨chunk1043, List.forall_mem_cons.2 ⟨chunk1044, List.forall_mem_cons.2 ⟨chunk1045, List.forall_mem_cons.2 ⟨chunk1046, List.forall_mem_cons.2 ⟨chunk1047, List.forall_mem_cons.2 ⟨chunk1048, List.forall_mem_cons.2 ⟨chunk1049, List.forall_mem_cons.2 ⟨chunk1050, List.forall_mem_cons.2 ⟨chunk1051, List.forall_mem_cons.2 ⟨chunk1052, List.forall_mem_cons.2 ⟨chunk1053, List.forall_mem_cons.2 ⟨chunk1054, List.forall_mem_cons.2 ⟨chunk1055, List.forall_mem_cons.2 ⟨chunk1056, List.forall_mem_cons.2 ⟨chunk1057, List.forall_mem_cons.2 ⟨chunk1058, List.forall_mem_cons.2 ⟨chunk1059, List.forall_mem_cons.2 ⟨chunk1060, List.forall_mem_cons.2 ⟨chunk1061, List.forall_mem_cons.2 ⟨chunk1062, List.forall_mem_cons.2 ⟨chunk1063, List.forall_mem_cons.2 ⟨chunk1064, List.forall_mem_cons.2 ⟨chunk1065, List.forall_mem_cons.2 ⟨chunk1066, List.forall_mem_cons.2 ⟨chunk1067, List.forall_mem_cons.2 ⟨chunk1068, List.forall_mem_cons.2 ⟨chunk1069, List.forall_mem_cons.2 ⟨chunk1070, List.forall_mem_cons.2 ⟨chunk1071, List.forall_mem_cons.2 ⟨chunk1072, List.forall_mem_cons.2 ⟨chunk1073, List.forall_mem_cons.2 ⟨chunk1074, List.forall_mem_cons.2 ⟨chunk1075, List.forall_mem_cons.2 ⟨chunk1076, List.forall_mem_cons.2 ⟨chunk1077, List.forall_mem_cons.2 ⟨chunk1078, List.forall_mem_cons.2 ⟨chunk1079, List.forall_mem_cons.2 ⟨chunk1080, List.forall_mem_cons.2 ⟨chunk1081, List.forall_mem_cons.2 ⟨chunk1082, List.forall_mem_cons.2 ⟨chunk1083, List.forall_mem_cons.2 ⟨chunk1084, List.forall_mem_cons.2 ⟨chunk1085, List.forall_mem_cons.2 ⟨chunk1086, List.forall_mem_cons.2 ⟨chunk1087, List.forall_mem_cons.2 ⟨chunk1088, List.forall_mem_cons.2 ⟨chunk1089, List.forall_mem_cons.2 ⟨chunk1090, List.forall_mem_cons.2 ⟨chunk1091, List.forall_mem_cons.2 ⟨chunk1092, List.forall_mem_cons.2 ⟨chunk1093, List.forall_mem_cons.2 ⟨chunk1094, List.forall_mem_cons.2 ⟨chunk1095, List.forall_mem_cons.2 ⟨chunk1096, List.forall_mem_cons.2 ⟨chunk1097, List.forall_mem_cons.2 ⟨chunk1098, List.forall_mem_cons.2 ⟨chunk1099, List.forall_mem_cons.2 ⟨chunk1100, List.forall_mem_cons.2 ⟨chunk1101, List.forall_mem_cons.2 ⟨chunk1102, List.forall_mem_cons.2 ⟨chunk1103, List.forall_mem_cons.2 ⟨chunk1104, List.forall_mem_cons.2 ⟨chunk1105, List.forall_mem_cons.2 ⟨chunk1106, List.forall_mem_cons.2 ⟨chunk1107, List.forall_mem_cons.2 ⟨chunk1108, List.forall_mem_cons.2 ⟨chunk1109, List.forall_mem_cons.2 ⟨chunk1110, List.forall_mem_cons.2 ⟨chunk1111, List.forall_mem_cons.2 ⟨chunk1112, List.forall_mem_cons.2 ⟨chunk1113, List.forall_mem_cons.2 ⟨chunk1114, List.forall_mem_cons.2 ⟨chunk1115, List.forall_mem_cons.2 ⟨chunk1116, List.forall_mem_cons.2 ⟨chunk1117, List.forall_mem_cons.2 ⟨chunk1118, List.forall_mem_cons.2 ⟨chunk1119, List.forall_mem_cons.2 ⟨chunk1120, List.forall_mem_cons.2 ⟨chunk1121, List.forall_mem_cons.2 ⟨chunk1122, List.forall_mem_cons.2 ⟨chunk1123, List.forall_mem_cons.2 ⟨chunk1124, List.forall_mem_cons.2 ⟨chunk1125, List.forall_mem_cons.2 ⟨chunk1126, List.forall_mem_cons.2 ⟨chunk1127, List.forall_mem_cons.2 ⟨chunk1128, List.forall_mem_cons.2 ⟨chunk1129, List.forall_mem_cons.2 ⟨chunk1130, List.forall_mem_cons.2 ⟨chunk1131, List.forall_mem_cons.2 ⟨chunk1132, List.forall_mem_cons.2 ⟨chunk1133, List.forall_mem_cons.2 ⟨chunk1134, List.forall_mem_cons.2 ⟨chunk1135, List.forall_mem_cons.2 ⟨chunk1136, List.forall_mem_cons.2 ⟨chunk1137, List.forall_mem_cons.2 ⟨chunk1138, List.forall_mem_cons.2 ⟨chunk1139, List.forall_mem_cons.2 ⟨chunk1140, List.forall_mem_cons.2 ⟨chunk1141, List.forall_mem_cons.2 ⟨chunk1142, List.forall_mem_cons.2 ⟨chunk1143, List.forall_mem_cons.2 ⟨chunk1144, List.forall_mem_cons.2 ⟨chunk1145, List.forall_mem_cons.2 ⟨chunk1146, List.forall_mem_cons.2 ⟨chunk1147, List.forall_mem_cons.2 ⟨chunk1148, List.forall_mem_cons.2 ⟨chunk1149, List.forall_mem_cons.2 ⟨chunk1150, List.forall_mem_cons.2 ⟨chunk1151, List.forall_mem_cons.2 ⟨chunk1152, List.forall_mem_cons.2 ⟨chunk1153, List.forall_mem_cons.2 ⟨chunk1154, List.forall_mem_cons.2 ⟨chunk1155, List.forall_mem_cons.2 ⟨chunk1156, List.forall_mem_cons.2 ⟨chunk1157, List.forall_mem_cons.2 ⟨chunk1158, List.forall_mem_cons.2 ⟨chunk1159, List.forall_mem_cons.2 ⟨chunk1160, List.forall_mem_cons.2 ⟨chunk1161, List.forall_mem_cons.2 ⟨chunk1162, List.forall_mem_cons.2 ⟨chunk1163, List.forall_mem_cons.2 ⟨chunk1164, List.forall_mem_cons.2 ⟨chunk1165, List.forall_mem_cons.2 ⟨chunk1166, List.forall_mem_cons.2 ⟨chunk1167, List.forall_mem_cons.2 ⟨chunk1168, List.forall_mem_cons.2 ⟨chunk1169, List.forall_mem_cons.2 ⟨chunk1170, List.forall_mem_cons.2 ⟨chunk1171, List.forall_mem_cons.2 ⟨chunk1172, List.forall_mem_cons.2 ⟨chunk1173, List.forall_mem_cons.2 ⟨chunk1174, List.forall_mem_cons.2 ⟨chunk1175, List.forall_mem_cons.2 ⟨chunk1176, List.forall_mem_cons.2 ⟨chunk1177, List.forall_mem_cons.2 ⟨chunk1178, List.forall_mem_cons.2 ⟨chunk1179, List.forall_mem_cons.2 ⟨chunk1180, List.forall_mem_cons.2 ⟨chunk1181, List.forall_mem_cons.2 ⟨chunk1182, List.forall_mem_cons.2 ⟨chunk1183, List.forall_mem_cons.2 ⟨chunk1184, List.forall_mem_cons.2 ⟨chunk1185, List.forall_mem_cons.2 ⟨chunk1186, List.forall_mem_cons.2 ⟨chunk1187, List.forall_mem_cons.2 ⟨chunk1188, List.forall_mem_cons.2 ⟨chunk1189, List.forall_mem_cons.2 ⟨chunk1190, List.forall_mem_cons.2 ⟨chunk1191, List.forall_mem_cons.2 ⟨chunk1192, List.forall_mem_cons.2 ⟨chunk1193, List.forall_mem_cons.2 ⟨chunk1194, List.forall_mem_cons.2 ⟨chunk1195, List.forall_mem_cons.2 ⟨chunk1196, List.forall_mem_cons.2 ⟨chunk1197, List.forall_mem_cons.2 ⟨chunk1198, List.forall_mem_cons.2 ⟨chunk1199, List.forall_mem_cons.2 ⟨chunk1200, List.forall_mem_cons.2 ⟨chunk1201, List.forall_mem_cons.2 ⟨chunk1202, List.forall_mem_cons.2 ⟨chunk1203, List.forall_mem_cons.2 ⟨chunk1204, List.forall_mem_cons.2 ⟨chunk1205, List.forall_mem_cons.2 ⟨chunk1206, List.forall_mem_cons.2 ⟨chunk1207, List.forall_mem_cons.2 ⟨chunk1208, List.forall_mem_cons.2 ⟨chunk1209, List.forall_mem_cons.2 ⟨chunk1210, List.forall_mem_cons.2 ⟨chunk1211, List.forall_mem_cons.2 ⟨chunk1212, List.forall_mem_cons.2 ⟨chunk1213, List.forall_mem_cons.2 ⟨chunk1214, List.forall_mem_cons.2 ⟨chunk1215, List.forall_mem_cons.2 ⟨chunk1216, List.forall_mem_cons.2 ⟨chunk1217, List.forall_mem_cons.2 ⟨chunk1218, List.forall_mem_cons.2 ⟨chunk1219, List.forall_mem_cons.2 ⟨chunk1220, List.forall_mem_cons.2 ⟨chunk1221, List.forall_mem_cons.2 ⟨chunk1222, List.forall_mem_cons.2 ⟨chunk1223, List.forall_mem_cons.2 ⟨chunk1224, List.forall_mem_cons.2 ⟨chunk1225, List.forall_mem_cons.2 ⟨chunk1226, List.forall_mem_cons.2 ⟨chunk1227, List.forall_mem_cons.2 ⟨chunk1228, List.forall_mem_cons.2 ⟨chunk1229, List.forall_mem_cons.2 ⟨chunk1230, List.forall_mem_cons.2 ⟨chunk1231, List.forall_mem_cons.2 ⟨chunk1232, List.forall_mem_cons.2 ⟨chunk1233, List.forall_mem_cons.2 ⟨chunk1234, List.forall_mem_cons.2 ⟨chunk1235, List.forall_mem_cons.2 ⟨chunk1236, List.forall_mem_cons.2 ⟨chunk1237, List.forall_mem_cons.2 ⟨chunk1238, List.forall_mem_cons.2 ⟨chunk1239, List.forall_mem_cons.2 ⟨chunk1240, List.forall_mem_cons.2 ⟨chunk1241, List.forall_mem_cons.2 ⟨chunk1242, List.forall_mem_cons.2 ⟨chunk1243, List.forall_mem_cons.2 ⟨chunk1244, List.forall_mem_cons.2 ⟨chunk1245, List.forall_mem_cons.2 ⟨chunk1246, List.forall_mem_cons.2 ⟨chunk1247, List.forall_mem_cons.2 ⟨chunk1248, List.forall_mem_cons.2 ⟨chunk1249, List.forall_mem_cons.2 ⟨chunk1250, List.forall_mem_cons.2 ⟨chunk1251, List.forall_mem_cons.2 ⟨chunk1252, List.forall_mem_cons.2 ⟨chunk1253, List.forall_mem_cons.2 ⟨chunk1254, List.forall_mem_cons.2 ⟨chunk1255, List.forall_mem_cons.2 ⟨chunk1256, List.forall_mem_cons.2 ⟨chunk1257, List.forall_mem_cons.2 ⟨chunk1258, List.forall_mem_cons.2 ⟨chunk1259, List.forall_mem_cons.2 ⟨chunk1260, List.forall_mem_cons.2 ⟨chunk1261, List.forall_mem_cons.2 ⟨chunk1262, List.forall_mem_cons.2 ⟨chunk1263, List.forall_mem_cons.2 ⟨chunk1264, List.forall_mem_cons.2 ⟨chunk1265, List.forall_mem_cons.2 ⟨chunk1266, List.forall_mem_cons.2 ⟨chunk1267, List.forall_mem_cons.2 ⟨chunk1268, List.forall_mem_cons.2 ⟨chunk1269, List.forall_mem_cons.2 ⟨chunk1270, List.forall_mem_cons.2 ⟨chunk1271, List.forall_mem_cons.2 ⟨chunk1272, List.forall_mem_cons.2 ⟨chunk1273, List.forall_mem_cons.2 ⟨chunk1274, List.forall_mem_cons.2 ⟨chunk1275, List.forall_mem_cons.2 ⟨chunk1276, List.forall_mem_cons.2 ⟨chunk1277, List.forall_mem_cons.2 ⟨chunk1278, List.forall_mem_cons.2 ⟨chunk1279, List.forall_mem_cons.2 ⟨chunk1280, List.forall_mem_cons.2 ⟨chunk1281, List.forall_mem_cons.2 ⟨chunk1282, List.forall_mem_cons.2 ⟨chunk1283, List.forall_mem_cons.2 ⟨chunk1284, List.forall_mem_cons.2 ⟨chunk1285, List.forall_mem_cons.2 ⟨chunk1286, List.forall_mem_cons.2 ⟨chunk1287, List.forall_mem_cons.2 ⟨chunk1288, List.forall_mem_cons.2 ⟨chunk1289, List.forall_mem_cons.2 ⟨chunk1290, List.forall_mem_cons.2 ⟨chunk1291, List.forall_mem_cons.2 ⟨chunk1292, List.forall_mem_cons.2 ⟨chunk1293, List.forall_mem_cons.2 ⟨chunk1294, List.forall_mem_cons.2 ⟨chunk1295, List.forall_mem_cons.2 ⟨chunk1296, List.forall_mem_cons.2 ⟨chunk1297, List.forall_mem_cons.2 ⟨chunk1298, List.forall_mem_cons.2 ⟨chunk1299, List.forall_mem_cons.2 ⟨chunk1300, List.forall_mem_cons.2 ⟨chunk1301, List.forall_mem_cons.2 ⟨chunk1302, List.forall_mem_cons.2 ⟨chunk1303, List.forall_mem_cons.2 ⟨chunk1304, List.forall_mem_cons.2 ⟨chunk1305, List.forall_mem_cons.2 ⟨chunk1306, List.forall_mem_cons.2 ⟨chunk1307, List.forall_mem_cons.2 ⟨chunk1308, List.forall_mem_cons.2 ⟨chunk1309, List.forall_mem_cons.2 ⟨chunk1310, List.forall_mem_cons.2 ⟨chunk1311, List.forall_mem_cons.2 ⟨chunk1312, List.forall_mem_cons.2 ⟨chunk1313, List.forall_mem_cons.2 ⟨chunk1314, List.forall_mem_cons.2 ⟨chunk1315, List.forall_mem_cons.2 ⟨chunk1316, List.forall_mem_cons.2 ⟨chunk1317, List.forall_mem_cons.2 ⟨chunk1318, List.forall_mem_cons.2 ⟨chunk1319, List.forall_mem_cons.2 ⟨chunk1320, List.forall_mem_cons.2 ⟨chunk1321, List.forall_mem_cons.2 ⟨chunk1322, List.forall_mem_cons.2 ⟨chunk1323, List.forall_mem_cons.2 ⟨chunk1324, List.forall_mem_cons.2 ⟨chunk1325, List.forall_mem_cons.2 ⟨chunk1326, List.forall_mem_cons.2 ⟨chunk1327, List.forall_mem_cons.2 ⟨chunk1328, List.forall_mem_cons.2 ⟨chunk1329, List.forall_mem_cons.2 ⟨chunk1330, List.forall_mem_cons.2 ⟨chunk1331, List.forall_mem_cons.2 ⟨chunk1332, List.forall_mem_cons.2 ⟨chunk1333, List.forall_mem_cons.2 ⟨chunk1334, List.forall_mem_cons.2 ⟨chunk1335, List.forall_mem_cons.2 ⟨chunk1336, List.forall_mem_cons.2 ⟨chunk1337, List.forall_mem_cons.2 ⟨chunk1338, List.forall_mem_cons.2 ⟨chunk1339, List.forall_mem_cons.2 ⟨chunk1340, List.forall_mem_cons.2 ⟨chunk1341, List.forall_mem_cons.2 ⟨chunk1342, List.forall_mem_cons.2 ⟨chunk1343, List.forall_mem_cons.2 ⟨chunk1344, List.forall_mem_cons.2 ⟨chunk1345, List.forall_mem_cons.2 ⟨chunk1346, List.forall_mem_cons.2 ⟨chunk1347, List.forall_mem_cons.2 ⟨chunk1348, List.forall_mem_cons.2 ⟨chunk1349, List.forall_mem_cons.2 ⟨chunk1350, List.forall_mem_cons.2 ⟨chunk1351, List.forall_mem_cons.2 ⟨chunk1352, List.forall_mem_cons.2 ⟨chunk1353, List.forall_mem_cons.2 ⟨chunk1354, List.forall_mem_cons.2 ⟨chunk1355, List.forall_mem_cons.2 ⟨chunk1356, List.forall_mem_cons.2 ⟨chunk1357, List.forall_mem_cons.2 ⟨chunk1358, List.forall_mem_cons.2 ⟨chunk1359, List.forall_mem_cons.2 ⟨chunk1360, List.forall_mem_cons.2 ⟨chunk1361, List.forall_mem_cons.2 ⟨chunk1362, List.forall_mem_cons.2 ⟨chunk1363, List.forall_mem_cons.2 ⟨chunk1364, List.forall_mem_cons.2 ⟨chunk1365, List.forall_mem_cons.2 ⟨chunk1366, List.forall_mem_cons.2 ⟨chunk1367, List.forall_mem_cons.2 ⟨chunk1368, List.forall_mem_cons.2 ⟨chunk1369, List.forall_mem_cons.2 ⟨chunk1370, List.forall_mem_cons.2 ⟨chunk1371, List.forall_mem_cons.2 ⟨chunk1372, List.forall_mem_cons.2 ⟨chunk1373, List.forall_mem_cons.2 ⟨chunk1374, List.forall_mem_cons.2 ⟨chunk1375, List.forall_mem_cons.2 ⟨chunk1376, List.forall_mem_cons.2 ⟨chunk1377, List.forall_mem_cons.2 ⟨chunk1378, List.forall_mem_cons.2 ⟨chunk1379, List.forall_mem_cons.2 ⟨chunk1380, List.forall_mem_cons.2 ⟨chunk1381, List.forall_mem_cons.2 ⟨chunk1382, List.forall_mem_cons.2 ⟨chunk1383, List.forall_mem_cons.2 ⟨chunk1384, List.forall_mem_cons.2 ⟨chunk1385, List.forall_mem_cons.2 ⟨chunk1386, List.forall_mem_cons.2 ⟨chunk1387, List.forall_mem_cons.2 ⟨chunk1388, List.forall_mem_cons.2 ⟨chunk1389, List.forall_mem_cons.2 ⟨chunk1390, List.forall_mem_cons.2 ⟨chunk1391, List.forall_mem_cons.2 ⟨chunk1392, List.forall_mem_cons.2 ⟨chunk1393, List.forall_mem_cons.2 ⟨chunk1394, List.forall_mem_cons.2 ⟨chunk1395, List.forall_mem_cons.2 ⟨chunk1396, List.forall_mem_cons.2 ⟨chunk1397, List.forall_mem_cons.2 ⟨chunk1398, List.forall_mem_cons.2 ⟨chunk1399, List.forall_mem_cons.2 ⟨chunk1400, List.forall_mem_cons.2 ⟨chunk1401, List.forall_mem_cons.2 ⟨chunk1402, List.forall_mem_cons.2 ⟨chunk1403, List.forall_mem_cons.2 ⟨chunk1404, List.forall_mem_cons.2 ⟨chunk1405, List.forall_mem_cons.2 ⟨chunk1406, List.forall_mem_cons.2 ⟨chunk1407, List.forall_mem_cons.2 ⟨chunk1408, List.forall_mem_cons.2 ⟨chunk1409, List.forall_mem_cons.2 ⟨chunk1410, List.forall_mem_cons.2 ⟨chunk1411, List.forall_mem_cons.2 ⟨chunk1412, List.forall_mem_cons.2 ⟨chunk1413, List.forall_mem_cons.2 ⟨chunk1414, List.forall_mem_cons.2 ⟨chunk1415, List.forall_mem_cons.2 ⟨chunk1416, List.forall_mem_cons.2 ⟨chunk1417, List.forall_mem_cons.2 ⟨chunk1418, List.forall_mem_cons.2 ⟨chunk1419, List.forall_mem_cons.2 ⟨chunk1420, List.forall_mem_cons.2 ⟨chunk1421, List.forall_mem_cons.2 ⟨chunk1422, List.forall_mem_cons.2 ⟨chunk1423, List.forall_mem_cons.2 ⟨chunk1424, List.forall_mem_cons.2 ⟨chunk1425, List.forall_mem_cons.2 ⟨chunk1426, List.forall_mem_cons.2 ⟨chunk1427, List.forall_mem_cons.2 ⟨chunk1428, List.forall_mem_cons.2 ⟨chunk1429, List.forall_mem_cons.2 ⟨chunk1430, List.forall_mem_cons.2 ⟨chunk1431, List.forall_mem_cons.2 ⟨chunk1432, List.forall_mem_cons.2 ⟨chunk1433, List.forall_mem_cons.2 ⟨chunk1434, List.forall_mem_cons.2 ⟨chunk1435, List.forall_mem_cons.2 ⟨chunk1436, List.forall_mem_cons.2 ⟨chunk1437, List.forall_mem_cons.2 ⟨chunk1438, List.forall_mem_cons.2 ⟨chunk1439, List.forall_mem_cons.2 ⟨chunk1440, List.forall_mem_cons.2 ⟨chunk1441, List.forall_mem_cons.2 ⟨chunk1442, List.forall_mem_cons.2 ⟨chunk1443, List.forall_mem_cons.2 ⟨chunk1444, List.forall_mem_cons.2 ⟨chunk1445, List.forall_mem_cons.2 ⟨chunk1446, List.forall_mem_cons.2 ⟨chunk1447, List.forall_mem_cons.2 ⟨chunk1448, List.forall_mem_cons.2 ⟨chunk1449, List.forall_mem_cons.2 ⟨chunk1450, List.forall_mem_cons.2 ⟨chunk1451, List.forall_mem_cons.2 ⟨chunk1452, List.forall_mem_cons.2 ⟨chunk1453, List.forall_mem_cons.2 ⟨chunk1454, List.forall_mem_cons.2 ⟨chunk1455, List.forall_mem_cons.2 ⟨chunk1456, List.forall_mem_cons.2 ⟨chunk1457, List.forall_mem_cons.2 ⟨chunk1458, List.forall_mem_cons.2 ⟨chunk1459, List.forall_mem_cons.2 ⟨chunk1460, List.forall_mem_cons.2 ⟨chunk1461, List.forall_mem_cons.2 ⟨chunk1462, List.forall_mem_cons.2 ⟨chunk1463, List.forall_mem_cons.2 ⟨chunk1464, List.forall_mem_cons.2 ⟨chunk1465, List.forall_mem_cons.2 ⟨chunk1466, List.forall_mem_cons.2 ⟨chunk1467, List.forall_mem_cons.2 ⟨chunk1468, List.forall_mem_cons.2 ⟨chunk1469, List.forall_mem_cons.2 ⟨chunk1470, List.forall_mem_cons.2 ⟨chunk1471, List.forall_mem_cons.2 ⟨chunk1472, List.forall_mem_cons.2 ⟨chunk1473, List.forall_mem_cons.2 ⟨chunk1474, List.forall_mem_cons.2 ⟨chunk1475, List.forall_mem_cons.2 ⟨chunk1476, List.forall_mem_cons.2 ⟨chunk1477, List.forall_mem_cons.2 ⟨chunk1478, List.forall_mem_cons.2 ⟨chunk1479, List.forall_mem_cons.2 ⟨chunk1480, List.forall_mem_cons.2 ⟨chunk1481, List.forall_mem_cons.2 ⟨chunk1482, List.forall_mem_cons.2 ⟨chunk1483, List.forall_mem_cons.2 ⟨chunk1484, List.forall_mem_cons.2 ⟨chunk1485, List.forall_mem_cons.2 ⟨chunk1486, List.forall_mem_cons.2 ⟨chunk1487, List.forall_mem_cons.2 ⟨chunk1488, List.forall_mem_cons.2 ⟨chunk1489, List.forall_mem_cons.2 ⟨chunk1490, List.forall_mem_cons.2 ⟨chunk1491, List.forall_mem_cons.2 ⟨chunk1492, List.forall_mem_cons.2 ⟨chunk1493, List.forall_mem_cons.2 ⟨chunk1494, List.forall_mem_cons.2 ⟨chunk1495, List.forall_mem_cons.2 ⟨chunk1496, List.forall_mem_cons.2 ⟨chunk1497, List.forall_mem_cons.2 ⟨chunk1498, List.forall_mem_cons.2 ⟨chunk1499, List.forall_mem_cons.2 ⟨chunk1500, List.forall_mem_cons.2 ⟨chunk1501, List.forall_mem_cons.2 ⟨chunk1502, List.forall_mem_cons.2 ⟨chunk1503, List.forall_mem_cons.2 ⟨chunk1504, List.forall_mem_cons.2 ⟨chunk1505, List.forall_mem_cons.2 ⟨chunk1506, List.forall_mem_cons.2 ⟨chunk1507, List.forall_mem_cons.2 ⟨chunk1508, List.forall_mem_cons.2 ⟨chunk1509, List.forall_mem_cons.2 ⟨chunk1510, List.forall_mem_cons.2 ⟨chunk1511, List.forall_mem_cons.2 ⟨chunk1512, List.forall_mem_cons.2 ⟨chunk1513, List.forall_mem_cons.2 ⟨chunk1514, List.forall_mem_cons.2 ⟨chunk1515, List.forall_mem_cons.2 ⟨chunk1516, List.forall_mem_cons.2 ⟨chunk1517, List.forall_mem_cons.2 ⟨chunk1518, List.forall_mem_cons.2 ⟨chunk1519, List.forall_mem_cons.2 ⟨chunk1520, List.forall_mem_cons.2 ⟨chunk1521, List.forall_mem_cons.2 ⟨chunk1522, List.forall_mem_cons.2 ⟨chunk1523, List.forall_mem_cons.2 ⟨chunk1524, List.forall_mem_cons.2 ⟨chunk1525, List.forall_mem_cons.2 ⟨chunk1526, List.forall_mem_cons.2 ⟨chunk1527, List.forall_mem_cons.2 ⟨chunk1528, List.forall_mem_cons.2 ⟨chunk1529, List.forall_mem_cons.2 ⟨chunk1530, List.forall_mem_cons.2 ⟨chunk1531, List.forall_mem_cons.2 ⟨chunk1532, List.forall_mem_cons.2 ⟨chunk1533, List.forall_mem_cons.2 ⟨chunk1534, List.forall_mem_cons.2 ⟨chunk1535, List.forall_mem_cons.2 ⟨chunk1536, List.forall_mem_cons.2 ⟨chunk1537, List.forall_mem_cons.2 ⟨chunk1538, List.forall_mem_cons.2 ⟨chunk1539, List.forall_mem_cons.2 ⟨chunk1540, List.forall_mem_cons.2 ⟨chunk1541, List.forall_mem_cons.2 ⟨chunk1542, List.forall_mem_cons.2 ⟨chunk1543, List.forall_mem_cons.2 ⟨chunk1544, List.forall_mem_cons.2 ⟨chunk1545, List.forall_mem_cons.2 ⟨chunk1546, List.forall_mem_cons.2 ⟨chunk1547, List.forall_mem_cons.2 ⟨chunk1548, List.forall_mem_cons.2 ⟨chunk1549, List.forall_mem_cons.2 ⟨chunk1550, List.forall_mem_cons.2 ⟨chunk1551, List.forall_mem_cons.2 ⟨chunk1552, List.forall_mem_cons.2 ⟨chunk1553, List.forall_mem_cons.2 ⟨chunk1554, List.forall_mem_cons.2 ⟨chunk1555, List.forall_mem_cons.2 ⟨chunk1556, List.forall_mem_cons.2 ⟨chunk1557, List.forall_mem_cons.2 ⟨chunk1558, List.forall_mem_cons.2 ⟨chunk1559, List.forall_mem_cons.2 ⟨chunk1560, List.forall_mem_cons.2 ⟨chunk1561, List.forall_mem_cons.2 ⟨chunk1562, List.forall_mem_cons.2 ⟨chunk1563, List.forall_mem_cons.2 ⟨chunk1564, List.forall_mem_cons.2 ⟨chunk1565, List.forall_mem_cons.2 ⟨chunk1566, List.forall_mem_cons.2 ⟨chunk1567, List.forall_mem_cons.2 ⟨chunk1568, List.forall_mem_cons.2 ⟨chunk1569, List.forall_mem_cons.2 ⟨chunk1570, List.forall_mem_cons.2 ⟨chunk1571, List.forall_mem_cons.2 ⟨chunk1572, List.forall_mem_cons.2 ⟨chunk1573, List.forall_mem_cons.2 ⟨chunk1574, List.forall_mem_cons.2 ⟨chunk1575, List.forall_mem_cons.2 ⟨chunk1576, List.forall_mem_cons.2 ⟨chunk1577, List.forall_mem_cons.2 ⟨chunk1578, List.forall_mem_cons.2 ⟨chunk1579, List.forall_mem_cons.2 ⟨chunk1580, List.forall_mem_cons.2 ⟨chunk1581, List.forall_mem_cons.2 ⟨chunk1582, List.forall_mem_cons.2 ⟨chunk1583, List.forall_mem_cons.2 ⟨chunk1584, List.forall_mem_cons.2 ⟨chunk1585, List.forall_mem_cons.2 ⟨chunk1586, List.forall_mem_cons.2 ⟨chunk1587, List.forall_mem_cons.2 ⟨chunk1588, List.forall_mem_cons.2 ⟨chunk1589, List.forall_mem_cons.2 ⟨chunk1590, List.forall_mem_cons.2 ⟨chunk1591, List.forall_mem_cons.2 ⟨chunk1592, List.forall_mem_cons.2 ⟨chunk1593, List.forall_mem_cons.2 ⟨chunk1594, List.forall_mem_cons.2 ⟨chunk1595, List.forall_mem_cons.2 ⟨chunk1596, List.forall_mem_cons.2 ⟨chunk1597, List.forall_mem_cons.2 ⟨chunk1598, List.forall_mem_cons.2 ⟨chunk1599, List.forall_mem_cons.2 ⟨chunk1600, List.forall_mem_cons.2 ⟨chunk1601, List.forall_mem_cons.2 ⟨chunk1602, List.forall_mem_cons.2 ⟨chunk1603, List.forall_mem_cons.2 ⟨chunk1604, List.forall_mem_cons.2 ⟨chunk1605, List.forall_mem_cons.2 ⟨chunk1606, List.forall_mem_cons.2 ⟨chunk1607, List.forall_mem_cons.2 ⟨chunk1608, List.forall_mem_cons.2 ⟨chunk1609, List.forall_mem_cons.2 ⟨chunk1610, List.forall_mem_cons.2 ⟨chunk1611, List.forall_mem_cons.2 ⟨chunk1612, List.forall_mem_cons.2 ⟨chunk1613, List.forall_mem_cons.2 ⟨chunk1614, List.forall_mem_cons.2 ⟨chunk1615, List.forall_mem_cons.2 ⟨chunk1616, List.forall_mem_cons.2 ⟨chunk1617, List.forall_mem_cons.2 ⟨chunk1618, List.forall_mem_cons.2 ⟨chunk1619, List.forall_mem_cons.2 ⟨chunk1620, List.forall_mem_cons.2 ⟨chunk1621, List.forall_mem_cons.2 ⟨chunk1622, List.forall_mem_cons.2 ⟨chunk1623, List.forall_mem_cons.2 ⟨chunk1624, List.forall_mem_cons.2 ⟨chunk1625, List.forall_mem_cons.2 ⟨chunk1626, List.forall_mem_cons.2 ⟨chunk1627, List.forall_mem_cons.2 ⟨chunk1628, List.forall_mem_cons.2 ⟨chunk1629, List.forall_mem_cons.2 ⟨chunk1630, List.forall_mem_cons.2 ⟨chunk1631, List.forall_mem_cons.2 ⟨chunk1632, List.forall_mem_cons.2 ⟨chunk1633, List.forall_mem_cons.2 ⟨chunk1634, List.forall_mem_cons.2 ⟨chunk1635, List.forall_mem_cons.2 ⟨chunk1636, List.forall_mem_cons.2 ⟨chunk1637, List.forall_mem_cons.2 ⟨chunk1638, List.forall_mem_cons.2 ⟨chunk1639, List.forall_mem_cons.2 ⟨chunk1640, List.forall_mem_cons.2 ⟨chunk1641, List.forall_mem_cons.2 ⟨chunk1642, List.forall_mem_cons.2 ⟨chunk1643, List.forall_mem_cons.2 ⟨chunk1644, List.forall_mem_cons.2 ⟨chunk1645, List.forall_mem_cons.2 ⟨chunk1646, List.forall_mem_cons.2 ⟨chunk1647, List.forall_mem_cons.2 ⟨chunk1648, List.forall_mem_cons.2 ⟨chunk1649, List.forall_mem_cons.2 ⟨chunk1650, List.forall_mem_cons.2 ⟨chunk1651, List.forall_mem_cons.2 ⟨chunk1652, List.forall_mem_cons.2 ⟨chunk1653, List.forall_mem_cons.2 ⟨chunk1654, List.forall_mem_cons.2 ⟨chunk1655, List.forall_mem_cons.2 ⟨chunk1656, List.forall_mem_cons.2 ⟨chunk1657, List.forall_mem_cons.2 ⟨chunk1658, List.forall_mem_cons.2 ⟨chunk1659, List.forall_mem_cons.2 ⟨chunk1660, List.forall_mem_cons.2 ⟨chunk1661, List.forall_mem_cons.2 ⟨chunk1662, List.forall_mem_cons.2 ⟨chunk1663, List.forall_mem_cons.2 ⟨chunk1664, List.forall_mem_cons.2 ⟨chunk1665, List.forall_mem_cons.2 ⟨chunk1666, List.forall_mem_cons.2 ⟨chunk1667, List.forall_mem_cons.2 ⟨chunk1668, List.forall_mem_cons.2 ⟨chunk1669, List.forall_mem_cons.2 ⟨chunk1670, List.forall_mem_cons.2 ⟨chunk1671, List.forall_mem_cons.2 ⟨chunk1672, List.forall_mem_cons.2 ⟨chunk1673, List.forall_mem_cons.2 ⟨chunk1674, List.forall_mem_cons.2 ⟨chunk1675, List.forall_mem_cons.2 ⟨chunk1676, List.forall_mem_cons.2 ⟨chunk1677, List.forall_mem_cons.2 ⟨chunk1678, List.forall_mem_cons.2 ⟨chunk1679, List.forall_mem_cons.2 ⟨chunk1680, List.forall_mem_cons.2 ⟨chunk1681, List.forall_mem_cons.2 ⟨chunk1682, List.forall_mem_cons.2 ⟨chunk1683, List.forall_mem_cons.2 ⟨chunk1684, List.forall_mem_cons.2 ⟨chunk1685, List.forall_mem_cons.2 ⟨chunk1686, List.forall_mem_cons.2 ⟨chunk1687, List.forall_mem_cons.2 ⟨chunk1688, List.forall_mem_cons.2 ⟨chunk1689, List.forall_mem_cons.2 ⟨chunk1690, List.forall_mem_cons.2 ⟨chunk1691, List.forall_mem_cons.2 ⟨chunk1692, List.forall_mem_cons.2 ⟨chunk1693, List.forall_mem_cons.2 ⟨chunk1694, List.forall_mem_cons.2 ⟨chunk1695, List.forall_mem_cons.2 ⟨chunk1696, List.forall_mem_cons.2 ⟨chunk1697, List.forall_mem_cons.2 ⟨chunk1698, List.forall_mem_cons.2 ⟨chunk1699, List.forall_mem_cons.2 ⟨chunk1700, List.forall_mem_cons.2 ⟨chunk1701, List.forall_mem_cons.2 ⟨chunk1702, List.forall_mem_cons.2 ⟨chunk1703, List.forall_mem_cons.2 ⟨chunk1704, List.forall_mem_cons.2 ⟨chunk1705, List.forall_mem_cons.2 ⟨chunk1706, List.forall_mem_cons.2 ⟨chunk1707, List.forall_mem_cons.2 ⟨chunk1708, List.forall_mem_cons.2 ⟨chunk1709, List.forall_mem_cons.2 ⟨chunk1710, List.forall_mem_cons.2 ⟨chunk1711, List.forall_mem_cons.2 ⟨chunk1712, List.forall_mem_cons.2 ⟨chunk1713, List.forall_mem_cons.2 ⟨chunk1714, List.forall_mem_cons.2 ⟨chunk1715, List.forall_mem_cons.2 ⟨chunk1716, List.forall_mem_cons.2 ⟨chunk1717, List.forall_mem_cons.2 ⟨chunk1718, List.forall_mem_cons.2 ⟨chunk1719, List.forall_mem_cons.2 ⟨chunk1720, List.forall_mem_cons.2 ⟨chunk1721, List.forall_mem_cons.2 ⟨chunk1722, List.forall_mem_cons.2 ⟨chunk1723, List.forall_mem_cons.2 ⟨chunk1724, List.forall_mem_cons.2 ⟨chunk1725, List.forall_mem_cons.2 ⟨chunk1726, List.forall_mem_cons.2 ⟨chunk1727, List.forall_mem_cons.2 ⟨chunk1728, List.forall_mem_cons.2 ⟨chunk1729, List.forall_mem_cons.2 ⟨chunk1730, List.forall_mem_cons.2 ⟨chunk1731, List.forall_mem_cons.2 ⟨chunk1732, List.forall_mem_cons.2 ⟨chunk1733, List.forall_mem_cons.2 ⟨chunk1734, List.forall_mem_cons.2 ⟨chunk1735, List.forall_mem_cons.2 ⟨chunk1736, List.forall_mem_cons.2 ⟨chunk1737, List.forall_mem_cons.2 ⟨chunk1738, List.forall_mem_cons.2 ⟨chunk1739, List.forall_mem_cons.2 ⟨chunk1740, List.forall_mem_cons.2 ⟨chunk1741, List.forall_mem_cons.2 ⟨chunk1742, List.forall_mem_cons.2 ⟨chunk1743, List.forall_mem_cons.2 ⟨chunk1744, List.forall_mem_cons.2 ⟨chunk1745, List.forall_mem_cons.2 ⟨chunk1746, List.forall_mem_cons.2 ⟨chunk1747, List.forall_mem_cons.2 ⟨chunk1748, List.forall_mem_cons.2 ⟨chunk1749, List.forall_mem_cons.2 ⟨chunk1750, List.forall_mem_cons.2 ⟨chunk1751, List.forall_mem_cons.2 ⟨chunk1752, List.forall_mem_cons.2 ⟨chunk1753, List.forall_mem_cons.2 ⟨chunk1754, List.forall_mem_cons.2 ⟨chunk1755, List.forall_mem_cons.2 ⟨chunk1756, List.forall_mem_cons.2 ⟨chunk1757, List.forall_mem_cons.2 ⟨chunk1758, List.forall_mem_cons.2 ⟨chunk1759, List.forall_mem_cons.2 ⟨chunk1760, List.forall_mem_cons.2 ⟨chunk1761, List.forall_mem_cons.2 ⟨chunk1762, List.forall_mem_cons.2 ⟨chunk1763, List.forall_mem_cons.2 ⟨chunk1764, List.forall_mem_cons.2 ⟨chunk1765, List.forall_mem_cons.2 ⟨chunk1766, List.forall_mem_cons.2 ⟨chunk1767, List.forall_mem_cons.2 ⟨chunk1768, List.forall_mem_cons.2 ⟨chunk1769, List.forall_mem_cons.2 ⟨chunk1770, List.forall_mem_cons.2 ⟨chunk1771, List.forall_mem_cons.2 ⟨chunk1772, List.forall_mem_cons.2 ⟨chunk1773, List.forall_mem_cons.2 ⟨chunk1774, List.forall_mem_cons.2 ⟨chunk1775, List.forall_mem_cons.2 ⟨chunk1776, List.forall_mem_cons.2 ⟨chunk1777, List.forall_mem_cons.2 ⟨chunk1778, List.forall_mem_cons.2 ⟨chunk1779, List.forall_mem_cons.2 ⟨chunk1780, List.forall_mem_cons.2 ⟨chunk1781, List.forall_mem_cons.2 ⟨chunk1782, List.forall_mem_cons.2 ⟨chunk1783, List.forall_mem_cons.2 ⟨chunk1784, List.forall_mem_cons.2 ⟨chunk1785, List.forall_mem_cons.2 ⟨chunk1786, List.forall_mem_cons.2 ⟨chunk1787, List.forall_mem_cons.2 ⟨chunk1788, List.forall_mem_cons.2 ⟨chunk1789, List.forall_mem_cons.2 ⟨chunk1790, List.forall_mem_cons.2 ⟨chunk1791, List.forall_mem_cons.2 ⟨chunk1792, List.forall_mem_cons.2 ⟨chunk1793, List.forall_mem_cons.2 ⟨chunk1794, List.forall_mem_cons.2 ⟨chunk1795, List.forall_mem_cons.2 ⟨chunk1796, List.forall_mem_cons.2 ⟨chunk1797, List.forall_mem_cons.2 ⟨chunk1798, List.forall_mem_cons.2 ⟨chunk1799, List.forall_mem_cons.2 ⟨chunk1800, List.forall_mem_cons.2 ⟨chunk1801, List.forall_mem_cons.2 ⟨chunk1802, List.forall_mem_cons.2 ⟨chunk1803, List.forall_mem_cons.2 ⟨chunk1804, List.forall_mem_cons.2 ⟨chunk1805, List.forall_mem_cons.2 ⟨chunk1806, List.forall_mem_cons.2 ⟨chunk1807, List.forall_mem_cons.2 ⟨chunk1808, List.forall_mem_cons.2 ⟨chunk1809, List.forall_mem_cons.2 ⟨chunk1810, List.forall_mem_cons.2 ⟨chunk1811, List.forall_mem_cons.2 ⟨chunk1812, List.forall_mem_cons.2 ⟨chunk1813, List.forall_mem_cons.2 ⟨chunk1814, List.forall_mem_cons.2 ⟨chunk1815, List.forall_mem_cons.2 ⟨chunk1816, List.forall_mem_cons.2 ⟨chunk1817, List.forall_mem_cons.2 ⟨chunk1818, List.forall_mem_cons.2 ⟨chunk1819, List.forall_mem_cons.2 ⟨chunk1820, List.forall_mem_cons.2 ⟨chunk1821, List.forall_mem_cons.2 ⟨chunk1822, List.forall_mem_cons.2 ⟨chunk1823, List.forall_mem_cons.2 ⟨chunk1824, List.forall_mem_cons.2 ⟨chunk1825, List.forall_mem_cons.2 ⟨chunk1826, List.forall_mem_cons.2 ⟨chunk1827, List.forall_mem_cons.2 ⟨chunk1828, List.forall_mem_cons.2 ⟨chunk1829, List.forall_mem_cons.2 ⟨chunk1830, List.forall_mem_cons.2 ⟨chunk1831, List.forall_mem_cons.2 ⟨chunk1832, List.forall_mem_cons.2 ⟨chunk1833, List.forall_mem_cons.2 ⟨chunk1834, List.forall_mem_cons.2 ⟨chunk1835, List.forall_mem_cons.2 ⟨chunk1836, List.forall_mem_cons.2 ⟨chunk1837, List.forall_mem_cons.2 ⟨chunk1838, List.forall_mem_cons.2 ⟨chunk1839, List.forall_mem_cons.2 ⟨chunk1840, List.forall_mem_cons.2 ⟨chunk1841, List.forall_mem_cons.2 ⟨chunk1842, List.forall_mem_cons.2 ⟨chunk1843, List.forall_mem_cons.2 ⟨chunk1844, List.forall_mem_cons.2 ⟨chunk1845, List.forall_mem_cons.2 ⟨chunk1846, List.forall_mem_cons.2 ⟨chunk1847, List.forall_mem_cons.2 ⟨chunk1848, List.forall_mem_cons.2 ⟨chunk1849, List.forall_mem_cons.2 ⟨chunk1850, List.forall_mem_cons.2 ⟨chunk1851, List.forall_mem_cons.2 ⟨chunk1852, List.forall_mem_cons.2 ⟨chunk1853, List.forall_mem_cons.2 ⟨chunk1854, List.forall_mem_cons.2 ⟨chunk1855, List.forall_mem_cons.2 ⟨chunk1856, List.forall_mem_cons.2 ⟨chunk1857, List.forall_mem_cons.2 ⟨chunk1858, List.forall_mem_cons.2 ⟨chunk1859, List.forall_mem_cons.2 ⟨chunk1860, List.forall_mem_cons.2 ⟨chunk1861, List.forall_mem_cons.2 ⟨chunk1862, List.forall_mem_cons.2 ⟨chunk1863, List.forall_mem_cons.2 ⟨chunk1864, List.forall_mem_cons.2 ⟨chunk1865, List.forall_mem_cons.2 ⟨chunk1866, List.forall_mem_cons.2 ⟨chunk1867, List.forall_mem_cons.2 ⟨chunk1868, List.forall_mem_cons.2 ⟨chunk1869, List.forall_mem_cons.2 ⟨chunk1870, List.forall_mem_cons.2 ⟨chunk1871, List.forall_mem_cons.2 ⟨chunk1872, List.forall_mem_cons.2 ⟨chunk1873, List.forall_mem_cons.2 ⟨chunk1874, List.forall_mem_cons.2 ⟨chunk1875, List.forall_mem_cons.2 ⟨chunk1876, List.forall_mem_cons.2 ⟨chunk1877, List.forall_mem_cons.2 ⟨chunk1878, List.forall_mem_cons.2 ⟨chunk1879, List.forall_mem_cons.2 ⟨chunk1880, List.forall_mem_cons.2 ⟨chunk1881, List.forall_mem_cons.2 ⟨chunk1882, List.forall_mem_cons.2 ⟨chunk1883, List.forall_mem_cons.2 ⟨chunk1884, List.forall_mem_cons.2 ⟨chunk1885, List.forall_mem_cons.2 ⟨chunk1886, List.forall_mem_cons.2 ⟨chunk1887, List.forall_mem_cons.2 ⟨chunk1888, List.forall_mem_cons.2 ⟨chunk1889, List.forall_mem_cons.2 ⟨chunk1890, List.forall_mem_cons.2 ⟨chunk1891, List.forall_mem_cons.2 ⟨chunk1892, List.forall_mem_cons.2 ⟨chunk1893, List.forall_mem_cons.2 ⟨chunk1894, List.forall_mem_cons.2 ⟨chunk1895, List.forall_mem_cons.2 ⟨chunk1896, List.forall_mem_cons.2 ⟨chunk1897, List.forall_mem_cons.2 ⟨chunk1898, List.forall_mem_cons.2 ⟨chunk1899, List.forall_mem_cons.2 ⟨chunk1900, List.forall_mem_cons.2 ⟨chunk1901, List.forall_mem_cons.2 ⟨chunk1902, List.forall_mem_cons.2 ⟨chunk1903, List.forall_mem_cons.2 ⟨chunk1904, List.forall_mem_cons.2 ⟨chunk1905, List.forall_mem_cons.2 ⟨chunk1906, List.forall_mem_cons.2 ⟨chunk1907, List.forall_mem_cons.2 ⟨chunk1908, List.forall_mem_cons.2 ⟨chunk1909, List.forall_mem_cons.2 ⟨chunk1910, List.forall_mem_cons.2 ⟨chunk1911, List.forall_mem_cons.2 ⟨chunk1912, List.forall_mem_cons.2 ⟨chunk1913, List.forall_mem_cons.2 ⟨chunk1914, List.forall_mem_cons.2 ⟨chunk1915, List.forall_mem_cons.2 ⟨chunk1916, List.forall_mem_cons.2 ⟨chunk1917, List.forall_mem_cons.2 ⟨chunk1918, List.forall_mem_cons.2 ⟨chunk1919, List.forall_mem_cons.2 ⟨chunk1920, List.forall_mem_cons.2 ⟨chunk1921, List.forall_mem_cons.2 ⟨chunk1922, List.forall_mem_cons.2 ⟨chunk1923, List.forall_mem_cons.2 ⟨chunk1924, List.forall_mem_cons.2 ⟨chunk1925, List.forall_mem_cons.2 ⟨chunk1926, List.forall_mem_cons.2 ⟨chunk1927, List.forall_mem_cons.2 ⟨chunk1928, List.forall_mem_cons.2 ⟨chunk1929, List.forall_mem_cons.2 ⟨chunk1930, List.forall_mem_cons.2 ⟨chunk1931, List.forall_mem_cons.2 ⟨chunk1932, List.forall_mem_cons.2 ⟨chunk1933, List.forall_mem_cons.2 ⟨chunk1934, List.forall_mem_cons.2 ⟨chunk1935, List.forall_mem_cons.2 ⟨chunk1936, List.forall_mem_cons.2 ⟨chunk1937, List.forall_mem_cons.2 ⟨chunk1938, List.forall_mem_cons.2 ⟨chunk1939, List.forall_mem_cons.2 ⟨chunk1940, List.forall_mem_cons.2 ⟨chunk1941, List.forall_mem_cons.2 ⟨chunk1942, List.forall_mem_cons.2 ⟨chunk1943, List.forall_mem_cons.2 ⟨chunk1944, List.forall_mem_cons.2 ⟨chunk1945, List.forall_mem_cons.2 ⟨chunk1946, List.forall_mem_cons.2 ⟨chunk1947, List.forall_mem_cons.2 ⟨chunk1948, List.forall_mem_cons.2 ⟨chunk1949, List.forall_mem_cons.2 ⟨chunk1950, List.forall_mem_cons.2 ⟨chunk1951, List.forall_mem_cons.2 ⟨chunk1952, List.forall_mem_cons.2 ⟨chunk1953, List.forall_mem_cons.2 ⟨chunk1954, List.forall_mem_cons.2 ⟨chunk1955, List.forall_mem_cons.2 ⟨chunk1956, List.forall_mem_cons.2 ⟨chunk1957, List.forall_mem_cons.2 ⟨chunk1958, List.forall_mem_cons.2 ⟨chunk1959, List.forall_mem_cons.2 ⟨chunk1960, List.forall_mem_cons.2 ⟨chunk1961, List.forall_mem_cons.2 ⟨chunk1962, List.forall_mem_cons.2 ⟨chunk1963, List.forall_mem_cons.2 ⟨chunk1964, List.forall_mem_cons.2 ⟨chunk1965, List.forall_mem_cons.2 ⟨chunk1966, List.forall_mem_cons.2 ⟨chunk1967, List.forall_mem_cons.2 ⟨chunk1968, List.forall_mem_cons.2 ⟨chunk1969, List.forall_mem_cons.2 ⟨chunk1970, List.forall_mem_cons.2 ⟨chunk1971, List.forall_mem_cons.2 ⟨chunk1972, List.forall_mem_cons.2 ⟨chunk1973, List.forall_mem_cons.2 ⟨chunk1974, List.forall_mem_cons.2 ⟨chunk1975, List.forall_mem_cons.2 ⟨chunk1976, List.forall_mem_cons.2 ⟨chunk1977, List.forall_mem_cons.2 ⟨chunk1978, List.forall_mem_cons.2 ⟨chunk1979, List.forall_mem_cons.2 ⟨chunk1980, List.forall_mem_cons.2 ⟨chunk1981, List.forall_mem_cons.2 ⟨chunk1982, List.forall_mem_cons.2 ⟨chunk1983, List.forall_mem_cons.2 ⟨chunk1984, List.forall_mem_cons.2 ⟨chunk1985, List.forall_mem_cons.2 ⟨chunk1986, List.forall_mem_cons.2 ⟨chunk1987, List.forall_mem_cons.2 ⟨chunk1988, List.forall_mem_cons.2 ⟨chunk1989, List.forall_mem_cons.2 ⟨chunk1990, List.forall_mem_cons.2 ⟨chunk1991, List.forall_mem_cons.2 ⟨chunk1992, List.forall_mem_cons.2 ⟨chunk1993, List.forall_mem_cons.2 ⟨chunk1994, List.forall_mem_cons.2 ⟨chunk1995, List.forall_mem_cons.2 ⟨chunk1996, List.forall_mem_cons.2 ⟨chunk1997, List.forall_mem_cons.2 ⟨chunk1998, List.forall_mem_cons.2 ⟨chunk1999, List.forall_mem_cons.2 ⟨chunk2000, List.forall_mem_cons.2 ⟨chunk2001, List.forall_mem_cons.2 ⟨chunk2002, List.forall_mem_cons.2 ⟨chunk2003, List.forall_mem_cons.2 ⟨chunk2004, List.forall_mem_cons.2 ⟨chunk2005, List.forall_mem_cons.2 ⟨chunk2006, List.forall_mem_cons.2 ⟨chunk2007, List.forall_mem_cons.2 ⟨chunk2008, List.forall_mem_cons.2 ⟨chunk2009, List.forall_mem_cons.2 ⟨chunk2010, List.forall_mem_cons.2 ⟨chunk2011, List.forall_mem_cons.2 ⟨chunk2012, List.forall_mem_cons.2 ⟨chunk2013, List.forall_mem_cons.2 ⟨chunk2014, List.forall_mem_cons.2 ⟨chunk2015, List.forall_mem_cons.2 ⟨chunk2016, List.forall_mem_cons.2 ⟨chunk2017, List.forall_mem_cons.2 ⟨chunk2018, List.forall_mem_cons.2 ⟨chunk2019, List.forall_mem_cons.2 ⟨chunk2020, List.forall_mem_cons.2 ⟨chunk2021, List.forall_mem_cons.2 ⟨chunk2022, List.forall_mem_cons.2 ⟨chunk2023, List.forall_mem_cons.2 ⟨chunk2024, List.forall_mem_cons.2 ⟨chunk2025, List.forall_mem_cons.2 ⟨chunk2026, List.forall_mem_cons.2 ⟨chunk2027, List.forall_mem_cons.2 ⟨chunk2028, List.forall_mem_cons.2 ⟨chunk2029, List.forall_mem_cons.2 ⟨chunk2030, List.forall_mem_cons.2 ⟨chunk2031, List.forall_mem_cons.2 ⟨chunk2032, List.forall_mem_cons.2 ⟨chunk2033, List.forall_mem_cons.2 ⟨chunk2034, List.forall_mem_cons.2 ⟨chunk2035, List.forall_mem_cons.2 ⟨chunk2036, List.forall_mem_cons.2 ⟨chunk2037, List.forall_mem_cons.2 ⟨chunk2038, List.forall_mem_cons.2 ⟨chunk2039, List.forall_mem_cons.2 ⟨chunk2040, List.forall_mem_cons.2 ⟨chunk2041, List.forall_mem_cons.2 ⟨chunk2042, List.forall_mem_cons.2 ⟨chunk2043, List.forall_mem_cons.2 ⟨chunk2044, List.forall_mem_cons.2 ⟨chunk2045, List.forall_mem_cons.2 ⟨chunk2046, List.forall_mem_cons.2 ⟨chunk2047, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem Q_of_length (b : List Bool) (hb : b.length = 17) (hne : b ≠ List.replicate 17 true) :
    Q b := by
  have hp : (b.take 11).length = 11 := by simp [hb]
  have hs : (b.drop 11).length = 6 := by simp [hb]
  have h1 : b.take 11 ∈ allBits 11 := by have := mem_allBits (b.take 11); rwa [hp] at this
  have h2 : b.drop 11 ∈ allBits 6 := by have := mem_allBits (b.drop 11); rwa [hs] at this
  have h := all_chunks (b.take 11) h1 (b.drop 11) h2
  rw [List.take_append_drop] at h
  exact h hne

theorem ofBits_replicate : (ofBits (List.replicate 17 true) : Finset (Fin 17)) = Finset.univ := by
  decide +kernel

theorem dist_lt (x y : Fin 17) : G.dist x y < 4 := by
  rw [dist_eq]; have := D_le x y; omega

theorem not_isMResolving (W : Finset (Fin 17)) (hW : W ≠ Finset.univ) : ¬ IsMResolving G W := by
  set b := List.ofFn (fun i : Fin 17 => decide (i ∈ W)) with hbdef
  have hWb : W = ofBits b := eq_ofBits W
  have hb : b.length = 17 := by simp [hbdef]
  have hne : b ≠ List.replicate 17 true := by
    intro h; apply hW; rw [hWb, h, ofBits_replicate]
  obtain ⟨u, v, huv, h⟩ := Q_of_length b hb hne
  rw [hWb]
  exact not_isMResolving_of_counts G _ u v huv 4 dist_lt (by simpa only [dist_eq] using h)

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
