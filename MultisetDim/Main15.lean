module

public import MultisetDim.Graph15
public import MultisetDim.Counting

@[expose] public section

/-!
# No proper subset of `V(G)` is m-resolving, so `mdim G = 15`

Each subset `W` is written as a bit list `p ++ s` with `p` of length 9 and `s` of length 6. For every prefix `p`
a kernel computation finds, for each `s`, two distinct vertices with the same number of landmarks
at each distance.
-/

set_option linter.unusedSectionVars false

namespace MultisetDim.Graph15

/-- Two distinct vertices have the same distance counts towards `ofBits b`. -/
def Q (b : List Bool) : Prop := ∃ u v : Fin 15, u ≠ v ∧ ∀ d < 4,
  ((ofBits b : Finset (Fin 15)).filter (fun w => D u w = d)).card =
  ((ofBits b : Finset (Fin 15)).filter (fun w => D v w = d)).card

instance (b : List Bool) : Decidable (Q b) := by unfold Q; infer_instance

/-- The predicate checked for each prefix. -/
def R (p : List Bool) : Prop := ∀ s ∈ allBits 6, p ++ s ≠ List.replicate 15 true → Q (p ++ s)

instance (p : List Bool) : Decidable (R p) := by unfold R; infer_instance

theorem chunk0 : R [false, false, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk1 : R [true, false, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk2 : R [false, true, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk3 : R [true, true, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk4 : R [false, false, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk5 : R [true, false, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk6 : R [false, true, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk7 : R [true, true, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk8 : R [false, false, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk9 : R [true, false, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk10 : R [false, true, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk11 : R [true, true, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk12 : R [false, false, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk13 : R [true, false, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk14 : R [false, true, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk15 : R [true, true, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk16 : R [false, false, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk17 : R [true, false, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk18 : R [false, true, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk19 : R [true, true, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk20 : R [false, false, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk21 : R [true, false, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk22 : R [false, true, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk23 : R [true, true, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk24 : R [false, false, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk25 : R [true, false, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk26 : R [false, true, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk27 : R [true, true, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk28 : R [false, false, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk29 : R [true, false, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk30 : R [false, true, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk31 : R [true, true, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk32 : R [false, false, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk33 : R [true, false, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk34 : R [false, true, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk35 : R [true, true, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk36 : R [false, false, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk37 : R [true, false, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk38 : R [false, true, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk39 : R [true, true, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk40 : R [false, false, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk41 : R [true, false, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk42 : R [false, true, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk43 : R [true, true, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk44 : R [false, false, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk45 : R [true, false, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk46 : R [false, true, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk47 : R [true, true, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk48 : R [false, false, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk49 : R [true, false, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk50 : R [false, true, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk51 : R [true, true, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk52 : R [false, false, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk53 : R [true, false, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk54 : R [false, true, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk55 : R [true, true, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk56 : R [false, false, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk57 : R [true, false, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk58 : R [false, true, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk59 : R [true, true, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk60 : R [false, false, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk61 : R [true, false, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk62 : R [false, true, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk63 : R [true, true, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk64 : R [false, false, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk65 : R [true, false, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk66 : R [false, true, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk67 : R [true, true, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk68 : R [false, false, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk69 : R [true, false, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk70 : R [false, true, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk71 : R [true, true, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk72 : R [false, false, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk73 : R [true, false, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk74 : R [false, true, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk75 : R [true, true, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk76 : R [false, false, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk77 : R [true, false, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk78 : R [false, true, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk79 : R [true, true, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk80 : R [false, false, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk81 : R [true, false, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk82 : R [false, true, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk83 : R [true, true, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk84 : R [false, false, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk85 : R [true, false, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk86 : R [false, true, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk87 : R [true, true, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk88 : R [false, false, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk89 : R [true, false, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk90 : R [false, true, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk91 : R [true, true, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk92 : R [false, false, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk93 : R [true, false, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk94 : R [false, true, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk95 : R [true, true, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk96 : R [false, false, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk97 : R [true, false, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk98 : R [false, true, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk99 : R [true, true, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk100 : R [false, false, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk101 : R [true, false, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk102 : R [false, true, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk103 : R [true, true, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk104 : R [false, false, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk105 : R [true, false, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk106 : R [false, true, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk107 : R [true, true, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk108 : R [false, false, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk109 : R [true, false, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk110 : R [false, true, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk111 : R [true, true, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk112 : R [false, false, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk113 : R [true, false, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk114 : R [false, true, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk115 : R [true, true, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk116 : R [false, false, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk117 : R [true, false, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk118 : R [false, true, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk119 : R [true, true, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk120 : R [false, false, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk121 : R [true, false, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk122 : R [false, true, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk123 : R [true, true, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk124 : R [false, false, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk125 : R [true, false, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk126 : R [false, true, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk127 : R [true, true, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk128 : R [false, false, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk129 : R [true, false, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk130 : R [false, true, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk131 : R [true, true, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk132 : R [false, false, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk133 : R [true, false, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk134 : R [false, true, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk135 : R [true, true, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk136 : R [false, false, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk137 : R [true, false, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk138 : R [false, true, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk139 : R [true, true, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk140 : R [false, false, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk141 : R [true, false, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk142 : R [false, true, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk143 : R [true, true, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk144 : R [false, false, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk145 : R [true, false, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk146 : R [false, true, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk147 : R [true, true, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk148 : R [false, false, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk149 : R [true, false, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk150 : R [false, true, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk151 : R [true, true, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk152 : R [false, false, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk153 : R [true, false, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk154 : R [false, true, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk155 : R [true, true, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk156 : R [false, false, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk157 : R [true, false, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk158 : R [false, true, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk159 : R [true, true, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk160 : R [false, false, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk161 : R [true, false, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk162 : R [false, true, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk163 : R [true, true, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk164 : R [false, false, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk165 : R [true, false, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk166 : R [false, true, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk167 : R [true, true, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk168 : R [false, false, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk169 : R [true, false, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk170 : R [false, true, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk171 : R [true, true, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk172 : R [false, false, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk173 : R [true, false, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk174 : R [false, true, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk175 : R [true, true, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk176 : R [false, false, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk177 : R [true, false, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk178 : R [false, true, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk179 : R [true, true, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk180 : R [false, false, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk181 : R [true, false, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk182 : R [false, true, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk183 : R [true, true, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk184 : R [false, false, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk185 : R [true, false, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk186 : R [false, true, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk187 : R [true, true, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk188 : R [false, false, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk189 : R [true, false, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk190 : R [false, true, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk191 : R [true, true, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk192 : R [false, false, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk193 : R [true, false, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk194 : R [false, true, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk195 : R [true, true, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk196 : R [false, false, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk197 : R [true, false, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk198 : R [false, true, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk199 : R [true, true, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk200 : R [false, false, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk201 : R [true, false, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk202 : R [false, true, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk203 : R [true, true, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk204 : R [false, false, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk205 : R [true, false, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk206 : R [false, true, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk207 : R [true, true, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk208 : R [false, false, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk209 : R [true, false, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk210 : R [false, true, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk211 : R [true, true, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk212 : R [false, false, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk213 : R [true, false, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk214 : R [false, true, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk215 : R [true, true, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk216 : R [false, false, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk217 : R [true, false, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk218 : R [false, true, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk219 : R [true, true, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk220 : R [false, false, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk221 : R [true, false, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk222 : R [false, true, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk223 : R [true, true, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk224 : R [false, false, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk225 : R [true, false, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk226 : R [false, true, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk227 : R [true, true, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk228 : R [false, false, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk229 : R [true, false, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk230 : R [false, true, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk231 : R [true, true, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk232 : R [false, false, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk233 : R [true, false, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk234 : R [false, true, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk235 : R [true, true, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk236 : R [false, false, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk237 : R [true, false, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk238 : R [false, true, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk239 : R [true, true, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk240 : R [false, false, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk241 : R [true, false, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk242 : R [false, true, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk243 : R [true, true, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk244 : R [false, false, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk245 : R [true, false, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk246 : R [false, true, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk247 : R [true, true, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk248 : R [false, false, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk249 : R [true, false, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk250 : R [false, true, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk251 : R [true, true, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk252 : R [false, false, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk253 : R [true, false, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk254 : R [false, true, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk255 : R [true, true, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk256 : R [false, false, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk257 : R [true, false, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk258 : R [false, true, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk259 : R [true, true, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk260 : R [false, false, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk261 : R [true, false, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk262 : R [false, true, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk263 : R [true, true, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk264 : R [false, false, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk265 : R [true, false, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk266 : R [false, true, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk267 : R [true, true, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk268 : R [false, false, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk269 : R [true, false, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk270 : R [false, true, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk271 : R [true, true, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk272 : R [false, false, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk273 : R [true, false, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk274 : R [false, true, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk275 : R [true, true, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk276 : R [false, false, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk277 : R [true, false, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk278 : R [false, true, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk279 : R [true, true, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk280 : R [false, false, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk281 : R [true, false, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk282 : R [false, true, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk283 : R [true, true, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk284 : R [false, false, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk285 : R [true, false, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk286 : R [false, true, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk287 : R [true, true, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk288 : R [false, false, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk289 : R [true, false, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk290 : R [false, true, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk291 : R [true, true, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk292 : R [false, false, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk293 : R [true, false, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk294 : R [false, true, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk295 : R [true, true, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk296 : R [false, false, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk297 : R [true, false, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk298 : R [false, true, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk299 : R [true, true, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk300 : R [false, false, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk301 : R [true, false, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk302 : R [false, true, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk303 : R [true, true, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk304 : R [false, false, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk305 : R [true, false, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk306 : R [false, true, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk307 : R [true, true, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk308 : R [false, false, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk309 : R [true, false, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk310 : R [false, true, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk311 : R [true, true, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk312 : R [false, false, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk313 : R [true, false, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk314 : R [false, true, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk315 : R [true, true, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk316 : R [false, false, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk317 : R [true, false, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk318 : R [false, true, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk319 : R [true, true, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk320 : R [false, false, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk321 : R [true, false, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk322 : R [false, true, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk323 : R [true, true, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk324 : R [false, false, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk325 : R [true, false, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk326 : R [false, true, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk327 : R [true, true, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk328 : R [false, false, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk329 : R [true, false, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk330 : R [false, true, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk331 : R [true, true, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk332 : R [false, false, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk333 : R [true, false, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk334 : R [false, true, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk335 : R [true, true, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk336 : R [false, false, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk337 : R [true, false, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk338 : R [false, true, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk339 : R [true, true, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk340 : R [false, false, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk341 : R [true, false, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk342 : R [false, true, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk343 : R [true, true, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk344 : R [false, false, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk345 : R [true, false, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk346 : R [false, true, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk347 : R [true, true, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk348 : R [false, false, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk349 : R [true, false, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk350 : R [false, true, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk351 : R [true, true, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk352 : R [false, false, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk353 : R [true, false, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk354 : R [false, true, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk355 : R [true, true, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk356 : R [false, false, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk357 : R [true, false, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk358 : R [false, true, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk359 : R [true, true, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk360 : R [false, false, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk361 : R [true, false, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk362 : R [false, true, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk363 : R [true, true, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk364 : R [false, false, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk365 : R [true, false, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk366 : R [false, true, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk367 : R [true, true, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk368 : R [false, false, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk369 : R [true, false, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk370 : R [false, true, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk371 : R [true, true, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk372 : R [false, false, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk373 : R [true, false, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk374 : R [false, true, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk375 : R [true, true, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk376 : R [false, false, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk377 : R [true, false, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk378 : R [false, true, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk379 : R [true, true, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk380 : R [false, false, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk381 : R [true, false, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk382 : R [false, true, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk383 : R [true, true, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk384 : R [false, false, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk385 : R [true, false, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk386 : R [false, true, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk387 : R [true, true, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk388 : R [false, false, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk389 : R [true, false, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk390 : R [false, true, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk391 : R [true, true, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk392 : R [false, false, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk393 : R [true, false, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk394 : R [false, true, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk395 : R [true, true, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk396 : R [false, false, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk397 : R [true, false, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk398 : R [false, true, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk399 : R [true, true, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk400 : R [false, false, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk401 : R [true, false, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk402 : R [false, true, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk403 : R [true, true, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk404 : R [false, false, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk405 : R [true, false, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk406 : R [false, true, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk407 : R [true, true, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk408 : R [false, false, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk409 : R [true, false, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk410 : R [false, true, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk411 : R [true, true, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk412 : R [false, false, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk413 : R [true, false, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk414 : R [false, true, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk415 : R [true, true, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk416 : R [false, false, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk417 : R [true, false, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk418 : R [false, true, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk419 : R [true, true, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk420 : R [false, false, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk421 : R [true, false, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk422 : R [false, true, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk423 : R [true, true, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk424 : R [false, false, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk425 : R [true, false, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk426 : R [false, true, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk427 : R [true, true, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk428 : R [false, false, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk429 : R [true, false, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk430 : R [false, true, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk431 : R [true, true, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk432 : R [false, false, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk433 : R [true, false, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk434 : R [false, true, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk435 : R [true, true, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk436 : R [false, false, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk437 : R [true, false, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk438 : R [false, true, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk439 : R [true, true, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk440 : R [false, false, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk441 : R [true, false, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk442 : R [false, true, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk443 : R [true, true, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk444 : R [false, false, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk445 : R [true, false, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk446 : R [false, true, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk447 : R [true, true, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk448 : R [false, false, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk449 : R [true, false, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk450 : R [false, true, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk451 : R [true, true, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk452 : R [false, false, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk453 : R [true, false, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk454 : R [false, true, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk455 : R [true, true, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk456 : R [false, false, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk457 : R [true, false, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk458 : R [false, true, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk459 : R [true, true, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk460 : R [false, false, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk461 : R [true, false, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk462 : R [false, true, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk463 : R [true, true, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk464 : R [false, false, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk465 : R [true, false, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk466 : R [false, true, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk467 : R [true, true, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk468 : R [false, false, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk469 : R [true, false, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk470 : R [false, true, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk471 : R [true, true, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk472 : R [false, false, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk473 : R [true, false, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk474 : R [false, true, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk475 : R [true, true, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk476 : R [false, false, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk477 : R [true, false, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk478 : R [false, true, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk479 : R [true, true, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk480 : R [false, false, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk481 : R [true, false, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk482 : R [false, true, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk483 : R [true, true, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk484 : R [false, false, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk485 : R [true, false, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk486 : R [false, true, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk487 : R [true, true, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk488 : R [false, false, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk489 : R [true, false, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk490 : R [false, true, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk491 : R [true, true, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk492 : R [false, false, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk493 : R [true, false, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk494 : R [false, true, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk495 : R [true, true, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk496 : R [false, false, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk497 : R [true, false, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk498 : R [false, true, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk499 : R [true, true, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk500 : R [false, false, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk501 : R [true, false, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk502 : R [false, true, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk503 : R [true, true, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk504 : R [false, false, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk505 : R [true, false, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk506 : R [false, true, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk507 : R [true, true, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk508 : R [false, false, true, true, true, true, true, true, true] := by decide +kernel

theorem chunk509 : R [true, false, true, true, true, true, true, true, true] := by decide +kernel

theorem chunk510 : R [false, true, true, true, true, true, true, true, true] := by decide +kernel

theorem chunk511 : R [true, true, true, true, true, true, true, true, true] := by decide +kernel

set_option maxRecDepth 100000 in
theorem allBitsK : allBits 9 = [[false, false, false, false, false, false, false, false, false], [true, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false], [true, true, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false], [true, false, true, false, false, false, false, false, false], [false, true, true, false, false, false, false, false, false], [true, true, true, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false], [true, false, false, true, false, false, false, false, false], [false, true, false, true, false, false, false, false, false], [true, true, false, true, false, false, false, false, false], [false, false, true, true, false, false, false, false, false], [true, false, true, true, false, false, false, false, false], [false, true, true, true, false, false, false, false, false], [true, true, true, true, false, false, false, false, false], [false, false, false, false, true, false, false, false, false], [true, false, false, false, true, false, false, false, false], [false, true, false, false, true, false, false, false, false], [true, true, false, false, true, false, false, false, false], [false, false, true, false, true, false, false, false, false], [true, false, true, false, true, false, false, false, false], [false, true, true, false, true, false, false, false, false], [true, true, true, false, true, false, false, false, false], [false, false, false, true, true, false, false, false, false], [true, false, false, true, true, false, false, false, false], [false, true, false, true, true, false, false, false, false], [true, true, false, true, true, false, false, false, false], [false, false, true, true, true, false, false, false, false], [true, false, true, true, true, false, false, false, false], [false, true, true, true, true, false, false, false, false], [true, true, true, true, true, false, false, false, false], [false, false, false, false, false, true, false, false, false], [true, false, false, false, false, true, false, false, false], [false, true, false, false, false, true, false, false, false], [true, true, false, false, false, true, false, false, false], [false, false, true, false, false, true, false, false, false], [true, false, true, false, false, true, false, false, false], [false, true, true, false, false, true, false, false, false], [true, true, true, false, false, true, false, false, false], [false, false, false, true, false, true, false, false, false], [true, false, false, true, false, true, false, false, false], [false, true, false, true, false, true, false, false, false], [true, true, false, true, false, true, false, false, false], [false, false, true, true, false, true, false, false, false], [true, false, true, true, false, true, false, false, false], [false, true, true, true, false, true, false, false, false], [true, true, true, true, false, true, false, false, false], [false, false, false, false, true, true, false, false, false], [true, false, false, false, true, true, false, false, false], [false, true, false, false, true, true, false, false, false], [true, true, false, false, true, true, false, false, false], [false, false, true, false, true, true, false, false, false], [true, false, true, false, true, true, false, false, false], [false, true, true, false, true, true, false, false, false], [true, true, true, false, true, true, false, false, false], [false, false, false, true, true, true, false, false, false], [true, false, false, true, true, true, false, false, false], [false, true, false, true, true, true, false, false, false], [true, true, false, true, true, true, false, false, false], [false, false, true, true, true, true, false, false, false], [true, false, true, true, true, true, false, false, false], [false, true, true, true, true, true, false, false, false], [true, true, true, true, true, true, false, false, false], [false, false, false, false, false, false, true, false, false], [true, false, false, false, false, false, true, false, false], [false, true, false, false, false, false, true, false, false], [true, true, false, false, false, false, true, false, false], [false, false, true, false, false, false, true, false, false], [true, false, true, false, false, false, true, false, false], [false, true, true, false, false, false, true, false, false], [true, true, true, false, false, false, true, false, false], [false, false, false, true, false, false, true, false, false], [true, false, false, true, false, false, true, false, false], [false, true, false, true, false, false, true, false, false], [true, true, false, true, false, false, true, false, false], [false, false, true, true, false, false, true, false, false], [true, false, true, true, false, false, true, false, false], [false, true, true, true, false, false, true, false, false], [true, true, true, true, false, false, true, false, false], [false, false, false, false, true, false, true, false, false], [true, false, false, false, true, false, true, false, false], [false, true, false, false, true, false, true, false, false], [true, true, false, false, true, false, true, false, false], [false, false, true, false, true, false, true, false, false], [true, false, true, false, true, false, true, false, false], [false, true, true, false, true, false, true, false, false], [true, true, true, false, true, false, true, false, false], [false, false, false, true, true, false, true, false, false], [true, false, false, true, true, false, true, false, false], [false, true, false, true, true, false, true, false, false], [true, true, false, true, true, false, true, false, false], [false, false, true, true, true, false, true, false, false], [true, false, true, true, true, false, true, false, false], [false, true, true, true, true, false, true, false, false], [true, true, true, true, true, false, true, false, false], [false, false, false, false, false, true, true, false, false], [true, false, false, false, false, true, true, false, false], [false, true, false, false, false, true, true, false, false], [true, true, false, false, false, true, true, false, false], [false, false, true, false, false, true, true, false, false], [true, false, true, false, false, true, true, false, false], [false, true, true, false, false, true, true, false, false], [true, true, true, false, false, true, true, false, false], [false, false, false, true, false, true, true, false, false], [true, false, false, true, false, true, true, false, false], [false, true, false, true, false, true, true, false, false], [true, true, false, true, false, true, true, false, false], [false, false, true, true, false, true, true, false, false], [true, false, true, true, false, true, true, false, false], [false, true, true, true, false, true, true, false, false], [true, true, true, true, false, true, true, false, false], [false, false, false, false, true, true, true, false, false], [true, false, false, false, true, true, true, false, false], [false, true, false, false, true, true, true, false, false], [true, true, false, false, true, true, true, false, false], [false, false, true, false, true, true, true, false, false], [true, false, true, false, true, true, true, false, false], [false, true, true, false, true, true, true, false, false], [true, true, true, false, true, true, true, false, false], [false, false, false, true, true, true, true, false, false], [true, false, false, true, true, true, true, false, false], [false, true, false, true, true, true, true, false, false], [true, true, false, true, true, true, true, false, false], [false, false, true, true, true, true, true, false, false], [true, false, true, true, true, true, true, false, false], [false, true, true, true, true, true, true, false, false], [true, true, true, true, true, true, true, false, false], [false, false, false, false, false, false, false, true, false], [true, false, false, false, false, false, false, true, false], [false, true, false, false, false, false, false, true, false], [true, true, false, false, false, false, false, true, false], [false, false, true, false, false, false, false, true, false], [true, false, true, false, false, false, false, true, false], [false, true, true, false, false, false, false, true, false], [true, true, true, false, false, false, false, true, false], [false, false, false, true, false, false, false, true, false], [true, false, false, true, false, false, false, true, false], [false, true, false, true, false, false, false, true, false], [true, true, false, true, false, false, false, true, false], [false, false, true, true, false, false, false, true, false], [true, false, true, true, false, false, false, true, false], [false, true, true, true, false, false, false, true, false], [true, true, true, true, false, false, false, true, false], [false, false, false, false, true, false, false, true, false], [true, false, false, false, true, false, false, true, false], [false, true, false, false, true, false, false, true, false], [true, true, false, false, true, false, false, true, false], [false, false, true, false, true, false, false, true, false], [true, false, true, false, true, false, false, true, false], [false, true, true, false, true, false, false, true, false], [true, true, true, false, true, false, false, true, false], [false, false, false, true, true, false, false, true, false], [true, false, false, true, true, false, false, true, false], [false, true, false, true, true, false, false, true, false], [true, true, false, true, true, false, false, true, false], [false, false, true, true, true, false, false, true, false], [true, false, true, true, true, false, false, true, false], [false, true, true, true, true, false, false, true, false], [true, true, true, true, true, false, false, true, false], [false, false, false, false, false, true, false, true, false], [true, false, false, false, false, true, false, true, false], [false, true, false, false, false, true, false, true, false], [true, true, false, false, false, true, false, true, false], [false, false, true, false, false, true, false, true, false], [true, false, true, false, false, true, false, true, false], [false, true, true, false, false, true, false, true, false], [true, true, true, false, false, true, false, true, false], [false, false, false, true, false, true, false, true, false], [true, false, false, true, false, true, false, true, false], [false, true, false, true, false, true, false, true, false], [true, true, false, true, false, true, false, true, false], [false, false, true, true, false, true, false, true, false], [true, false, true, true, false, true, false, true, false], [false, true, true, true, false, true, false, true, false], [true, true, true, true, false, true, false, true, false], [false, false, false, false, true, true, false, true, false], [true, false, false, false, true, true, false, true, false], [false, true, false, false, true, true, false, true, false], [true, true, false, false, true, true, false, true, false], [false, false, true, false, true, true, false, true, false], [true, false, true, false, true, true, false, true, false], [false, true, true, false, true, true, false, true, false], [true, true, true, false, true, true, false, true, false], [false, false, false, true, true, true, false, true, false], [true, false, false, true, true, true, false, true, false], [false, true, false, true, true, true, false, true, false], [true, true, false, true, true, true, false, true, false], [false, false, true, true, true, true, false, true, false], [true, false, true, true, true, true, false, true, false], [false, true, true, true, true, true, false, true, false], [true, true, true, true, true, true, false, true, false], [false, false, false, false, false, false, true, true, false], [true, false, false, false, false, false, true, true, false], [false, true, false, false, false, false, true, true, false], [true, true, false, false, false, false, true, true, false], [false, false, true, false, false, false, true, true, false], [true, false, true, false, false, false, true, true, false], [false, true, true, false, false, false, true, true, false], [true, true, true, false, false, false, true, true, false], [false, false, false, true, false, false, true, true, false], [true, false, false, true, false, false, true, true, false], [false, true, false, true, false, false, true, true, false], [true, true, false, true, false, false, true, true, false], [false, false, true, true, false, false, true, true, false], [true, false, true, true, false, false, true, true, false], [false, true, true, true, false, false, true, true, false], [true, true, true, true, false, false, true, true, false], [false, false, false, false, true, false, true, true, false], [true, false, false, false, true, false, true, true, false], [false, true, false, false, true, false, true, true, false], [true, true, false, false, true, false, true, true, false], [false, false, true, false, true, false, true, true, false], [true, false, true, false, true, false, true, true, false], [false, true, true, false, true, false, true, true, false], [true, true, true, false, true, false, true, true, false], [false, false, false, true, true, false, true, true, false], [true, false, false, true, true, false, true, true, false], [false, true, false, true, true, false, true, true, false], [true, true, false, true, true, false, true, true, false], [false, false, true, true, true, false, true, true, false], [true, false, true, true, true, false, true, true, false], [false, true, true, true, true, false, true, true, false], [true, true, true, true, true, false, true, true, false], [false, false, false, false, false, true, true, true, false], [true, false, false, false, false, true, true, true, false], [false, true, false, false, false, true, true, true, false], [true, true, false, false, false, true, true, true, false], [false, false, true, false, false, true, true, true, false], [true, false, true, false, false, true, true, true, false], [false, true, true, false, false, true, true, true, false], [true, true, true, false, false, true, true, true, false], [false, false, false, true, false, true, true, true, false], [true, false, false, true, false, true, true, true, false], [false, true, false, true, false, true, true, true, false], [true, true, false, true, false, true, true, true, false], [false, false, true, true, false, true, true, true, false], [true, false, true, true, false, true, true, true, false], [false, true, true, true, false, true, true, true, false], [true, true, true, true, false, true, true, true, false], [false, false, false, false, true, true, true, true, false], [true, false, false, false, true, true, true, true, false], [false, true, false, false, true, true, true, true, false], [true, true, false, false, true, true, true, true, false], [false, false, true, false, true, true, true, true, false], [true, false, true, false, true, true, true, true, false], [false, true, true, false, true, true, true, true, false], [true, true, true, false, true, true, true, true, false], [false, false, false, true, true, true, true, true, false], [true, false, false, true, true, true, true, true, false], [false, true, false, true, true, true, true, true, false], [true, true, false, true, true, true, true, true, false], [false, false, true, true, true, true, true, true, false], [true, false, true, true, true, true, true, true, false], [false, true, true, true, true, true, true, true, false], [true, true, true, true, true, true, true, true, false], [false, false, false, false, false, false, false, false, true], [true, false, false, false, false, false, false, false, true], [false, true, false, false, false, false, false, false, true], [true, true, false, false, false, false, false, false, true], [false, false, true, false, false, false, false, false, true], [true, false, true, false, false, false, false, false, true], [false, true, true, false, false, false, false, false, true], [true, true, true, false, false, false, false, false, true], [false, false, false, true, false, false, false, false, true], [true, false, false, true, false, false, false, false, true], [false, true, false, true, false, false, false, false, true], [true, true, false, true, false, false, false, false, true], [false, false, true, true, false, false, false, false, true], [true, false, true, true, false, false, false, false, true], [false, true, true, true, false, false, false, false, true], [true, true, true, true, false, false, false, false, true], [false, false, false, false, true, false, false, false, true], [true, false, false, false, true, false, false, false, true], [false, true, false, false, true, false, false, false, true], [true, true, false, false, true, false, false, false, true], [false, false, true, false, true, false, false, false, true], [true, false, true, false, true, false, false, false, true], [false, true, true, false, true, false, false, false, true], [true, true, true, false, true, false, false, false, true], [false, false, false, true, true, false, false, false, true], [true, false, false, true, true, false, false, false, true], [false, true, false, true, true, false, false, false, true], [true, true, false, true, true, false, false, false, true], [false, false, true, true, true, false, false, false, true], [true, false, true, true, true, false, false, false, true], [false, true, true, true, true, false, false, false, true], [true, true, true, true, true, false, false, false, true], [false, false, false, false, false, true, false, false, true], [true, false, false, false, false, true, false, false, true], [false, true, false, false, false, true, false, false, true], [true, true, false, false, false, true, false, false, true], [false, false, true, false, false, true, false, false, true], [true, false, true, false, false, true, false, false, true], [false, true, true, false, false, true, false, false, true], [true, true, true, false, false, true, false, false, true], [false, false, false, true, false, true, false, false, true], [true, false, false, true, false, true, false, false, true], [false, true, false, true, false, true, false, false, true], [true, true, false, true, false, true, false, false, true], [false, false, true, true, false, true, false, false, true], [true, false, true, true, false, true, false, false, true], [false, true, true, true, false, true, false, false, true], [true, true, true, true, false, true, false, false, true], [false, false, false, false, true, true, false, false, true], [true, false, false, false, true, true, false, false, true], [false, true, false, false, true, true, false, false, true], [true, true, false, false, true, true, false, false, true], [false, false, true, false, true, true, false, false, true], [true, false, true, false, true, true, false, false, true], [false, true, true, false, true, true, false, false, true], [true, true, true, false, true, true, false, false, true], [false, false, false, true, true, true, false, false, true], [true, false, false, true, true, true, false, false, true], [false, true, false, true, true, true, false, false, true], [true, true, false, true, true, true, false, false, true], [false, false, true, true, true, true, false, false, true], [true, false, true, true, true, true, false, false, true], [false, true, true, true, true, true, false, false, true], [true, true, true, true, true, true, false, false, true], [false, false, false, false, false, false, true, false, true], [true, false, false, false, false, false, true, false, true], [false, true, false, false, false, false, true, false, true], [true, true, false, false, false, false, true, false, true], [false, false, true, false, false, false, true, false, true], [true, false, true, false, false, false, true, false, true], [false, true, true, false, false, false, true, false, true], [true, true, true, false, false, false, true, false, true], [false, false, false, true, false, false, true, false, true], [true, false, false, true, false, false, true, false, true], [false, true, false, true, false, false, true, false, true], [true, true, false, true, false, false, true, false, true], [false, false, true, true, false, false, true, false, true], [true, false, true, true, false, false, true, false, true], [false, true, true, true, false, false, true, false, true], [true, true, true, true, false, false, true, false, true], [false, false, false, false, true, false, true, false, true], [true, false, false, false, true, false, true, false, true], [false, true, false, false, true, false, true, false, true], [true, true, false, false, true, false, true, false, true], [false, false, true, false, true, false, true, false, true], [true, false, true, false, true, false, true, false, true], [false, true, true, false, true, false, true, false, true], [true, true, true, false, true, false, true, false, true], [false, false, false, true, true, false, true, false, true], [true, false, false, true, true, false, true, false, true], [false, true, false, true, true, false, true, false, true], [true, true, false, true, true, false, true, false, true], [false, false, true, true, true, false, true, false, true], [true, false, true, true, true, false, true, false, true], [false, true, true, true, true, false, true, false, true], [true, true, true, true, true, false, true, false, true], [false, false, false, false, false, true, true, false, true], [true, false, false, false, false, true, true, false, true], [false, true, false, false, false, true, true, false, true], [true, true, false, false, false, true, true, false, true], [false, false, true, false, false, true, true, false, true], [true, false, true, false, false, true, true, false, true], [false, true, true, false, false, true, true, false, true], [true, true, true, false, false, true, true, false, true], [false, false, false, true, false, true, true, false, true], [true, false, false, true, false, true, true, false, true], [false, true, false, true, false, true, true, false, true], [true, true, false, true, false, true, true, false, true], [false, false, true, true, false, true, true, false, true], [true, false, true, true, false, true, true, false, true], [false, true, true, true, false, true, true, false, true], [true, true, true, true, false, true, true, false, true], [false, false, false, false, true, true, true, false, true], [true, false, false, false, true, true, true, false, true], [false, true, false, false, true, true, true, false, true], [true, true, false, false, true, true, true, false, true], [false, false, true, false, true, true, true, false, true], [true, false, true, false, true, true, true, false, true], [false, true, true, false, true, true, true, false, true], [true, true, true, false, true, true, true, false, true], [false, false, false, true, true, true, true, false, true], [true, false, false, true, true, true, true, false, true], [false, true, false, true, true, true, true, false, true], [true, true, false, true, true, true, true, false, true], [false, false, true, true, true, true, true, false, true], [true, false, true, true, true, true, true, false, true], [false, true, true, true, true, true, true, false, true], [true, true, true, true, true, true, true, false, true], [false, false, false, false, false, false, false, true, true], [true, false, false, false, false, false, false, true, true], [false, true, false, false, false, false, false, true, true], [true, true, false, false, false, false, false, true, true], [false, false, true, false, false, false, false, true, true], [true, false, true, false, false, false, false, true, true], [false, true, true, false, false, false, false, true, true], [true, true, true, false, false, false, false, true, true], [false, false, false, true, false, false, false, true, true], [true, false, false, true, false, false, false, true, true], [false, true, false, true, false, false, false, true, true], [true, true, false, true, false, false, false, true, true], [false, false, true, true, false, false, false, true, true], [true, false, true, true, false, false, false, true, true], [false, true, true, true, false, false, false, true, true], [true, true, true, true, false, false, false, true, true], [false, false, false, false, true, false, false, true, true], [true, false, false, false, true, false, false, true, true], [false, true, false, false, true, false, false, true, true], [true, true, false, false, true, false, false, true, true], [false, false, true, false, true, false, false, true, true], [true, false, true, false, true, false, false, true, true], [false, true, true, false, true, false, false, true, true], [true, true, true, false, true, false, false, true, true], [false, false, false, true, true, false, false, true, true], [true, false, false, true, true, false, false, true, true], [false, true, false, true, true, false, false, true, true], [true, true, false, true, true, false, false, true, true], [false, false, true, true, true, false, false, true, true], [true, false, true, true, true, false, false, true, true], [false, true, true, true, true, false, false, true, true], [true, true, true, true, true, false, false, true, true], [false, false, false, false, false, true, false, true, true], [true, false, false, false, false, true, false, true, true], [false, true, false, false, false, true, false, true, true], [true, true, false, false, false, true, false, true, true], [false, false, true, false, false, true, false, true, true], [true, false, true, false, false, true, false, true, true], [false, true, true, false, false, true, false, true, true], [true, true, true, false, false, true, false, true, true], [false, false, false, true, false, true, false, true, true], [true, false, false, true, false, true, false, true, true], [false, true, false, true, false, true, false, true, true], [true, true, false, true, false, true, false, true, true], [false, false, true, true, false, true, false, true, true], [true, false, true, true, false, true, false, true, true], [false, true, true, true, false, true, false, true, true], [true, true, true, true, false, true, false, true, true], [false, false, false, false, true, true, false, true, true], [true, false, false, false, true, true, false, true, true], [false, true, false, false, true, true, false, true, true], [true, true, false, false, true, true, false, true, true], [false, false, true, false, true, true, false, true, true], [true, false, true, false, true, true, false, true, true], [false, true, true, false, true, true, false, true, true], [true, true, true, false, true, true, false, true, true], [false, false, false, true, true, true, false, true, true], [true, false, false, true, true, true, false, true, true], [false, true, false, true, true, true, false, true, true], [true, true, false, true, true, true, false, true, true], [false, false, true, true, true, true, false, true, true], [true, false, true, true, true, true, false, true, true], [false, true, true, true, true, true, false, true, true], [true, true, true, true, true, true, false, true, true], [false, false, false, false, false, false, true, true, true], [true, false, false, false, false, false, true, true, true], [false, true, false, false, false, false, true, true, true], [true, true, false, false, false, false, true, true, true], [false, false, true, false, false, false, true, true, true], [true, false, true, false, false, false, true, true, true], [false, true, true, false, false, false, true, true, true], [true, true, true, false, false, false, true, true, true], [false, false, false, true, false, false, true, true, true], [true, false, false, true, false, false, true, true, true], [false, true, false, true, false, false, true, true, true], [true, true, false, true, false, false, true, true, true], [false, false, true, true, false, false, true, true, true], [true, false, true, true, false, false, true, true, true], [false, true, true, true, false, false, true, true, true], [true, true, true, true, false, false, true, true, true], [false, false, false, false, true, false, true, true, true], [true, false, false, false, true, false, true, true, true], [false, true, false, false, true, false, true, true, true], [true, true, false, false, true, false, true, true, true], [false, false, true, false, true, false, true, true, true], [true, false, true, false, true, false, true, true, true], [false, true, true, false, true, false, true, true, true], [true, true, true, false, true, false, true, true, true], [false, false, false, true, true, false, true, true, true], [true, false, false, true, true, false, true, true, true], [false, true, false, true, true, false, true, true, true], [true, true, false, true, true, false, true, true, true], [false, false, true, true, true, false, true, true, true], [true, false, true, true, true, false, true, true, true], [false, true, true, true, true, false, true, true, true], [true, true, true, true, true, false, true, true, true], [false, false, false, false, false, true, true, true, true], [true, false, false, false, false, true, true, true, true], [false, true, false, false, false, true, true, true, true], [true, true, false, false, false, true, true, true, true], [false, false, true, false, false, true, true, true, true], [true, false, true, false, false, true, true, true, true], [false, true, true, false, false, true, true, true, true], [true, true, true, false, false, true, true, true, true], [false, false, false, true, false, true, true, true, true], [true, false, false, true, false, true, true, true, true], [false, true, false, true, false, true, true, true, true], [true, true, false, true, false, true, true, true, true], [false, false, true, true, false, true, true, true, true], [true, false, true, true, false, true, true, true, true], [false, true, true, true, false, true, true, true, true], [true, true, true, true, false, true, true, true, true], [false, false, false, false, true, true, true, true, true], [true, false, false, false, true, true, true, true, true], [false, true, false, false, true, true, true, true, true], [true, true, false, false, true, true, true, true, true], [false, false, true, false, true, true, true, true, true], [true, false, true, false, true, true, true, true, true], [false, true, true, false, true, true, true, true, true], [true, true, true, false, true, true, true, true, true], [false, false, false, true, true, true, true, true, true], [true, false, false, true, true, true, true, true, true], [false, true, false, true, true, true, true, true, true], [true, true, false, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true], [true, false, true, true, true, true, true, true, true], [false, true, true, true, true, true, true, true, true], [true, true, true, true, true, true, true, true, true]] := by decide +kernel

set_option maxRecDepth 100000 in
theorem all_chunks : ∀ p ∈ allBits 9, R p := by
  rw [allBitsK]
  exact List.forall_mem_cons.2 ⟨chunk0, List.forall_mem_cons.2 ⟨chunk1, List.forall_mem_cons.2 ⟨chunk2, List.forall_mem_cons.2 ⟨chunk3, List.forall_mem_cons.2 ⟨chunk4, List.forall_mem_cons.2 ⟨chunk5, List.forall_mem_cons.2 ⟨chunk6, List.forall_mem_cons.2 ⟨chunk7, List.forall_mem_cons.2 ⟨chunk8, List.forall_mem_cons.2 ⟨chunk9, List.forall_mem_cons.2 ⟨chunk10, List.forall_mem_cons.2 ⟨chunk11, List.forall_mem_cons.2 ⟨chunk12, List.forall_mem_cons.2 ⟨chunk13, List.forall_mem_cons.2 ⟨chunk14, List.forall_mem_cons.2 ⟨chunk15, List.forall_mem_cons.2 ⟨chunk16, List.forall_mem_cons.2 ⟨chunk17, List.forall_mem_cons.2 ⟨chunk18, List.forall_mem_cons.2 ⟨chunk19, List.forall_mem_cons.2 ⟨chunk20, List.forall_mem_cons.2 ⟨chunk21, List.forall_mem_cons.2 ⟨chunk22, List.forall_mem_cons.2 ⟨chunk23, List.forall_mem_cons.2 ⟨chunk24, List.forall_mem_cons.2 ⟨chunk25, List.forall_mem_cons.2 ⟨chunk26, List.forall_mem_cons.2 ⟨chunk27, List.forall_mem_cons.2 ⟨chunk28, List.forall_mem_cons.2 ⟨chunk29, List.forall_mem_cons.2 ⟨chunk30, List.forall_mem_cons.2 ⟨chunk31, List.forall_mem_cons.2 ⟨chunk32, List.forall_mem_cons.2 ⟨chunk33, List.forall_mem_cons.2 ⟨chunk34, List.forall_mem_cons.2 ⟨chunk35, List.forall_mem_cons.2 ⟨chunk36, List.forall_mem_cons.2 ⟨chunk37, List.forall_mem_cons.2 ⟨chunk38, List.forall_mem_cons.2 ⟨chunk39, List.forall_mem_cons.2 ⟨chunk40, List.forall_mem_cons.2 ⟨chunk41, List.forall_mem_cons.2 ⟨chunk42, List.forall_mem_cons.2 ⟨chunk43, List.forall_mem_cons.2 ⟨chunk44, List.forall_mem_cons.2 ⟨chunk45, List.forall_mem_cons.2 ⟨chunk46, List.forall_mem_cons.2 ⟨chunk47, List.forall_mem_cons.2 ⟨chunk48, List.forall_mem_cons.2 ⟨chunk49, List.forall_mem_cons.2 ⟨chunk50, List.forall_mem_cons.2 ⟨chunk51, List.forall_mem_cons.2 ⟨chunk52, List.forall_mem_cons.2 ⟨chunk53, List.forall_mem_cons.2 ⟨chunk54, List.forall_mem_cons.2 ⟨chunk55, List.forall_mem_cons.2 ⟨chunk56, List.forall_mem_cons.2 ⟨chunk57, List.forall_mem_cons.2 ⟨chunk58, List.forall_mem_cons.2 ⟨chunk59, List.forall_mem_cons.2 ⟨chunk60, List.forall_mem_cons.2 ⟨chunk61, List.forall_mem_cons.2 ⟨chunk62, List.forall_mem_cons.2 ⟨chunk63, List.forall_mem_cons.2 ⟨chunk64, List.forall_mem_cons.2 ⟨chunk65, List.forall_mem_cons.2 ⟨chunk66, List.forall_mem_cons.2 ⟨chunk67, List.forall_mem_cons.2 ⟨chunk68, List.forall_mem_cons.2 ⟨chunk69, List.forall_mem_cons.2 ⟨chunk70, List.forall_mem_cons.2 ⟨chunk71, List.forall_mem_cons.2 ⟨chunk72, List.forall_mem_cons.2 ⟨chunk73, List.forall_mem_cons.2 ⟨chunk74, List.forall_mem_cons.2 ⟨chunk75, List.forall_mem_cons.2 ⟨chunk76, List.forall_mem_cons.2 ⟨chunk77, List.forall_mem_cons.2 ⟨chunk78, List.forall_mem_cons.2 ⟨chunk79, List.forall_mem_cons.2 ⟨chunk80, List.forall_mem_cons.2 ⟨chunk81, List.forall_mem_cons.2 ⟨chunk82, List.forall_mem_cons.2 ⟨chunk83, List.forall_mem_cons.2 ⟨chunk84, List.forall_mem_cons.2 ⟨chunk85, List.forall_mem_cons.2 ⟨chunk86, List.forall_mem_cons.2 ⟨chunk87, List.forall_mem_cons.2 ⟨chunk88, List.forall_mem_cons.2 ⟨chunk89, List.forall_mem_cons.2 ⟨chunk90, List.forall_mem_cons.2 ⟨chunk91, List.forall_mem_cons.2 ⟨chunk92, List.forall_mem_cons.2 ⟨chunk93, List.forall_mem_cons.2 ⟨chunk94, List.forall_mem_cons.2 ⟨chunk95, List.forall_mem_cons.2 ⟨chunk96, List.forall_mem_cons.2 ⟨chunk97, List.forall_mem_cons.2 ⟨chunk98, List.forall_mem_cons.2 ⟨chunk99, List.forall_mem_cons.2 ⟨chunk100, List.forall_mem_cons.2 ⟨chunk101, List.forall_mem_cons.2 ⟨chunk102, List.forall_mem_cons.2 ⟨chunk103, List.forall_mem_cons.2 ⟨chunk104, List.forall_mem_cons.2 ⟨chunk105, List.forall_mem_cons.2 ⟨chunk106, List.forall_mem_cons.2 ⟨chunk107, List.forall_mem_cons.2 ⟨chunk108, List.forall_mem_cons.2 ⟨chunk109, List.forall_mem_cons.2 ⟨chunk110, List.forall_mem_cons.2 ⟨chunk111, List.forall_mem_cons.2 ⟨chunk112, List.forall_mem_cons.2 ⟨chunk113, List.forall_mem_cons.2 ⟨chunk114, List.forall_mem_cons.2 ⟨chunk115, List.forall_mem_cons.2 ⟨chunk116, List.forall_mem_cons.2 ⟨chunk117, List.forall_mem_cons.2 ⟨chunk118, List.forall_mem_cons.2 ⟨chunk119, List.forall_mem_cons.2 ⟨chunk120, List.forall_mem_cons.2 ⟨chunk121, List.forall_mem_cons.2 ⟨chunk122, List.forall_mem_cons.2 ⟨chunk123, List.forall_mem_cons.2 ⟨chunk124, List.forall_mem_cons.2 ⟨chunk125, List.forall_mem_cons.2 ⟨chunk126, List.forall_mem_cons.2 ⟨chunk127, List.forall_mem_cons.2 ⟨chunk128, List.forall_mem_cons.2 ⟨chunk129, List.forall_mem_cons.2 ⟨chunk130, List.forall_mem_cons.2 ⟨chunk131, List.forall_mem_cons.2 ⟨chunk132, List.forall_mem_cons.2 ⟨chunk133, List.forall_mem_cons.2 ⟨chunk134, List.forall_mem_cons.2 ⟨chunk135, List.forall_mem_cons.2 ⟨chunk136, List.forall_mem_cons.2 ⟨chunk137, List.forall_mem_cons.2 ⟨chunk138, List.forall_mem_cons.2 ⟨chunk139, List.forall_mem_cons.2 ⟨chunk140, List.forall_mem_cons.2 ⟨chunk141, List.forall_mem_cons.2 ⟨chunk142, List.forall_mem_cons.2 ⟨chunk143, List.forall_mem_cons.2 ⟨chunk144, List.forall_mem_cons.2 ⟨chunk145, List.forall_mem_cons.2 ⟨chunk146, List.forall_mem_cons.2 ⟨chunk147, List.forall_mem_cons.2 ⟨chunk148, List.forall_mem_cons.2 ⟨chunk149, List.forall_mem_cons.2 ⟨chunk150, List.forall_mem_cons.2 ⟨chunk151, List.forall_mem_cons.2 ⟨chunk152, List.forall_mem_cons.2 ⟨chunk153, List.forall_mem_cons.2 ⟨chunk154, List.forall_mem_cons.2 ⟨chunk155, List.forall_mem_cons.2 ⟨chunk156, List.forall_mem_cons.2 ⟨chunk157, List.forall_mem_cons.2 ⟨chunk158, List.forall_mem_cons.2 ⟨chunk159, List.forall_mem_cons.2 ⟨chunk160, List.forall_mem_cons.2 ⟨chunk161, List.forall_mem_cons.2 ⟨chunk162, List.forall_mem_cons.2 ⟨chunk163, List.forall_mem_cons.2 ⟨chunk164, List.forall_mem_cons.2 ⟨chunk165, List.forall_mem_cons.2 ⟨chunk166, List.forall_mem_cons.2 ⟨chunk167, List.forall_mem_cons.2 ⟨chunk168, List.forall_mem_cons.2 ⟨chunk169, List.forall_mem_cons.2 ⟨chunk170, List.forall_mem_cons.2 ⟨chunk171, List.forall_mem_cons.2 ⟨chunk172, List.forall_mem_cons.2 ⟨chunk173, List.forall_mem_cons.2 ⟨chunk174, List.forall_mem_cons.2 ⟨chunk175, List.forall_mem_cons.2 ⟨chunk176, List.forall_mem_cons.2 ⟨chunk177, List.forall_mem_cons.2 ⟨chunk178, List.forall_mem_cons.2 ⟨chunk179, List.forall_mem_cons.2 ⟨chunk180, List.forall_mem_cons.2 ⟨chunk181, List.forall_mem_cons.2 ⟨chunk182, List.forall_mem_cons.2 ⟨chunk183, List.forall_mem_cons.2 ⟨chunk184, List.forall_mem_cons.2 ⟨chunk185, List.forall_mem_cons.2 ⟨chunk186, List.forall_mem_cons.2 ⟨chunk187, List.forall_mem_cons.2 ⟨chunk188, List.forall_mem_cons.2 ⟨chunk189, List.forall_mem_cons.2 ⟨chunk190, List.forall_mem_cons.2 ⟨chunk191, List.forall_mem_cons.2 ⟨chunk192, List.forall_mem_cons.2 ⟨chunk193, List.forall_mem_cons.2 ⟨chunk194, List.forall_mem_cons.2 ⟨chunk195, List.forall_mem_cons.2 ⟨chunk196, List.forall_mem_cons.2 ⟨chunk197, List.forall_mem_cons.2 ⟨chunk198, List.forall_mem_cons.2 ⟨chunk199, List.forall_mem_cons.2 ⟨chunk200, List.forall_mem_cons.2 ⟨chunk201, List.forall_mem_cons.2 ⟨chunk202, List.forall_mem_cons.2 ⟨chunk203, List.forall_mem_cons.2 ⟨chunk204, List.forall_mem_cons.2 ⟨chunk205, List.forall_mem_cons.2 ⟨chunk206, List.forall_mem_cons.2 ⟨chunk207, List.forall_mem_cons.2 ⟨chunk208, List.forall_mem_cons.2 ⟨chunk209, List.forall_mem_cons.2 ⟨chunk210, List.forall_mem_cons.2 ⟨chunk211, List.forall_mem_cons.2 ⟨chunk212, List.forall_mem_cons.2 ⟨chunk213, List.forall_mem_cons.2 ⟨chunk214, List.forall_mem_cons.2 ⟨chunk215, List.forall_mem_cons.2 ⟨chunk216, List.forall_mem_cons.2 ⟨chunk217, List.forall_mem_cons.2 ⟨chunk218, List.forall_mem_cons.2 ⟨chunk219, List.forall_mem_cons.2 ⟨chunk220, List.forall_mem_cons.2 ⟨chunk221, List.forall_mem_cons.2 ⟨chunk222, List.forall_mem_cons.2 ⟨chunk223, List.forall_mem_cons.2 ⟨chunk224, List.forall_mem_cons.2 ⟨chunk225, List.forall_mem_cons.2 ⟨chunk226, List.forall_mem_cons.2 ⟨chunk227, List.forall_mem_cons.2 ⟨chunk228, List.forall_mem_cons.2 ⟨chunk229, List.forall_mem_cons.2 ⟨chunk230, List.forall_mem_cons.2 ⟨chunk231, List.forall_mem_cons.2 ⟨chunk232, List.forall_mem_cons.2 ⟨chunk233, List.forall_mem_cons.2 ⟨chunk234, List.forall_mem_cons.2 ⟨chunk235, List.forall_mem_cons.2 ⟨chunk236, List.forall_mem_cons.2 ⟨chunk237, List.forall_mem_cons.2 ⟨chunk238, List.forall_mem_cons.2 ⟨chunk239, List.forall_mem_cons.2 ⟨chunk240, List.forall_mem_cons.2 ⟨chunk241, List.forall_mem_cons.2 ⟨chunk242, List.forall_mem_cons.2 ⟨chunk243, List.forall_mem_cons.2 ⟨chunk244, List.forall_mem_cons.2 ⟨chunk245, List.forall_mem_cons.2 ⟨chunk246, List.forall_mem_cons.2 ⟨chunk247, List.forall_mem_cons.2 ⟨chunk248, List.forall_mem_cons.2 ⟨chunk249, List.forall_mem_cons.2 ⟨chunk250, List.forall_mem_cons.2 ⟨chunk251, List.forall_mem_cons.2 ⟨chunk252, List.forall_mem_cons.2 ⟨chunk253, List.forall_mem_cons.2 ⟨chunk254, List.forall_mem_cons.2 ⟨chunk255, List.forall_mem_cons.2 ⟨chunk256, List.forall_mem_cons.2 ⟨chunk257, List.forall_mem_cons.2 ⟨chunk258, List.forall_mem_cons.2 ⟨chunk259, List.forall_mem_cons.2 ⟨chunk260, List.forall_mem_cons.2 ⟨chunk261, List.forall_mem_cons.2 ⟨chunk262, List.forall_mem_cons.2 ⟨chunk263, List.forall_mem_cons.2 ⟨chunk264, List.forall_mem_cons.2 ⟨chunk265, List.forall_mem_cons.2 ⟨chunk266, List.forall_mem_cons.2 ⟨chunk267, List.forall_mem_cons.2 ⟨chunk268, List.forall_mem_cons.2 ⟨chunk269, List.forall_mem_cons.2 ⟨chunk270, List.forall_mem_cons.2 ⟨chunk271, List.forall_mem_cons.2 ⟨chunk272, List.forall_mem_cons.2 ⟨chunk273, List.forall_mem_cons.2 ⟨chunk274, List.forall_mem_cons.2 ⟨chunk275, List.forall_mem_cons.2 ⟨chunk276, List.forall_mem_cons.2 ⟨chunk277, List.forall_mem_cons.2 ⟨chunk278, List.forall_mem_cons.2 ⟨chunk279, List.forall_mem_cons.2 ⟨chunk280, List.forall_mem_cons.2 ⟨chunk281, List.forall_mem_cons.2 ⟨chunk282, List.forall_mem_cons.2 ⟨chunk283, List.forall_mem_cons.2 ⟨chunk284, List.forall_mem_cons.2 ⟨chunk285, List.forall_mem_cons.2 ⟨chunk286, List.forall_mem_cons.2 ⟨chunk287, List.forall_mem_cons.2 ⟨chunk288, List.forall_mem_cons.2 ⟨chunk289, List.forall_mem_cons.2 ⟨chunk290, List.forall_mem_cons.2 ⟨chunk291, List.forall_mem_cons.2 ⟨chunk292, List.forall_mem_cons.2 ⟨chunk293, List.forall_mem_cons.2 ⟨chunk294, List.forall_mem_cons.2 ⟨chunk295, List.forall_mem_cons.2 ⟨chunk296, List.forall_mem_cons.2 ⟨chunk297, List.forall_mem_cons.2 ⟨chunk298, List.forall_mem_cons.2 ⟨chunk299, List.forall_mem_cons.2 ⟨chunk300, List.forall_mem_cons.2 ⟨chunk301, List.forall_mem_cons.2 ⟨chunk302, List.forall_mem_cons.2 ⟨chunk303, List.forall_mem_cons.2 ⟨chunk304, List.forall_mem_cons.2 ⟨chunk305, List.forall_mem_cons.2 ⟨chunk306, List.forall_mem_cons.2 ⟨chunk307, List.forall_mem_cons.2 ⟨chunk308, List.forall_mem_cons.2 ⟨chunk309, List.forall_mem_cons.2 ⟨chunk310, List.forall_mem_cons.2 ⟨chunk311, List.forall_mem_cons.2 ⟨chunk312, List.forall_mem_cons.2 ⟨chunk313, List.forall_mem_cons.2 ⟨chunk314, List.forall_mem_cons.2 ⟨chunk315, List.forall_mem_cons.2 ⟨chunk316, List.forall_mem_cons.2 ⟨chunk317, List.forall_mem_cons.2 ⟨chunk318, List.forall_mem_cons.2 ⟨chunk319, List.forall_mem_cons.2 ⟨chunk320, List.forall_mem_cons.2 ⟨chunk321, List.forall_mem_cons.2 ⟨chunk322, List.forall_mem_cons.2 ⟨chunk323, List.forall_mem_cons.2 ⟨chunk324, List.forall_mem_cons.2 ⟨chunk325, List.forall_mem_cons.2 ⟨chunk326, List.forall_mem_cons.2 ⟨chunk327, List.forall_mem_cons.2 ⟨chunk328, List.forall_mem_cons.2 ⟨chunk329, List.forall_mem_cons.2 ⟨chunk330, List.forall_mem_cons.2 ⟨chunk331, List.forall_mem_cons.2 ⟨chunk332, List.forall_mem_cons.2 ⟨chunk333, List.forall_mem_cons.2 ⟨chunk334, List.forall_mem_cons.2 ⟨chunk335, List.forall_mem_cons.2 ⟨chunk336, List.forall_mem_cons.2 ⟨chunk337, List.forall_mem_cons.2 ⟨chunk338, List.forall_mem_cons.2 ⟨chunk339, List.forall_mem_cons.2 ⟨chunk340, List.forall_mem_cons.2 ⟨chunk341, List.forall_mem_cons.2 ⟨chunk342, List.forall_mem_cons.2 ⟨chunk343, List.forall_mem_cons.2 ⟨chunk344, List.forall_mem_cons.2 ⟨chunk345, List.forall_mem_cons.2 ⟨chunk346, List.forall_mem_cons.2 ⟨chunk347, List.forall_mem_cons.2 ⟨chunk348, List.forall_mem_cons.2 ⟨chunk349, List.forall_mem_cons.2 ⟨chunk350, List.forall_mem_cons.2 ⟨chunk351, List.forall_mem_cons.2 ⟨chunk352, List.forall_mem_cons.2 ⟨chunk353, List.forall_mem_cons.2 ⟨chunk354, List.forall_mem_cons.2 ⟨chunk355, List.forall_mem_cons.2 ⟨chunk356, List.forall_mem_cons.2 ⟨chunk357, List.forall_mem_cons.2 ⟨chunk358, List.forall_mem_cons.2 ⟨chunk359, List.forall_mem_cons.2 ⟨chunk360, List.forall_mem_cons.2 ⟨chunk361, List.forall_mem_cons.2 ⟨chunk362, List.forall_mem_cons.2 ⟨chunk363, List.forall_mem_cons.2 ⟨chunk364, List.forall_mem_cons.2 ⟨chunk365, List.forall_mem_cons.2 ⟨chunk366, List.forall_mem_cons.2 ⟨chunk367, List.forall_mem_cons.2 ⟨chunk368, List.forall_mem_cons.2 ⟨chunk369, List.forall_mem_cons.2 ⟨chunk370, List.forall_mem_cons.2 ⟨chunk371, List.forall_mem_cons.2 ⟨chunk372, List.forall_mem_cons.2 ⟨chunk373, List.forall_mem_cons.2 ⟨chunk374, List.forall_mem_cons.2 ⟨chunk375, List.forall_mem_cons.2 ⟨chunk376, List.forall_mem_cons.2 ⟨chunk377, List.forall_mem_cons.2 ⟨chunk378, List.forall_mem_cons.2 ⟨chunk379, List.forall_mem_cons.2 ⟨chunk380, List.forall_mem_cons.2 ⟨chunk381, List.forall_mem_cons.2 ⟨chunk382, List.forall_mem_cons.2 ⟨chunk383, List.forall_mem_cons.2 ⟨chunk384, List.forall_mem_cons.2 ⟨chunk385, List.forall_mem_cons.2 ⟨chunk386, List.forall_mem_cons.2 ⟨chunk387, List.forall_mem_cons.2 ⟨chunk388, List.forall_mem_cons.2 ⟨chunk389, List.forall_mem_cons.2 ⟨chunk390, List.forall_mem_cons.2 ⟨chunk391, List.forall_mem_cons.2 ⟨chunk392, List.forall_mem_cons.2 ⟨chunk393, List.forall_mem_cons.2 ⟨chunk394, List.forall_mem_cons.2 ⟨chunk395, List.forall_mem_cons.2 ⟨chunk396, List.forall_mem_cons.2 ⟨chunk397, List.forall_mem_cons.2 ⟨chunk398, List.forall_mem_cons.2 ⟨chunk399, List.forall_mem_cons.2 ⟨chunk400, List.forall_mem_cons.2 ⟨chunk401, List.forall_mem_cons.2 ⟨chunk402, List.forall_mem_cons.2 ⟨chunk403, List.forall_mem_cons.2 ⟨chunk404, List.forall_mem_cons.2 ⟨chunk405, List.forall_mem_cons.2 ⟨chunk406, List.forall_mem_cons.2 ⟨chunk407, List.forall_mem_cons.2 ⟨chunk408, List.forall_mem_cons.2 ⟨chunk409, List.forall_mem_cons.2 ⟨chunk410, List.forall_mem_cons.2 ⟨chunk411, List.forall_mem_cons.2 ⟨chunk412, List.forall_mem_cons.2 ⟨chunk413, List.forall_mem_cons.2 ⟨chunk414, List.forall_mem_cons.2 ⟨chunk415, List.forall_mem_cons.2 ⟨chunk416, List.forall_mem_cons.2 ⟨chunk417, List.forall_mem_cons.2 ⟨chunk418, List.forall_mem_cons.2 ⟨chunk419, List.forall_mem_cons.2 ⟨chunk420, List.forall_mem_cons.2 ⟨chunk421, List.forall_mem_cons.2 ⟨chunk422, List.forall_mem_cons.2 ⟨chunk423, List.forall_mem_cons.2 ⟨chunk424, List.forall_mem_cons.2 ⟨chunk425, List.forall_mem_cons.2 ⟨chunk426, List.forall_mem_cons.2 ⟨chunk427, List.forall_mem_cons.2 ⟨chunk428, List.forall_mem_cons.2 ⟨chunk429, List.forall_mem_cons.2 ⟨chunk430, List.forall_mem_cons.2 ⟨chunk431, List.forall_mem_cons.2 ⟨chunk432, List.forall_mem_cons.2 ⟨chunk433, List.forall_mem_cons.2 ⟨chunk434, List.forall_mem_cons.2 ⟨chunk435, List.forall_mem_cons.2 ⟨chunk436, List.forall_mem_cons.2 ⟨chunk437, List.forall_mem_cons.2 ⟨chunk438, List.forall_mem_cons.2 ⟨chunk439, List.forall_mem_cons.2 ⟨chunk440, List.forall_mem_cons.2 ⟨chunk441, List.forall_mem_cons.2 ⟨chunk442, List.forall_mem_cons.2 ⟨chunk443, List.forall_mem_cons.2 ⟨chunk444, List.forall_mem_cons.2 ⟨chunk445, List.forall_mem_cons.2 ⟨chunk446, List.forall_mem_cons.2 ⟨chunk447, List.forall_mem_cons.2 ⟨chunk448, List.forall_mem_cons.2 ⟨chunk449, List.forall_mem_cons.2 ⟨chunk450, List.forall_mem_cons.2 ⟨chunk451, List.forall_mem_cons.2 ⟨chunk452, List.forall_mem_cons.2 ⟨chunk453, List.forall_mem_cons.2 ⟨chunk454, List.forall_mem_cons.2 ⟨chunk455, List.forall_mem_cons.2 ⟨chunk456, List.forall_mem_cons.2 ⟨chunk457, List.forall_mem_cons.2 ⟨chunk458, List.forall_mem_cons.2 ⟨chunk459, List.forall_mem_cons.2 ⟨chunk460, List.forall_mem_cons.2 ⟨chunk461, List.forall_mem_cons.2 ⟨chunk462, List.forall_mem_cons.2 ⟨chunk463, List.forall_mem_cons.2 ⟨chunk464, List.forall_mem_cons.2 ⟨chunk465, List.forall_mem_cons.2 ⟨chunk466, List.forall_mem_cons.2 ⟨chunk467, List.forall_mem_cons.2 ⟨chunk468, List.forall_mem_cons.2 ⟨chunk469, List.forall_mem_cons.2 ⟨chunk470, List.forall_mem_cons.2 ⟨chunk471, List.forall_mem_cons.2 ⟨chunk472, List.forall_mem_cons.2 ⟨chunk473, List.forall_mem_cons.2 ⟨chunk474, List.forall_mem_cons.2 ⟨chunk475, List.forall_mem_cons.2 ⟨chunk476, List.forall_mem_cons.2 ⟨chunk477, List.forall_mem_cons.2 ⟨chunk478, List.forall_mem_cons.2 ⟨chunk479, List.forall_mem_cons.2 ⟨chunk480, List.forall_mem_cons.2 ⟨chunk481, List.forall_mem_cons.2 ⟨chunk482, List.forall_mem_cons.2 ⟨chunk483, List.forall_mem_cons.2 ⟨chunk484, List.forall_mem_cons.2 ⟨chunk485, List.forall_mem_cons.2 ⟨chunk486, List.forall_mem_cons.2 ⟨chunk487, List.forall_mem_cons.2 ⟨chunk488, List.forall_mem_cons.2 ⟨chunk489, List.forall_mem_cons.2 ⟨chunk490, List.forall_mem_cons.2 ⟨chunk491, List.forall_mem_cons.2 ⟨chunk492, List.forall_mem_cons.2 ⟨chunk493, List.forall_mem_cons.2 ⟨chunk494, List.forall_mem_cons.2 ⟨chunk495, List.forall_mem_cons.2 ⟨chunk496, List.forall_mem_cons.2 ⟨chunk497, List.forall_mem_cons.2 ⟨chunk498, List.forall_mem_cons.2 ⟨chunk499, List.forall_mem_cons.2 ⟨chunk500, List.forall_mem_cons.2 ⟨chunk501, List.forall_mem_cons.2 ⟨chunk502, List.forall_mem_cons.2 ⟨chunk503, List.forall_mem_cons.2 ⟨chunk504, List.forall_mem_cons.2 ⟨chunk505, List.forall_mem_cons.2 ⟨chunk506, List.forall_mem_cons.2 ⟨chunk507, List.forall_mem_cons.2 ⟨chunk508, List.forall_mem_cons.2 ⟨chunk509, List.forall_mem_cons.2 ⟨chunk510, List.forall_mem_cons.2 ⟨chunk511, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem Q_of_length (b : List Bool) (hb : b.length = 15) (hne : b ≠ List.replicate 15 true) :
    Q b := by
  have hp : (b.take 9).length = 9 := by simp [hb]
  have hs : (b.drop 9).length = 6 := by simp [hb]
  have h1 : b.take 9 ∈ allBits 9 := by have := mem_allBits (b.take 9); rwa [hp] at this
  have h2 : b.drop 9 ∈ allBits 6 := by have := mem_allBits (b.drop 9); rwa [hs] at this
  have h := all_chunks (b.take 9) h1 (b.drop 9) h2
  rw [List.take_append_drop] at h
  exact h hne

theorem ofBits_replicate : (ofBits (List.replicate 15 true) : Finset (Fin 15)) = Finset.univ := by
  decide +kernel

theorem dist_lt (x y : Fin 15) : G.dist x y < 4 := by
  rw [dist_eq]; have := D_le x y; omega

theorem not_isMResolving (W : Finset (Fin 15)) (hW : W ≠ Finset.univ) : ¬ IsMResolving G W := by
  set b := List.ofFn (fun i : Fin 15 => decide (i ∈ W)) with hbdef
  have hWb : W = ofBits b := eq_ofBits W
  have hb : b.length = 15 := by simp [hbdef]
  have hne : b ≠ List.replicate 15 true := by
    intro h; apply hW; rw [hWb, h, ofBits_replicate]
  obtain ⟨u, v, huv, h⟩ := Q_of_length b hb hne
  rw [hWb]
  exact not_isMResolving_of_counts G _ u v huv 4 dist_lt (by simpa only [dist_eq] using h)

theorem univ_counts : ∀ u v : Fin 15, u ≠ v → ∃ d, d < 4 ∧
    ((Finset.univ : Finset (Fin 15)).filter (fun w => D u w = d)).card ≠
    ((Finset.univ : Finset (Fin 15)).filter (fun w => D v w = d)).card := by
  decide +kernel

theorem isMResolving_univ : IsMResolving G Finset.univ := by
  apply isMResolving_of_counts
  intro u v huv
  obtain ⟨d, -, hd⟩ := univ_counts u v huv
  exact ⟨d, by simpa only [dist_eq] using hd⟩

theorem mdim_eq : mdim G = 15 := by
  apply le_antisymm
  · calc mdim G ≤ ((Finset.univ : Finset (Fin 15)).card : ℕ∞) :=
          iInf₂_le (f := fun (W : Finset (Fin 15)) (_ : IsMResolving G W) => (W.card : ℕ∞))
            Finset.univ isMResolving_univ
      _ = 15 := by simp
  · refine le_iInf₂ (fun W hW => ?_)
    by_cases h : W = Finset.univ
    · subst h; simp
    · exact absurd hW (not_isMResolving W h)

end MultisetDim.Graph15
