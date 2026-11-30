module

public import MultisetDim.Graph16
public import MultisetDim.Counting

@[expose] public section

/-!
# No proper subset of `V(G)` is m-resolving, so `mdim G = 16`

Each subset `W` is written as a bit list `p ++ s` with `p` of length 10 and `s` of length 6. For every prefix `p`
a kernel computation finds, for each `s`, two distinct vertices with the same number of landmarks
at each distance.
-/

set_option linter.unusedSectionVars false

namespace MultisetDim.Graph16

/-- Two distinct vertices have the same distance counts towards `ofBits b`. -/
def Q (b : List Bool) : Prop := ∃ u v : Fin 16, u ≠ v ∧ ∀ d < 4,
  ((ofBits b : Finset (Fin 16)).filter (fun w => D u w = d)).card =
  ((ofBits b : Finset (Fin 16)).filter (fun w => D v w = d)).card

instance (b : List Bool) : Decidable (Q b) := by unfold Q; infer_instance

/-- The predicate checked for each prefix. -/
def R (p : List Bool) : Prop := ∀ s ∈ allBits 6, p ++ s ≠ List.replicate 16 true → Q (p ++ s)

instance (p : List Bool) : Decidable (R p) := by unfold R; infer_instance

theorem chunk0 : R [false, false, false, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk1 : R [true, false, false, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk2 : R [false, true, false, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk3 : R [true, true, false, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk4 : R [false, false, true, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk5 : R [true, false, true, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk6 : R [false, true, true, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk7 : R [true, true, true, false, false, false, false, false, false, false] := by decide +kernel

theorem chunk8 : R [false, false, false, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk9 : R [true, false, false, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk10 : R [false, true, false, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk11 : R [true, true, false, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk12 : R [false, false, true, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk13 : R [true, false, true, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk14 : R [false, true, true, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk15 : R [true, true, true, true, false, false, false, false, false, false] := by decide +kernel

theorem chunk16 : R [false, false, false, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk17 : R [true, false, false, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk18 : R [false, true, false, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk19 : R [true, true, false, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk20 : R [false, false, true, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk21 : R [true, false, true, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk22 : R [false, true, true, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk23 : R [true, true, true, false, true, false, false, false, false, false] := by decide +kernel

theorem chunk24 : R [false, false, false, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk25 : R [true, false, false, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk26 : R [false, true, false, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk27 : R [true, true, false, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk28 : R [false, false, true, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk29 : R [true, false, true, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk30 : R [false, true, true, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk31 : R [true, true, true, true, true, false, false, false, false, false] := by decide +kernel

theorem chunk32 : R [false, false, false, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk33 : R [true, false, false, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk34 : R [false, true, false, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk35 : R [true, true, false, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk36 : R [false, false, true, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk37 : R [true, false, true, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk38 : R [false, true, true, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk39 : R [true, true, true, false, false, true, false, false, false, false] := by decide +kernel

theorem chunk40 : R [false, false, false, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk41 : R [true, false, false, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk42 : R [false, true, false, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk43 : R [true, true, false, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk44 : R [false, false, true, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk45 : R [true, false, true, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk46 : R [false, true, true, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk47 : R [true, true, true, true, false, true, false, false, false, false] := by decide +kernel

theorem chunk48 : R [false, false, false, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk49 : R [true, false, false, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk50 : R [false, true, false, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk51 : R [true, true, false, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk52 : R [false, false, true, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk53 : R [true, false, true, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk54 : R [false, true, true, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk55 : R [true, true, true, false, true, true, false, false, false, false] := by decide +kernel

theorem chunk56 : R [false, false, false, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk57 : R [true, false, false, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk58 : R [false, true, false, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk59 : R [true, true, false, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk60 : R [false, false, true, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk61 : R [true, false, true, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk62 : R [false, true, true, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk63 : R [true, true, true, true, true, true, false, false, false, false] := by decide +kernel

theorem chunk64 : R [false, false, false, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk65 : R [true, false, false, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk66 : R [false, true, false, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk67 : R [true, true, false, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk68 : R [false, false, true, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk69 : R [true, false, true, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk70 : R [false, true, true, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk71 : R [true, true, true, false, false, false, true, false, false, false] := by decide +kernel

theorem chunk72 : R [false, false, false, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk73 : R [true, false, false, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk74 : R [false, true, false, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk75 : R [true, true, false, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk76 : R [false, false, true, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk77 : R [true, false, true, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk78 : R [false, true, true, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk79 : R [true, true, true, true, false, false, true, false, false, false] := by decide +kernel

theorem chunk80 : R [false, false, false, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk81 : R [true, false, false, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk82 : R [false, true, false, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk83 : R [true, true, false, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk84 : R [false, false, true, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk85 : R [true, false, true, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk86 : R [false, true, true, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk87 : R [true, true, true, false, true, false, true, false, false, false] := by decide +kernel

theorem chunk88 : R [false, false, false, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk89 : R [true, false, false, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk90 : R [false, true, false, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk91 : R [true, true, false, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk92 : R [false, false, true, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk93 : R [true, false, true, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk94 : R [false, true, true, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk95 : R [true, true, true, true, true, false, true, false, false, false] := by decide +kernel

theorem chunk96 : R [false, false, false, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk97 : R [true, false, false, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk98 : R [false, true, false, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk99 : R [true, true, false, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk100 : R [false, false, true, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk101 : R [true, false, true, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk102 : R [false, true, true, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk103 : R [true, true, true, false, false, true, true, false, false, false] := by decide +kernel

theorem chunk104 : R [false, false, false, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk105 : R [true, false, false, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk106 : R [false, true, false, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk107 : R [true, true, false, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk108 : R [false, false, true, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk109 : R [true, false, true, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk110 : R [false, true, true, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk111 : R [true, true, true, true, false, true, true, false, false, false] := by decide +kernel

theorem chunk112 : R [false, false, false, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk113 : R [true, false, false, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk114 : R [false, true, false, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk115 : R [true, true, false, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk116 : R [false, false, true, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk117 : R [true, false, true, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk118 : R [false, true, true, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk119 : R [true, true, true, false, true, true, true, false, false, false] := by decide +kernel

theorem chunk120 : R [false, false, false, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk121 : R [true, false, false, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk122 : R [false, true, false, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk123 : R [true, true, false, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk124 : R [false, false, true, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk125 : R [true, false, true, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk126 : R [false, true, true, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk127 : R [true, true, true, true, true, true, true, false, false, false] := by decide +kernel

theorem chunk128 : R [false, false, false, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk129 : R [true, false, false, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk130 : R [false, true, false, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk131 : R [true, true, false, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk132 : R [false, false, true, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk133 : R [true, false, true, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk134 : R [false, true, true, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk135 : R [true, true, true, false, false, false, false, true, false, false] := by decide +kernel

theorem chunk136 : R [false, false, false, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk137 : R [true, false, false, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk138 : R [false, true, false, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk139 : R [true, true, false, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk140 : R [false, false, true, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk141 : R [true, false, true, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk142 : R [false, true, true, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk143 : R [true, true, true, true, false, false, false, true, false, false] := by decide +kernel

theorem chunk144 : R [false, false, false, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk145 : R [true, false, false, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk146 : R [false, true, false, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk147 : R [true, true, false, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk148 : R [false, false, true, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk149 : R [true, false, true, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk150 : R [false, true, true, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk151 : R [true, true, true, false, true, false, false, true, false, false] := by decide +kernel

theorem chunk152 : R [false, false, false, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk153 : R [true, false, false, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk154 : R [false, true, false, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk155 : R [true, true, false, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk156 : R [false, false, true, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk157 : R [true, false, true, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk158 : R [false, true, true, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk159 : R [true, true, true, true, true, false, false, true, false, false] := by decide +kernel

theorem chunk160 : R [false, false, false, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk161 : R [true, false, false, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk162 : R [false, true, false, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk163 : R [true, true, false, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk164 : R [false, false, true, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk165 : R [true, false, true, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk166 : R [false, true, true, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk167 : R [true, true, true, false, false, true, false, true, false, false] := by decide +kernel

theorem chunk168 : R [false, false, false, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk169 : R [true, false, false, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk170 : R [false, true, false, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk171 : R [true, true, false, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk172 : R [false, false, true, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk173 : R [true, false, true, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk174 : R [false, true, true, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk175 : R [true, true, true, true, false, true, false, true, false, false] := by decide +kernel

theorem chunk176 : R [false, false, false, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk177 : R [true, false, false, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk178 : R [false, true, false, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk179 : R [true, true, false, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk180 : R [false, false, true, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk181 : R [true, false, true, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk182 : R [false, true, true, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk183 : R [true, true, true, false, true, true, false, true, false, false] := by decide +kernel

theorem chunk184 : R [false, false, false, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk185 : R [true, false, false, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk186 : R [false, true, false, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk187 : R [true, true, false, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk188 : R [false, false, true, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk189 : R [true, false, true, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk190 : R [false, true, true, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk191 : R [true, true, true, true, true, true, false, true, false, false] := by decide +kernel

theorem chunk192 : R [false, false, false, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk193 : R [true, false, false, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk194 : R [false, true, false, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk195 : R [true, true, false, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk196 : R [false, false, true, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk197 : R [true, false, true, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk198 : R [false, true, true, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk199 : R [true, true, true, false, false, false, true, true, false, false] := by decide +kernel

theorem chunk200 : R [false, false, false, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk201 : R [true, false, false, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk202 : R [false, true, false, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk203 : R [true, true, false, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk204 : R [false, false, true, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk205 : R [true, false, true, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk206 : R [false, true, true, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk207 : R [true, true, true, true, false, false, true, true, false, false] := by decide +kernel

theorem chunk208 : R [false, false, false, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk209 : R [true, false, false, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk210 : R [false, true, false, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk211 : R [true, true, false, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk212 : R [false, false, true, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk213 : R [true, false, true, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk214 : R [false, true, true, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk215 : R [true, true, true, false, true, false, true, true, false, false] := by decide +kernel

theorem chunk216 : R [false, false, false, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk217 : R [true, false, false, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk218 : R [false, true, false, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk219 : R [true, true, false, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk220 : R [false, false, true, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk221 : R [true, false, true, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk222 : R [false, true, true, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk223 : R [true, true, true, true, true, false, true, true, false, false] := by decide +kernel

theorem chunk224 : R [false, false, false, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk225 : R [true, false, false, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk226 : R [false, true, false, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk227 : R [true, true, false, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk228 : R [false, false, true, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk229 : R [true, false, true, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk230 : R [false, true, true, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk231 : R [true, true, true, false, false, true, true, true, false, false] := by decide +kernel

theorem chunk232 : R [false, false, false, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk233 : R [true, false, false, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk234 : R [false, true, false, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk235 : R [true, true, false, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk236 : R [false, false, true, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk237 : R [true, false, true, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk238 : R [false, true, true, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk239 : R [true, true, true, true, false, true, true, true, false, false] := by decide +kernel

theorem chunk240 : R [false, false, false, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk241 : R [true, false, false, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk242 : R [false, true, false, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk243 : R [true, true, false, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk244 : R [false, false, true, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk245 : R [true, false, true, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk246 : R [false, true, true, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk247 : R [true, true, true, false, true, true, true, true, false, false] := by decide +kernel

theorem chunk248 : R [false, false, false, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk249 : R [true, false, false, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk250 : R [false, true, false, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk251 : R [true, true, false, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk252 : R [false, false, true, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk253 : R [true, false, true, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk254 : R [false, true, true, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk255 : R [true, true, true, true, true, true, true, true, false, false] := by decide +kernel

theorem chunk256 : R [false, false, false, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk257 : R [true, false, false, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk258 : R [false, true, false, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk259 : R [true, true, false, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk260 : R [false, false, true, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk261 : R [true, false, true, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk262 : R [false, true, true, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk263 : R [true, true, true, false, false, false, false, false, true, false] := by decide +kernel

theorem chunk264 : R [false, false, false, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk265 : R [true, false, false, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk266 : R [false, true, false, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk267 : R [true, true, false, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk268 : R [false, false, true, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk269 : R [true, false, true, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk270 : R [false, true, true, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk271 : R [true, true, true, true, false, false, false, false, true, false] := by decide +kernel

theorem chunk272 : R [false, false, false, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk273 : R [true, false, false, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk274 : R [false, true, false, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk275 : R [true, true, false, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk276 : R [false, false, true, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk277 : R [true, false, true, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk278 : R [false, true, true, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk279 : R [true, true, true, false, true, false, false, false, true, false] := by decide +kernel

theorem chunk280 : R [false, false, false, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk281 : R [true, false, false, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk282 : R [false, true, false, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk283 : R [true, true, false, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk284 : R [false, false, true, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk285 : R [true, false, true, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk286 : R [false, true, true, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk287 : R [true, true, true, true, true, false, false, false, true, false] := by decide +kernel

theorem chunk288 : R [false, false, false, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk289 : R [true, false, false, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk290 : R [false, true, false, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk291 : R [true, true, false, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk292 : R [false, false, true, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk293 : R [true, false, true, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk294 : R [false, true, true, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk295 : R [true, true, true, false, false, true, false, false, true, false] := by decide +kernel

theorem chunk296 : R [false, false, false, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk297 : R [true, false, false, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk298 : R [false, true, false, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk299 : R [true, true, false, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk300 : R [false, false, true, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk301 : R [true, false, true, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk302 : R [false, true, true, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk303 : R [true, true, true, true, false, true, false, false, true, false] := by decide +kernel

theorem chunk304 : R [false, false, false, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk305 : R [true, false, false, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk306 : R [false, true, false, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk307 : R [true, true, false, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk308 : R [false, false, true, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk309 : R [true, false, true, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk310 : R [false, true, true, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk311 : R [true, true, true, false, true, true, false, false, true, false] := by decide +kernel

theorem chunk312 : R [false, false, false, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk313 : R [true, false, false, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk314 : R [false, true, false, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk315 : R [true, true, false, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk316 : R [false, false, true, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk317 : R [true, false, true, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk318 : R [false, true, true, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk319 : R [true, true, true, true, true, true, false, false, true, false] := by decide +kernel

theorem chunk320 : R [false, false, false, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk321 : R [true, false, false, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk322 : R [false, true, false, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk323 : R [true, true, false, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk324 : R [false, false, true, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk325 : R [true, false, true, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk326 : R [false, true, true, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk327 : R [true, true, true, false, false, false, true, false, true, false] := by decide +kernel

theorem chunk328 : R [false, false, false, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk329 : R [true, false, false, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk330 : R [false, true, false, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk331 : R [true, true, false, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk332 : R [false, false, true, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk333 : R [true, false, true, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk334 : R [false, true, true, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk335 : R [true, true, true, true, false, false, true, false, true, false] := by decide +kernel

theorem chunk336 : R [false, false, false, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk337 : R [true, false, false, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk338 : R [false, true, false, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk339 : R [true, true, false, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk340 : R [false, false, true, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk341 : R [true, false, true, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk342 : R [false, true, true, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk343 : R [true, true, true, false, true, false, true, false, true, false] := by decide +kernel

theorem chunk344 : R [false, false, false, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk345 : R [true, false, false, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk346 : R [false, true, false, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk347 : R [true, true, false, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk348 : R [false, false, true, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk349 : R [true, false, true, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk350 : R [false, true, true, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk351 : R [true, true, true, true, true, false, true, false, true, false] := by decide +kernel

theorem chunk352 : R [false, false, false, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk353 : R [true, false, false, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk354 : R [false, true, false, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk355 : R [true, true, false, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk356 : R [false, false, true, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk357 : R [true, false, true, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk358 : R [false, true, true, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk359 : R [true, true, true, false, false, true, true, false, true, false] := by decide +kernel

theorem chunk360 : R [false, false, false, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk361 : R [true, false, false, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk362 : R [false, true, false, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk363 : R [true, true, false, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk364 : R [false, false, true, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk365 : R [true, false, true, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk366 : R [false, true, true, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk367 : R [true, true, true, true, false, true, true, false, true, false] := by decide +kernel

theorem chunk368 : R [false, false, false, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk369 : R [true, false, false, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk370 : R [false, true, false, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk371 : R [true, true, false, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk372 : R [false, false, true, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk373 : R [true, false, true, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk374 : R [false, true, true, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk375 : R [true, true, true, false, true, true, true, false, true, false] := by decide +kernel

theorem chunk376 : R [false, false, false, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk377 : R [true, false, false, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk378 : R [false, true, false, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk379 : R [true, true, false, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk380 : R [false, false, true, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk381 : R [true, false, true, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk382 : R [false, true, true, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk383 : R [true, true, true, true, true, true, true, false, true, false] := by decide +kernel

theorem chunk384 : R [false, false, false, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk385 : R [true, false, false, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk386 : R [false, true, false, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk387 : R [true, true, false, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk388 : R [false, false, true, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk389 : R [true, false, true, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk390 : R [false, true, true, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk391 : R [true, true, true, false, false, false, false, true, true, false] := by decide +kernel

theorem chunk392 : R [false, false, false, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk393 : R [true, false, false, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk394 : R [false, true, false, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk395 : R [true, true, false, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk396 : R [false, false, true, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk397 : R [true, false, true, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk398 : R [false, true, true, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk399 : R [true, true, true, true, false, false, false, true, true, false] := by decide +kernel

theorem chunk400 : R [false, false, false, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk401 : R [true, false, false, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk402 : R [false, true, false, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk403 : R [true, true, false, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk404 : R [false, false, true, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk405 : R [true, false, true, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk406 : R [false, true, true, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk407 : R [true, true, true, false, true, false, false, true, true, false] := by decide +kernel

theorem chunk408 : R [false, false, false, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk409 : R [true, false, false, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk410 : R [false, true, false, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk411 : R [true, true, false, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk412 : R [false, false, true, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk413 : R [true, false, true, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk414 : R [false, true, true, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk415 : R [true, true, true, true, true, false, false, true, true, false] := by decide +kernel

theorem chunk416 : R [false, false, false, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk417 : R [true, false, false, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk418 : R [false, true, false, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk419 : R [true, true, false, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk420 : R [false, false, true, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk421 : R [true, false, true, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk422 : R [false, true, true, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk423 : R [true, true, true, false, false, true, false, true, true, false] := by decide +kernel

theorem chunk424 : R [false, false, false, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk425 : R [true, false, false, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk426 : R [false, true, false, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk427 : R [true, true, false, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk428 : R [false, false, true, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk429 : R [true, false, true, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk430 : R [false, true, true, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk431 : R [true, true, true, true, false, true, false, true, true, false] := by decide +kernel

theorem chunk432 : R [false, false, false, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk433 : R [true, false, false, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk434 : R [false, true, false, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk435 : R [true, true, false, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk436 : R [false, false, true, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk437 : R [true, false, true, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk438 : R [false, true, true, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk439 : R [true, true, true, false, true, true, false, true, true, false] := by decide +kernel

theorem chunk440 : R [false, false, false, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk441 : R [true, false, false, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk442 : R [false, true, false, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk443 : R [true, true, false, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk444 : R [false, false, true, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk445 : R [true, false, true, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk446 : R [false, true, true, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk447 : R [true, true, true, true, true, true, false, true, true, false] := by decide +kernel

theorem chunk448 : R [false, false, false, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk449 : R [true, false, false, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk450 : R [false, true, false, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk451 : R [true, true, false, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk452 : R [false, false, true, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk453 : R [true, false, true, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk454 : R [false, true, true, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk455 : R [true, true, true, false, false, false, true, true, true, false] := by decide +kernel

theorem chunk456 : R [false, false, false, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk457 : R [true, false, false, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk458 : R [false, true, false, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk459 : R [true, true, false, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk460 : R [false, false, true, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk461 : R [true, false, true, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk462 : R [false, true, true, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk463 : R [true, true, true, true, false, false, true, true, true, false] := by decide +kernel

theorem chunk464 : R [false, false, false, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk465 : R [true, false, false, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk466 : R [false, true, false, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk467 : R [true, true, false, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk468 : R [false, false, true, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk469 : R [true, false, true, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk470 : R [false, true, true, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk471 : R [true, true, true, false, true, false, true, true, true, false] := by decide +kernel

theorem chunk472 : R [false, false, false, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk473 : R [true, false, false, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk474 : R [false, true, false, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk475 : R [true, true, false, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk476 : R [false, false, true, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk477 : R [true, false, true, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk478 : R [false, true, true, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk479 : R [true, true, true, true, true, false, true, true, true, false] := by decide +kernel

theorem chunk480 : R [false, false, false, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk481 : R [true, false, false, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk482 : R [false, true, false, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk483 : R [true, true, false, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk484 : R [false, false, true, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk485 : R [true, false, true, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk486 : R [false, true, true, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk487 : R [true, true, true, false, false, true, true, true, true, false] := by decide +kernel

theorem chunk488 : R [false, false, false, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk489 : R [true, false, false, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk490 : R [false, true, false, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk491 : R [true, true, false, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk492 : R [false, false, true, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk493 : R [true, false, true, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk494 : R [false, true, true, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk495 : R [true, true, true, true, false, true, true, true, true, false] := by decide +kernel

theorem chunk496 : R [false, false, false, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk497 : R [true, false, false, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk498 : R [false, true, false, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk499 : R [true, true, false, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk500 : R [false, false, true, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk501 : R [true, false, true, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk502 : R [false, true, true, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk503 : R [true, true, true, false, true, true, true, true, true, false] := by decide +kernel

theorem chunk504 : R [false, false, false, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk505 : R [true, false, false, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk506 : R [false, true, false, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk507 : R [true, true, false, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk508 : R [false, false, true, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk509 : R [true, false, true, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk510 : R [false, true, true, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk511 : R [true, true, true, true, true, true, true, true, true, false] := by decide +kernel

theorem chunk512 : R [false, false, false, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk513 : R [true, false, false, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk514 : R [false, true, false, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk515 : R [true, true, false, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk516 : R [false, false, true, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk517 : R [true, false, true, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk518 : R [false, true, true, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk519 : R [true, true, true, false, false, false, false, false, false, true] := by decide +kernel

theorem chunk520 : R [false, false, false, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk521 : R [true, false, false, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk522 : R [false, true, false, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk523 : R [true, true, false, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk524 : R [false, false, true, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk525 : R [true, false, true, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk526 : R [false, true, true, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk527 : R [true, true, true, true, false, false, false, false, false, true] := by decide +kernel

theorem chunk528 : R [false, false, false, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk529 : R [true, false, false, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk530 : R [false, true, false, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk531 : R [true, true, false, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk532 : R [false, false, true, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk533 : R [true, false, true, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk534 : R [false, true, true, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk535 : R [true, true, true, false, true, false, false, false, false, true] := by decide +kernel

theorem chunk536 : R [false, false, false, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk537 : R [true, false, false, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk538 : R [false, true, false, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk539 : R [true, true, false, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk540 : R [false, false, true, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk541 : R [true, false, true, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk542 : R [false, true, true, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk543 : R [true, true, true, true, true, false, false, false, false, true] := by decide +kernel

theorem chunk544 : R [false, false, false, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk545 : R [true, false, false, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk546 : R [false, true, false, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk547 : R [true, true, false, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk548 : R [false, false, true, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk549 : R [true, false, true, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk550 : R [false, true, true, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk551 : R [true, true, true, false, false, true, false, false, false, true] := by decide +kernel

theorem chunk552 : R [false, false, false, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk553 : R [true, false, false, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk554 : R [false, true, false, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk555 : R [true, true, false, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk556 : R [false, false, true, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk557 : R [true, false, true, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk558 : R [false, true, true, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk559 : R [true, true, true, true, false, true, false, false, false, true] := by decide +kernel

theorem chunk560 : R [false, false, false, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk561 : R [true, false, false, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk562 : R [false, true, false, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk563 : R [true, true, false, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk564 : R [false, false, true, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk565 : R [true, false, true, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk566 : R [false, true, true, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk567 : R [true, true, true, false, true, true, false, false, false, true] := by decide +kernel

theorem chunk568 : R [false, false, false, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk569 : R [true, false, false, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk570 : R [false, true, false, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk571 : R [true, true, false, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk572 : R [false, false, true, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk573 : R [true, false, true, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk574 : R [false, true, true, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk575 : R [true, true, true, true, true, true, false, false, false, true] := by decide +kernel

theorem chunk576 : R [false, false, false, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk577 : R [true, false, false, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk578 : R [false, true, false, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk579 : R [true, true, false, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk580 : R [false, false, true, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk581 : R [true, false, true, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk582 : R [false, true, true, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk583 : R [true, true, true, false, false, false, true, false, false, true] := by decide +kernel

theorem chunk584 : R [false, false, false, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk585 : R [true, false, false, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk586 : R [false, true, false, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk587 : R [true, true, false, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk588 : R [false, false, true, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk589 : R [true, false, true, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk590 : R [false, true, true, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk591 : R [true, true, true, true, false, false, true, false, false, true] := by decide +kernel

theorem chunk592 : R [false, false, false, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk593 : R [true, false, false, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk594 : R [false, true, false, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk595 : R [true, true, false, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk596 : R [false, false, true, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk597 : R [true, false, true, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk598 : R [false, true, true, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk599 : R [true, true, true, false, true, false, true, false, false, true] := by decide +kernel

theorem chunk600 : R [false, false, false, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk601 : R [true, false, false, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk602 : R [false, true, false, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk603 : R [true, true, false, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk604 : R [false, false, true, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk605 : R [true, false, true, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk606 : R [false, true, true, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk607 : R [true, true, true, true, true, false, true, false, false, true] := by decide +kernel

theorem chunk608 : R [false, false, false, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk609 : R [true, false, false, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk610 : R [false, true, false, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk611 : R [true, true, false, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk612 : R [false, false, true, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk613 : R [true, false, true, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk614 : R [false, true, true, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk615 : R [true, true, true, false, false, true, true, false, false, true] := by decide +kernel

theorem chunk616 : R [false, false, false, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk617 : R [true, false, false, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk618 : R [false, true, false, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk619 : R [true, true, false, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk620 : R [false, false, true, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk621 : R [true, false, true, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk622 : R [false, true, true, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk623 : R [true, true, true, true, false, true, true, false, false, true] := by decide +kernel

theorem chunk624 : R [false, false, false, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk625 : R [true, false, false, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk626 : R [false, true, false, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk627 : R [true, true, false, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk628 : R [false, false, true, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk629 : R [true, false, true, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk630 : R [false, true, true, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk631 : R [true, true, true, false, true, true, true, false, false, true] := by decide +kernel

theorem chunk632 : R [false, false, false, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk633 : R [true, false, false, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk634 : R [false, true, false, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk635 : R [true, true, false, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk636 : R [false, false, true, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk637 : R [true, false, true, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk638 : R [false, true, true, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk639 : R [true, true, true, true, true, true, true, false, false, true] := by decide +kernel

theorem chunk640 : R [false, false, false, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk641 : R [true, false, false, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk642 : R [false, true, false, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk643 : R [true, true, false, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk644 : R [false, false, true, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk645 : R [true, false, true, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk646 : R [false, true, true, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk647 : R [true, true, true, false, false, false, false, true, false, true] := by decide +kernel

theorem chunk648 : R [false, false, false, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk649 : R [true, false, false, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk650 : R [false, true, false, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk651 : R [true, true, false, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk652 : R [false, false, true, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk653 : R [true, false, true, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk654 : R [false, true, true, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk655 : R [true, true, true, true, false, false, false, true, false, true] := by decide +kernel

theorem chunk656 : R [false, false, false, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk657 : R [true, false, false, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk658 : R [false, true, false, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk659 : R [true, true, false, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk660 : R [false, false, true, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk661 : R [true, false, true, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk662 : R [false, true, true, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk663 : R [true, true, true, false, true, false, false, true, false, true] := by decide +kernel

theorem chunk664 : R [false, false, false, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk665 : R [true, false, false, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk666 : R [false, true, false, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk667 : R [true, true, false, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk668 : R [false, false, true, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk669 : R [true, false, true, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk670 : R [false, true, true, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk671 : R [true, true, true, true, true, false, false, true, false, true] := by decide +kernel

theorem chunk672 : R [false, false, false, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk673 : R [true, false, false, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk674 : R [false, true, false, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk675 : R [true, true, false, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk676 : R [false, false, true, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk677 : R [true, false, true, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk678 : R [false, true, true, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk679 : R [true, true, true, false, false, true, false, true, false, true] := by decide +kernel

theorem chunk680 : R [false, false, false, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk681 : R [true, false, false, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk682 : R [false, true, false, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk683 : R [true, true, false, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk684 : R [false, false, true, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk685 : R [true, false, true, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk686 : R [false, true, true, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk687 : R [true, true, true, true, false, true, false, true, false, true] := by decide +kernel

theorem chunk688 : R [false, false, false, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk689 : R [true, false, false, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk690 : R [false, true, false, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk691 : R [true, true, false, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk692 : R [false, false, true, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk693 : R [true, false, true, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk694 : R [false, true, true, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk695 : R [true, true, true, false, true, true, false, true, false, true] := by decide +kernel

theorem chunk696 : R [false, false, false, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk697 : R [true, false, false, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk698 : R [false, true, false, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk699 : R [true, true, false, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk700 : R [false, false, true, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk701 : R [true, false, true, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk702 : R [false, true, true, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk703 : R [true, true, true, true, true, true, false, true, false, true] := by decide +kernel

theorem chunk704 : R [false, false, false, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk705 : R [true, false, false, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk706 : R [false, true, false, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk707 : R [true, true, false, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk708 : R [false, false, true, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk709 : R [true, false, true, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk710 : R [false, true, true, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk711 : R [true, true, true, false, false, false, true, true, false, true] := by decide +kernel

theorem chunk712 : R [false, false, false, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk713 : R [true, false, false, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk714 : R [false, true, false, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk715 : R [true, true, false, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk716 : R [false, false, true, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk717 : R [true, false, true, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk718 : R [false, true, true, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk719 : R [true, true, true, true, false, false, true, true, false, true] := by decide +kernel

theorem chunk720 : R [false, false, false, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk721 : R [true, false, false, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk722 : R [false, true, false, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk723 : R [true, true, false, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk724 : R [false, false, true, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk725 : R [true, false, true, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk726 : R [false, true, true, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk727 : R [true, true, true, false, true, false, true, true, false, true] := by decide +kernel

theorem chunk728 : R [false, false, false, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk729 : R [true, false, false, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk730 : R [false, true, false, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk731 : R [true, true, false, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk732 : R [false, false, true, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk733 : R [true, false, true, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk734 : R [false, true, true, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk735 : R [true, true, true, true, true, false, true, true, false, true] := by decide +kernel

theorem chunk736 : R [false, false, false, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk737 : R [true, false, false, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk738 : R [false, true, false, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk739 : R [true, true, false, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk740 : R [false, false, true, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk741 : R [true, false, true, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk742 : R [false, true, true, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk743 : R [true, true, true, false, false, true, true, true, false, true] := by decide +kernel

theorem chunk744 : R [false, false, false, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk745 : R [true, false, false, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk746 : R [false, true, false, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk747 : R [true, true, false, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk748 : R [false, false, true, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk749 : R [true, false, true, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk750 : R [false, true, true, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk751 : R [true, true, true, true, false, true, true, true, false, true] := by decide +kernel

theorem chunk752 : R [false, false, false, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk753 : R [true, false, false, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk754 : R [false, true, false, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk755 : R [true, true, false, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk756 : R [false, false, true, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk757 : R [true, false, true, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk758 : R [false, true, true, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk759 : R [true, true, true, false, true, true, true, true, false, true] := by decide +kernel

theorem chunk760 : R [false, false, false, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk761 : R [true, false, false, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk762 : R [false, true, false, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk763 : R [true, true, false, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk764 : R [false, false, true, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk765 : R [true, false, true, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk766 : R [false, true, true, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk767 : R [true, true, true, true, true, true, true, true, false, true] := by decide +kernel

theorem chunk768 : R [false, false, false, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk769 : R [true, false, false, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk770 : R [false, true, false, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk771 : R [true, true, false, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk772 : R [false, false, true, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk773 : R [true, false, true, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk774 : R [false, true, true, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk775 : R [true, true, true, false, false, false, false, false, true, true] := by decide +kernel

theorem chunk776 : R [false, false, false, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk777 : R [true, false, false, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk778 : R [false, true, false, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk779 : R [true, true, false, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk780 : R [false, false, true, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk781 : R [true, false, true, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk782 : R [false, true, true, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk783 : R [true, true, true, true, false, false, false, false, true, true] := by decide +kernel

theorem chunk784 : R [false, false, false, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk785 : R [true, false, false, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk786 : R [false, true, false, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk787 : R [true, true, false, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk788 : R [false, false, true, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk789 : R [true, false, true, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk790 : R [false, true, true, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk791 : R [true, true, true, false, true, false, false, false, true, true] := by decide +kernel

theorem chunk792 : R [false, false, false, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk793 : R [true, false, false, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk794 : R [false, true, false, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk795 : R [true, true, false, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk796 : R [false, false, true, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk797 : R [true, false, true, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk798 : R [false, true, true, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk799 : R [true, true, true, true, true, false, false, false, true, true] := by decide +kernel

theorem chunk800 : R [false, false, false, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk801 : R [true, false, false, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk802 : R [false, true, false, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk803 : R [true, true, false, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk804 : R [false, false, true, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk805 : R [true, false, true, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk806 : R [false, true, true, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk807 : R [true, true, true, false, false, true, false, false, true, true] := by decide +kernel

theorem chunk808 : R [false, false, false, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk809 : R [true, false, false, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk810 : R [false, true, false, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk811 : R [true, true, false, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk812 : R [false, false, true, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk813 : R [true, false, true, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk814 : R [false, true, true, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk815 : R [true, true, true, true, false, true, false, false, true, true] := by decide +kernel

theorem chunk816 : R [false, false, false, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk817 : R [true, false, false, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk818 : R [false, true, false, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk819 : R [true, true, false, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk820 : R [false, false, true, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk821 : R [true, false, true, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk822 : R [false, true, true, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk823 : R [true, true, true, false, true, true, false, false, true, true] := by decide +kernel

theorem chunk824 : R [false, false, false, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk825 : R [true, false, false, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk826 : R [false, true, false, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk827 : R [true, true, false, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk828 : R [false, false, true, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk829 : R [true, false, true, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk830 : R [false, true, true, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk831 : R [true, true, true, true, true, true, false, false, true, true] := by decide +kernel

theorem chunk832 : R [false, false, false, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk833 : R [true, false, false, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk834 : R [false, true, false, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk835 : R [true, true, false, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk836 : R [false, false, true, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk837 : R [true, false, true, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk838 : R [false, true, true, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk839 : R [true, true, true, false, false, false, true, false, true, true] := by decide +kernel

theorem chunk840 : R [false, false, false, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk841 : R [true, false, false, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk842 : R [false, true, false, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk843 : R [true, true, false, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk844 : R [false, false, true, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk845 : R [true, false, true, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk846 : R [false, true, true, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk847 : R [true, true, true, true, false, false, true, false, true, true] := by decide +kernel

theorem chunk848 : R [false, false, false, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk849 : R [true, false, false, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk850 : R [false, true, false, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk851 : R [true, true, false, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk852 : R [false, false, true, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk853 : R [true, false, true, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk854 : R [false, true, true, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk855 : R [true, true, true, false, true, false, true, false, true, true] := by decide +kernel

theorem chunk856 : R [false, false, false, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk857 : R [true, false, false, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk858 : R [false, true, false, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk859 : R [true, true, false, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk860 : R [false, false, true, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk861 : R [true, false, true, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk862 : R [false, true, true, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk863 : R [true, true, true, true, true, false, true, false, true, true] := by decide +kernel

theorem chunk864 : R [false, false, false, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk865 : R [true, false, false, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk866 : R [false, true, false, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk867 : R [true, true, false, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk868 : R [false, false, true, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk869 : R [true, false, true, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk870 : R [false, true, true, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk871 : R [true, true, true, false, false, true, true, false, true, true] := by decide +kernel

theorem chunk872 : R [false, false, false, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk873 : R [true, false, false, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk874 : R [false, true, false, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk875 : R [true, true, false, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk876 : R [false, false, true, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk877 : R [true, false, true, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk878 : R [false, true, true, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk879 : R [true, true, true, true, false, true, true, false, true, true] := by decide +kernel

theorem chunk880 : R [false, false, false, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk881 : R [true, false, false, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk882 : R [false, true, false, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk883 : R [true, true, false, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk884 : R [false, false, true, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk885 : R [true, false, true, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk886 : R [false, true, true, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk887 : R [true, true, true, false, true, true, true, false, true, true] := by decide +kernel

theorem chunk888 : R [false, false, false, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk889 : R [true, false, false, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk890 : R [false, true, false, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk891 : R [true, true, false, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk892 : R [false, false, true, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk893 : R [true, false, true, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk894 : R [false, true, true, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk895 : R [true, true, true, true, true, true, true, false, true, true] := by decide +kernel

theorem chunk896 : R [false, false, false, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk897 : R [true, false, false, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk898 : R [false, true, false, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk899 : R [true, true, false, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk900 : R [false, false, true, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk901 : R [true, false, true, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk902 : R [false, true, true, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk903 : R [true, true, true, false, false, false, false, true, true, true] := by decide +kernel

theorem chunk904 : R [false, false, false, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk905 : R [true, false, false, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk906 : R [false, true, false, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk907 : R [true, true, false, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk908 : R [false, false, true, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk909 : R [true, false, true, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk910 : R [false, true, true, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk911 : R [true, true, true, true, false, false, false, true, true, true] := by decide +kernel

theorem chunk912 : R [false, false, false, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk913 : R [true, false, false, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk914 : R [false, true, false, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk915 : R [true, true, false, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk916 : R [false, false, true, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk917 : R [true, false, true, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk918 : R [false, true, true, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk919 : R [true, true, true, false, true, false, false, true, true, true] := by decide +kernel

theorem chunk920 : R [false, false, false, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk921 : R [true, false, false, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk922 : R [false, true, false, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk923 : R [true, true, false, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk924 : R [false, false, true, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk925 : R [true, false, true, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk926 : R [false, true, true, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk927 : R [true, true, true, true, true, false, false, true, true, true] := by decide +kernel

theorem chunk928 : R [false, false, false, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk929 : R [true, false, false, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk930 : R [false, true, false, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk931 : R [true, true, false, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk932 : R [false, false, true, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk933 : R [true, false, true, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk934 : R [false, true, true, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk935 : R [true, true, true, false, false, true, false, true, true, true] := by decide +kernel

theorem chunk936 : R [false, false, false, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk937 : R [true, false, false, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk938 : R [false, true, false, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk939 : R [true, true, false, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk940 : R [false, false, true, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk941 : R [true, false, true, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk942 : R [false, true, true, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk943 : R [true, true, true, true, false, true, false, true, true, true] := by decide +kernel

theorem chunk944 : R [false, false, false, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk945 : R [true, false, false, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk946 : R [false, true, false, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk947 : R [true, true, false, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk948 : R [false, false, true, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk949 : R [true, false, true, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk950 : R [false, true, true, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk951 : R [true, true, true, false, true, true, false, true, true, true] := by decide +kernel

theorem chunk952 : R [false, false, false, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk953 : R [true, false, false, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk954 : R [false, true, false, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk955 : R [true, true, false, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk956 : R [false, false, true, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk957 : R [true, false, true, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk958 : R [false, true, true, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk959 : R [true, true, true, true, true, true, false, true, true, true] := by decide +kernel

theorem chunk960 : R [false, false, false, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk961 : R [true, false, false, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk962 : R [false, true, false, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk963 : R [true, true, false, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk964 : R [false, false, true, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk965 : R [true, false, true, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk966 : R [false, true, true, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk967 : R [true, true, true, false, false, false, true, true, true, true] := by decide +kernel

theorem chunk968 : R [false, false, false, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk969 : R [true, false, false, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk970 : R [false, true, false, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk971 : R [true, true, false, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk972 : R [false, false, true, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk973 : R [true, false, true, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk974 : R [false, true, true, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk975 : R [true, true, true, true, false, false, true, true, true, true] := by decide +kernel

theorem chunk976 : R [false, false, false, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk977 : R [true, false, false, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk978 : R [false, true, false, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk979 : R [true, true, false, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk980 : R [false, false, true, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk981 : R [true, false, true, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk982 : R [false, true, true, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk983 : R [true, true, true, false, true, false, true, true, true, true] := by decide +kernel

theorem chunk984 : R [false, false, false, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk985 : R [true, false, false, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk986 : R [false, true, false, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk987 : R [true, true, false, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk988 : R [false, false, true, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk989 : R [true, false, true, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk990 : R [false, true, true, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk991 : R [true, true, true, true, true, false, true, true, true, true] := by decide +kernel

theorem chunk992 : R [false, false, false, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk993 : R [true, false, false, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk994 : R [false, true, false, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk995 : R [true, true, false, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk996 : R [false, false, true, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk997 : R [true, false, true, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk998 : R [false, true, true, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk999 : R [true, true, true, false, false, true, true, true, true, true] := by decide +kernel

theorem chunk1000 : R [false, false, false, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk1001 : R [true, false, false, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk1002 : R [false, true, false, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk1003 : R [true, true, false, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk1004 : R [false, false, true, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk1005 : R [true, false, true, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk1006 : R [false, true, true, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk1007 : R [true, true, true, true, false, true, true, true, true, true] := by decide +kernel

theorem chunk1008 : R [false, false, false, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk1009 : R [true, false, false, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk1010 : R [false, true, false, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk1011 : R [true, true, false, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk1012 : R [false, false, true, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk1013 : R [true, false, true, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk1014 : R [false, true, true, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk1015 : R [true, true, true, false, true, true, true, true, true, true] := by decide +kernel

theorem chunk1016 : R [false, false, false, true, true, true, true, true, true, true] := by decide +kernel

theorem chunk1017 : R [true, false, false, true, true, true, true, true, true, true] := by decide +kernel

theorem chunk1018 : R [false, true, false, true, true, true, true, true, true, true] := by decide +kernel

theorem chunk1019 : R [true, true, false, true, true, true, true, true, true, true] := by decide +kernel

theorem chunk1020 : R [false, false, true, true, true, true, true, true, true, true] := by decide +kernel

theorem chunk1021 : R [true, false, true, true, true, true, true, true, true, true] := by decide +kernel

theorem chunk1022 : R [false, true, true, true, true, true, true, true, true, true] := by decide +kernel

theorem chunk1023 : R [true, true, true, true, true, true, true, true, true, true] := by decide +kernel

set_option maxRecDepth 100000 in
theorem allBitsK : allBits 10 = [[false, false, false, false, false, false, false, false, false, false], [true, false, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false, false], [true, true, false, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false, false], [true, false, true, false, false, false, false, false, false, false], [false, true, true, false, false, false, false, false, false, false], [true, true, true, false, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false, false], [true, false, false, true, false, false, false, false, false, false], [false, true, false, true, false, false, false, false, false, false], [true, true, false, true, false, false, false, false, false, false], [false, false, true, true, false, false, false, false, false, false], [true, false, true, true, false, false, false, false, false, false], [false, true, true, true, false, false, false, false, false, false], [true, true, true, true, false, false, false, false, false, false], [false, false, false, false, true, false, false, false, false, false], [true, false, false, false, true, false, false, false, false, false], [false, true, false, false, true, false, false, false, false, false], [true, true, false, false, true, false, false, false, false, false], [false, false, true, false, true, false, false, false, false, false], [true, false, true, false, true, false, false, false, false, false], [false, true, true, false, true, false, false, false, false, false], [true, true, true, false, true, false, false, false, false, false], [false, false, false, true, true, false, false, false, false, false], [true, false, false, true, true, false, false, false, false, false], [false, true, false, true, true, false, false, false, false, false], [true, true, false, true, true, false, false, false, false, false], [false, false, true, true, true, false, false, false, false, false], [true, false, true, true, true, false, false, false, false, false], [false, true, true, true, true, false, false, false, false, false], [true, true, true, true, true, false, false, false, false, false], [false, false, false, false, false, true, false, false, false, false], [true, false, false, false, false, true, false, false, false, false], [false, true, false, false, false, true, false, false, false, false], [true, true, false, false, false, true, false, false, false, false], [false, false, true, false, false, true, false, false, false, false], [true, false, true, false, false, true, false, false, false, false], [false, true, true, false, false, true, false, false, false, false], [true, true, true, false, false, true, false, false, false, false], [false, false, false, true, false, true, false, false, false, false], [true, false, false, true, false, true, false, false, false, false], [false, true, false, true, false, true, false, false, false, false], [true, true, false, true, false, true, false, false, false, false], [false, false, true, true, false, true, false, false, false, false], [true, false, true, true, false, true, false, false, false, false], [false, true, true, true, false, true, false, false, false, false], [true, true, true, true, false, true, false, false, false, false], [false, false, false, false, true, true, false, false, false, false], [true, false, false, false, true, true, false, false, false, false], [false, true, false, false, true, true, false, false, false, false], [true, true, false, false, true, true, false, false, false, false], [false, false, true, false, true, true, false, false, false, false], [true, false, true, false, true, true, false, false, false, false], [false, true, true, false, true, true, false, false, false, false], [true, true, true, false, true, true, false, false, false, false], [false, false, false, true, true, true, false, false, false, false], [true, false, false, true, true, true, false, false, false, false], [false, true, false, true, true, true, false, false, false, false], [true, true, false, true, true, true, false, false, false, false], [false, false, true, true, true, true, false, false, false, false], [true, false, true, true, true, true, false, false, false, false], [false, true, true, true, true, true, false, false, false, false], [true, true, true, true, true, true, false, false, false, false], [false, false, false, false, false, false, true, false, false, false], [true, false, false, false, false, false, true, false, false, false], [false, true, false, false, false, false, true, false, false, false], [true, true, false, false, false, false, true, false, false, false], [false, false, true, false, false, false, true, false, false, false], [true, false, true, false, false, false, true, false, false, false], [false, true, true, false, false, false, true, false, false, false], [true, true, true, false, false, false, true, false, false, false], [false, false, false, true, false, false, true, false, false, false], [true, false, false, true, false, false, true, false, false, false], [false, true, false, true, false, false, true, false, false, false], [true, true, false, true, false, false, true, false, false, false], [false, false, true, true, false, false, true, false, false, false], [true, false, true, true, false, false, true, false, false, false], [false, true, true, true, false, false, true, false, false, false], [true, true, true, true, false, false, true, false, false, false], [false, false, false, false, true, false, true, false, false, false], [true, false, false, false, true, false, true, false, false, false], [false, true, false, false, true, false, true, false, false, false], [true, true, false, false, true, false, true, false, false, false], [false, false, true, false, true, false, true, false, false, false], [true, false, true, false, true, false, true, false, false, false], [false, true, true, false, true, false, true, false, false, false], [true, true, true, false, true, false, true, false, false, false], [false, false, false, true, true, false, true, false, false, false], [true, false, false, true, true, false, true, false, false, false], [false, true, false, true, true, false, true, false, false, false], [true, true, false, true, true, false, true, false, false, false], [false, false, true, true, true, false, true, false, false, false], [true, false, true, true, true, false, true, false, false, false], [false, true, true, true, true, false, true, false, false, false], [true, true, true, true, true, false, true, false, false, false], [false, false, false, false, false, true, true, false, false, false], [true, false, false, false, false, true, true, false, false, false], [false, true, false, false, false, true, true, false, false, false], [true, true, false, false, false, true, true, false, false, false], [false, false, true, false, false, true, true, false, false, false], [true, false, true, false, false, true, true, false, false, false], [false, true, true, false, false, true, true, false, false, false], [true, true, true, false, false, true, true, false, false, false], [false, false, false, true, false, true, true, false, false, false], [true, false, false, true, false, true, true, false, false, false], [false, true, false, true, false, true, true, false, false, false], [true, true, false, true, false, true, true, false, false, false], [false, false, true, true, false, true, true, false, false, false], [true, false, true, true, false, true, true, false, false, false], [false, true, true, true, false, true, true, false, false, false], [true, true, true, true, false, true, true, false, false, false], [false, false, false, false, true, true, true, false, false, false], [true, false, false, false, true, true, true, false, false, false], [false, true, false, false, true, true, true, false, false, false], [true, true, false, false, true, true, true, false, false, false], [false, false, true, false, true, true, true, false, false, false], [true, false, true, false, true, true, true, false, false, false], [false, true, true, false, true, true, true, false, false, false], [true, true, true, false, true, true, true, false, false, false], [false, false, false, true, true, true, true, false, false, false], [true, false, false, true, true, true, true, false, false, false], [false, true, false, true, true, true, true, false, false, false], [true, true, false, true, true, true, true, false, false, false], [false, false, true, true, true, true, true, false, false, false], [true, false, true, true, true, true, true, false, false, false], [false, true, true, true, true, true, true, false, false, false], [true, true, true, true, true, true, true, false, false, false], [false, false, false, false, false, false, false, true, false, false], [true, false, false, false, false, false, false, true, false, false], [false, true, false, false, false, false, false, true, false, false], [true, true, false, false, false, false, false, true, false, false], [false, false, true, false, false, false, false, true, false, false], [true, false, true, false, false, false, false, true, false, false], [false, true, true, false, false, false, false, true, false, false], [true, true, true, false, false, false, false, true, false, false], [false, false, false, true, false, false, false, true, false, false], [true, false, false, true, false, false, false, true, false, false], [false, true, false, true, false, false, false, true, false, false], [true, true, false, true, false, false, false, true, false, false], [false, false, true, true, false, false, false, true, false, false], [true, false, true, true, false, false, false, true, false, false], [false, true, true, true, false, false, false, true, false, false], [true, true, true, true, false, false, false, true, false, false], [false, false, false, false, true, false, false, true, false, false], [true, false, false, false, true, false, false, true, false, false], [false, true, false, false, true, false, false, true, false, false], [true, true, false, false, true, false, false, true, false, false], [false, false, true, false, true, false, false, true, false, false], [true, false, true, false, true, false, false, true, false, false], [false, true, true, false, true, false, false, true, false, false], [true, true, true, false, true, false, false, true, false, false], [false, false, false, true, true, false, false, true, false, false], [true, false, false, true, true, false, false, true, false, false], [false, true, false, true, true, false, false, true, false, false], [true, true, false, true, true, false, false, true, false, false], [false, false, true, true, true, false, false, true, false, false], [true, false, true, true, true, false, false, true, false, false], [false, true, true, true, true, false, false, true, false, false], [true, true, true, true, true, false, false, true, false, false], [false, false, false, false, false, true, false, true, false, false], [true, false, false, false, false, true, false, true, false, false], [false, true, false, false, false, true, false, true, false, false], [true, true, false, false, false, true, false, true, false, false], [false, false, true, false, false, true, false, true, false, false], [true, false, true, false, false, true, false, true, false, false], [false, true, true, false, false, true, false, true, false, false], [true, true, true, false, false, true, false, true, false, false], [false, false, false, true, false, true, false, true, false, false], [true, false, false, true, false, true, false, true, false, false], [false, true, false, true, false, true, false, true, false, false], [true, true, false, true, false, true, false, true, false, false], [false, false, true, true, false, true, false, true, false, false], [true, false, true, true, false, true, false, true, false, false], [false, true, true, true, false, true, false, true, false, false], [true, true, true, true, false, true, false, true, false, false], [false, false, false, false, true, true, false, true, false, false], [true, false, false, false, true, true, false, true, false, false], [false, true, false, false, true, true, false, true, false, false], [true, true, false, false, true, true, false, true, false, false], [false, false, true, false, true, true, false, true, false, false], [true, false, true, false, true, true, false, true, false, false], [false, true, true, false, true, true, false, true, false, false], [true, true, true, false, true, true, false, true, false, false], [false, false, false, true, true, true, false, true, false, false], [true, false, false, true, true, true, false, true, false, false], [false, true, false, true, true, true, false, true, false, false], [true, true, false, true, true, true, false, true, false, false], [false, false, true, true, true, true, false, true, false, false], [true, false, true, true, true, true, false, true, false, false], [false, true, true, true, true, true, false, true, false, false], [true, true, true, true, true, true, false, true, false, false], [false, false, false, false, false, false, true, true, false, false], [true, false, false, false, false, false, true, true, false, false], [false, true, false, false, false, false, true, true, false, false], [true, true, false, false, false, false, true, true, false, false], [false, false, true, false, false, false, true, true, false, false], [true, false, true, false, false, false, true, true, false, false], [false, true, true, false, false, false, true, true, false, false], [true, true, true, false, false, false, true, true, false, false], [false, false, false, true, false, false, true, true, false, false], [true, false, false, true, false, false, true, true, false, false], [false, true, false, true, false, false, true, true, false, false], [true, true, false, true, false, false, true, true, false, false], [false, false, true, true, false, false, true, true, false, false], [true, false, true, true, false, false, true, true, false, false], [false, true, true, true, false, false, true, true, false, false], [true, true, true, true, false, false, true, true, false, false], [false, false, false, false, true, false, true, true, false, false], [true, false, false, false, true, false, true, true, false, false], [false, true, false, false, true, false, true, true, false, false], [true, true, false, false, true, false, true, true, false, false], [false, false, true, false, true, false, true, true, false, false], [true, false, true, false, true, false, true, true, false, false], [false, true, true, false, true, false, true, true, false, false], [true, true, true, false, true, false, true, true, false, false], [false, false, false, true, true, false, true, true, false, false], [true, false, false, true, true, false, true, true, false, false], [false, true, false, true, true, false, true, true, false, false], [true, true, false, true, true, false, true, true, false, false], [false, false, true, true, true, false, true, true, false, false], [true, false, true, true, true, false, true, true, false, false], [false, true, true, true, true, false, true, true, false, false], [true, true, true, true, true, false, true, true, false, false], [false, false, false, false, false, true, true, true, false, false], [true, false, false, false, false, true, true, true, false, false], [false, true, false, false, false, true, true, true, false, false], [true, true, false, false, false, true, true, true, false, false], [false, false, true, false, false, true, true, true, false, false], [true, false, true, false, false, true, true, true, false, false], [false, true, true, false, false, true, true, true, false, false], [true, true, true, false, false, true, true, true, false, false], [false, false, false, true, false, true, true, true, false, false], [true, false, false, true, false, true, true, true, false, false], [false, true, false, true, false, true, true, true, false, false], [true, true, false, true, false, true, true, true, false, false], [false, false, true, true, false, true, true, true, false, false], [true, false, true, true, false, true, true, true, false, false], [false, true, true, true, false, true, true, true, false, false], [true, true, true, true, false, true, true, true, false, false], [false, false, false, false, true, true, true, true, false, false], [true, false, false, false, true, true, true, true, false, false], [false, true, false, false, true, true, true, true, false, false], [true, true, false, false, true, true, true, true, false, false], [false, false, true, false, true, true, true, true, false, false], [true, false, true, false, true, true, true, true, false, false], [false, true, true, false, true, true, true, true, false, false], [true, true, true, false, true, true, true, true, false, false], [false, false, false, true, true, true, true, true, false, false], [true, false, false, true, true, true, true, true, false, false], [false, true, false, true, true, true, true, true, false, false], [true, true, false, true, true, true, true, true, false, false], [false, false, true, true, true, true, true, true, false, false], [true, false, true, true, true, true, true, true, false, false], [false, true, true, true, true, true, true, true, false, false], [true, true, true, true, true, true, true, true, false, false], [false, false, false, false, false, false, false, false, true, false], [true, false, false, false, false, false, false, false, true, false], [false, true, false, false, false, false, false, false, true, false], [true, true, false, false, false, false, false, false, true, false], [false, false, true, false, false, false, false, false, true, false], [true, false, true, false, false, false, false, false, true, false], [false, true, true, false, false, false, false, false, true, false], [true, true, true, false, false, false, false, false, true, false], [false, false, false, true, false, false, false, false, true, false], [true, false, false, true, false, false, false, false, true, false], [false, true, false, true, false, false, false, false, true, false], [true, true, false, true, false, false, false, false, true, false], [false, false, true, true, false, false, false, false, true, false], [true, false, true, true, false, false, false, false, true, false], [false, true, true, true, false, false, false, false, true, false], [true, true, true, true, false, false, false, false, true, false], [false, false, false, false, true, false, false, false, true, false], [true, false, false, false, true, false, false, false, true, false], [false, true, false, false, true, false, false, false, true, false], [true, true, false, false, true, false, false, false, true, false], [false, false, true, false, true, false, false, false, true, false], [true, false, true, false, true, false, false, false, true, false], [false, true, true, false, true, false, false, false, true, false], [true, true, true, false, true, false, false, false, true, false], [false, false, false, true, true, false, false, false, true, false], [true, false, false, true, true, false, false, false, true, false], [false, true, false, true, true, false, false, false, true, false], [true, true, false, true, true, false, false, false, true, false], [false, false, true, true, true, false, false, false, true, false], [true, false, true, true, true, false, false, false, true, false], [false, true, true, true, true, false, false, false, true, false], [true, true, true, true, true, false, false, false, true, false], [false, false, false, false, false, true, false, false, true, false], [true, false, false, false, false, true, false, false, true, false], [false, true, false, false, false, true, false, false, true, false], [true, true, false, false, false, true, false, false, true, false], [false, false, true, false, false, true, false, false, true, false], [true, false, true, false, false, true, false, false, true, false], [false, true, true, false, false, true, false, false, true, false], [true, true, true, false, false, true, false, false, true, false], [false, false, false, true, false, true, false, false, true, false], [true, false, false, true, false, true, false, false, true, false], [false, true, false, true, false, true, false, false, true, false], [true, true, false, true, false, true, false, false, true, false], [false, false, true, true, false, true, false, false, true, false], [true, false, true, true, false, true, false, false, true, false], [false, true, true, true, false, true, false, false, true, false], [true, true, true, true, false, true, false, false, true, false], [false, false, false, false, true, true, false, false, true, false], [true, false, false, false, true, true, false, false, true, false], [false, true, false, false, true, true, false, false, true, false], [true, true, false, false, true, true, false, false, true, false], [false, false, true, false, true, true, false, false, true, false], [true, false, true, false, true, true, false, false, true, false], [false, true, true, false, true, true, false, false, true, false], [true, true, true, false, true, true, false, false, true, false], [false, false, false, true, true, true, false, false, true, false], [true, false, false, true, true, true, false, false, true, false], [false, true, false, true, true, true, false, false, true, false], [true, true, false, true, true, true, false, false, true, false], [false, false, true, true, true, true, false, false, true, false], [true, false, true, true, true, true, false, false, true, false], [false, true, true, true, true, true, false, false, true, false], [true, true, true, true, true, true, false, false, true, false], [false, false, false, false, false, false, true, false, true, false], [true, false, false, false, false, false, true, false, true, false], [false, true, false, false, false, false, true, false, true, false], [true, true, false, false, false, false, true, false, true, false], [false, false, true, false, false, false, true, false, true, false], [true, false, true, false, false, false, true, false, true, false], [false, true, true, false, false, false, true, false, true, false], [true, true, true, false, false, false, true, false, true, false], [false, false, false, true, false, false, true, false, true, false], [true, false, false, true, false, false, true, false, true, false], [false, true, false, true, false, false, true, false, true, false], [true, true, false, true, false, false, true, false, true, false], [false, false, true, true, false, false, true, false, true, false], [true, false, true, true, false, false, true, false, true, false], [false, true, true, true, false, false, true, false, true, false], [true, true, true, true, false, false, true, false, true, false], [false, false, false, false, true, false, true, false, true, false], [true, false, false, false, true, false, true, false, true, false], [false, true, false, false, true, false, true, false, true, false], [true, true, false, false, true, false, true, false, true, false], [false, false, true, false, true, false, true, false, true, false], [true, false, true, false, true, false, true, false, true, false], [false, true, true, false, true, false, true, false, true, false], [true, true, true, false, true, false, true, false, true, false], [false, false, false, true, true, false, true, false, true, false], [true, false, false, true, true, false, true, false, true, false], [false, true, false, true, true, false, true, false, true, false], [true, true, false, true, true, false, true, false, true, false], [false, false, true, true, true, false, true, false, true, false], [true, false, true, true, true, false, true, false, true, false], [false, true, true, true, true, false, true, false, true, false], [true, true, true, true, true, false, true, false, true, false], [false, false, false, false, false, true, true, false, true, false], [true, false, false, false, false, true, true, false, true, false], [false, true, false, false, false, true, true, false, true, false], [true, true, false, false, false, true, true, false, true, false], [false, false, true, false, false, true, true, false, true, false], [true, false, true, false, false, true, true, false, true, false], [false, true, true, false, false, true, true, false, true, false], [true, true, true, false, false, true, true, false, true, false], [false, false, false, true, false, true, true, false, true, false], [true, false, false, true, false, true, true, false, true, false], [false, true, false, true, false, true, true, false, true, false], [true, true, false, true, false, true, true, false, true, false], [false, false, true, true, false, true, true, false, true, false], [true, false, true, true, false, true, true, false, true, false], [false, true, true, true, false, true, true, false, true, false], [true, true, true, true, false, true, true, false, true, false], [false, false, false, false, true, true, true, false, true, false], [true, false, false, false, true, true, true, false, true, false], [false, true, false, false, true, true, true, false, true, false], [true, true, false, false, true, true, true, false, true, false], [false, false, true, false, true, true, true, false, true, false], [true, false, true, false, true, true, true, false, true, false], [false, true, true, false, true, true, true, false, true, false], [true, true, true, false, true, true, true, false, true, false], [false, false, false, true, true, true, true, false, true, false], [true, false, false, true, true, true, true, false, true, false], [false, true, false, true, true, true, true, false, true, false], [true, true, false, true, true, true, true, false, true, false], [false, false, true, true, true, true, true, false, true, false], [true, false, true, true, true, true, true, false, true, false], [false, true, true, true, true, true, true, false, true, false], [true, true, true, true, true, true, true, false, true, false], [false, false, false, false, false, false, false, true, true, false], [true, false, false, false, false, false, false, true, true, false], [false, true, false, false, false, false, false, true, true, false], [true, true, false, false, false, false, false, true, true, false], [false, false, true, false, false, false, false, true, true, false], [true, false, true, false, false, false, false, true, true, false], [false, true, true, false, false, false, false, true, true, false], [true, true, true, false, false, false, false, true, true, false], [false, false, false, true, false, false, false, true, true, false], [true, false, false, true, false, false, false, true, true, false], [false, true, false, true, false, false, false, true, true, false], [true, true, false, true, false, false, false, true, true, false], [false, false, true, true, false, false, false, true, true, false], [true, false, true, true, false, false, false, true, true, false], [false, true, true, true, false, false, false, true, true, false], [true, true, true, true, false, false, false, true, true, false], [false, false, false, false, true, false, false, true, true, false], [true, false, false, false, true, false, false, true, true, false], [false, true, false, false, true, false, false, true, true, false], [true, true, false, false, true, false, false, true, true, false], [false, false, true, false, true, false, false, true, true, false], [true, false, true, false, true, false, false, true, true, false], [false, true, true, false, true, false, false, true, true, false], [true, true, true, false, true, false, false, true, true, false], [false, false, false, true, true, false, false, true, true, false], [true, false, false, true, true, false, false, true, true, false], [false, true, false, true, true, false, false, true, true, false], [true, true, false, true, true, false, false, true, true, false], [false, false, true, true, true, false, false, true, true, false], [true, false, true, true, true, false, false, true, true, false], [false, true, true, true, true, false, false, true, true, false], [true, true, true, true, true, false, false, true, true, false], [false, false, false, false, false, true, false, true, true, false], [true, false, false, false, false, true, false, true, true, false], [false, true, false, false, false, true, false, true, true, false], [true, true, false, false, false, true, false, true, true, false], [false, false, true, false, false, true, false, true, true, false], [true, false, true, false, false, true, false, true, true, false], [false, true, true, false, false, true, false, true, true, false], [true, true, true, false, false, true, false, true, true, false], [false, false, false, true, false, true, false, true, true, false], [true, false, false, true, false, true, false, true, true, false], [false, true, false, true, false, true, false, true, true, false], [true, true, false, true, false, true, false, true, true, false], [false, false, true, true, false, true, false, true, true, false], [true, false, true, true, false, true, false, true, true, false], [false, true, true, true, false, true, false, true, true, false], [true, true, true, true, false, true, false, true, true, false], [false, false, false, false, true, true, false, true, true, false], [true, false, false, false, true, true, false, true, true, false], [false, true, false, false, true, true, false, true, true, false], [true, true, false, false, true, true, false, true, true, false], [false, false, true, false, true, true, false, true, true, false], [true, false, true, false, true, true, false, true, true, false], [false, true, true, false, true, true, false, true, true, false], [true, true, true, false, true, true, false, true, true, false], [false, false, false, true, true, true, false, true, true, false], [true, false, false, true, true, true, false, true, true, false], [false, true, false, true, true, true, false, true, true, false], [true, true, false, true, true, true, false, true, true, false], [false, false, true, true, true, true, false, true, true, false], [true, false, true, true, true, true, false, true, true, false], [false, true, true, true, true, true, false, true, true, false], [true, true, true, true, true, true, false, true, true, false], [false, false, false, false, false, false, true, true, true, false], [true, false, false, false, false, false, true, true, true, false], [false, true, false, false, false, false, true, true, true, false], [true, true, false, false, false, false, true, true, true, false], [false, false, true, false, false, false, true, true, true, false], [true, false, true, false, false, false, true, true, true, false], [false, true, true, false, false, false, true, true, true, false], [true, true, true, false, false, false, true, true, true, false], [false, false, false, true, false, false, true, true, true, false], [true, false, false, true, false, false, true, true, true, false], [false, true, false, true, false, false, true, true, true, false], [true, true, false, true, false, false, true, true, true, false], [false, false, true, true, false, false, true, true, true, false], [true, false, true, true, false, false, true, true, true, false], [false, true, true, true, false, false, true, true, true, false], [true, true, true, true, false, false, true, true, true, false], [false, false, false, false, true, false, true, true, true, false], [true, false, false, false, true, false, true, true, true, false], [false, true, false, false, true, false, true, true, true, false], [true, true, false, false, true, false, true, true, true, false], [false, false, true, false, true, false, true, true, true, false], [true, false, true, false, true, false, true, true, true, false], [false, true, true, false, true, false, true, true, true, false], [true, true, true, false, true, false, true, true, true, false], [false, false, false, true, true, false, true, true, true, false], [true, false, false, true, true, false, true, true, true, false], [false, true, false, true, true, false, true, true, true, false], [true, true, false, true, true, false, true, true, true, false], [false, false, true, true, true, false, true, true, true, false], [true, false, true, true, true, false, true, true, true, false], [false, true, true, true, true, false, true, true, true, false], [true, true, true, true, true, false, true, true, true, false], [false, false, false, false, false, true, true, true, true, false], [true, false, false, false, false, true, true, true, true, false], [false, true, false, false, false, true, true, true, true, false], [true, true, false, false, false, true, true, true, true, false], [false, false, true, false, false, true, true, true, true, false], [true, false, true, false, false, true, true, true, true, false], [false, true, true, false, false, true, true, true, true, false], [true, true, true, false, false, true, true, true, true, false], [false, false, false, true, false, true, true, true, true, false], [true, false, false, true, false, true, true, true, true, false], [false, true, false, true, false, true, true, true, true, false], [true, true, false, true, false, true, true, true, true, false], [false, false, true, true, false, true, true, true, true, false], [true, false, true, true, false, true, true, true, true, false], [false, true, true, true, false, true, true, true, true, false], [true, true, true, true, false, true, true, true, true, false], [false, false, false, false, true, true, true, true, true, false], [true, false, false, false, true, true, true, true, true, false], [false, true, false, false, true, true, true, true, true, false], [true, true, false, false, true, true, true, true, true, false], [false, false, true, false, true, true, true, true, true, false], [true, false, true, false, true, true, true, true, true, false], [false, true, true, false, true, true, true, true, true, false], [true, true, true, false, true, true, true, true, true, false], [false, false, false, true, true, true, true, true, true, false], [true, false, false, true, true, true, true, true, true, false], [false, true, false, true, true, true, true, true, true, false], [true, true, false, true, true, true, true, true, true, false], [false, false, true, true, true, true, true, true, true, false], [true, false, true, true, true, true, true, true, true, false], [false, true, true, true, true, true, true, true, true, false], [true, true, true, true, true, true, true, true, true, false], [false, false, false, false, false, false, false, false, false, true], [true, false, false, false, false, false, false, false, false, true], [false, true, false, false, false, false, false, false, false, true], [true, true, false, false, false, false, false, false, false, true], [false, false, true, false, false, false, false, false, false, true], [true, false, true, false, false, false, false, false, false, true], [false, true, true, false, false, false, false, false, false, true], [true, true, true, false, false, false, false, false, false, true], [false, false, false, true, false, false, false, false, false, true], [true, false, false, true, false, false, false, false, false, true], [false, true, false, true, false, false, false, false, false, true], [true, true, false, true, false, false, false, false, false, true], [false, false, true, true, false, false, false, false, false, true], [true, false, true, true, false, false, false, false, false, true], [false, true, true, true, false, false, false, false, false, true], [true, true, true, true, false, false, false, false, false, true], [false, false, false, false, true, false, false, false, false, true], [true, false, false, false, true, false, false, false, false, true], [false, true, false, false, true, false, false, false, false, true], [true, true, false, false, true, false, false, false, false, true], [false, false, true, false, true, false, false, false, false, true], [true, false, true, false, true, false, false, false, false, true], [false, true, true, false, true, false, false, false, false, true], [true, true, true, false, true, false, false, false, false, true], [false, false, false, true, true, false, false, false, false, true], [true, false, false, true, true, false, false, false, false, true], [false, true, false, true, true, false, false, false, false, true], [true, true, false, true, true, false, false, false, false, true], [false, false, true, true, true, false, false, false, false, true], [true, false, true, true, true, false, false, false, false, true], [false, true, true, true, true, false, false, false, false, true], [true, true, true, true, true, false, false, false, false, true], [false, false, false, false, false, true, false, false, false, true], [true, false, false, false, false, true, false, false, false, true], [false, true, false, false, false, true, false, false, false, true], [true, true, false, false, false, true, false, false, false, true], [false, false, true, false, false, true, false, false, false, true], [true, false, true, false, false, true, false, false, false, true], [false, true, true, false, false, true, false, false, false, true], [true, true, true, false, false, true, false, false, false, true], [false, false, false, true, false, true, false, false, false, true], [true, false, false, true, false, true, false, false, false, true], [false, true, false, true, false, true, false, false, false, true], [true, true, false, true, false, true, false, false, false, true], [false, false, true, true, false, true, false, false, false, true], [true, false, true, true, false, true, false, false, false, true], [false, true, true, true, false, true, false, false, false, true], [true, true, true, true, false, true, false, false, false, true], [false, false, false, false, true, true, false, false, false, true], [true, false, false, false, true, true, false, false, false, true], [false, true, false, false, true, true, false, false, false, true], [true, true, false, false, true, true, false, false, false, true], [false, false, true, false, true, true, false, false, false, true], [true, false, true, false, true, true, false, false, false, true], [false, true, true, false, true, true, false, false, false, true], [true, true, true, false, true, true, false, false, false, true], [false, false, false, true, true, true, false, false, false, true], [true, false, false, true, true, true, false, false, false, true], [false, true, false, true, true, true, false, false, false, true], [true, true, false, true, true, true, false, false, false, true], [false, false, true, true, true, true, false, false, false, true], [true, false, true, true, true, true, false, false, false, true], [false, true, true, true, true, true, false, false, false, true], [true, true, true, true, true, true, false, false, false, true], [false, false, false, false, false, false, true, false, false, true], [true, false, false, false, false, false, true, false, false, true], [false, true, false, false, false, false, true, false, false, true], [true, true, false, false, false, false, true, false, false, true], [false, false, true, false, false, false, true, false, false, true], [true, false, true, false, false, false, true, false, false, true], [false, true, true, false, false, false, true, false, false, true], [true, true, true, false, false, false, true, false, false, true], [false, false, false, true, false, false, true, false, false, true], [true, false, false, true, false, false, true, false, false, true], [false, true, false, true, false, false, true, false, false, true], [true, true, false, true, false, false, true, false, false, true], [false, false, true, true, false, false, true, false, false, true], [true, false, true, true, false, false, true, false, false, true], [false, true, true, true, false, false, true, false, false, true], [true, true, true, true, false, false, true, false, false, true], [false, false, false, false, true, false, true, false, false, true], [true, false, false, false, true, false, true, false, false, true], [false, true, false, false, true, false, true, false, false, true], [true, true, false, false, true, false, true, false, false, true], [false, false, true, false, true, false, true, false, false, true], [true, false, true, false, true, false, true, false, false, true], [false, true, true, false, true, false, true, false, false, true], [true, true, true, false, true, false, true, false, false, true], [false, false, false, true, true, false, true, false, false, true], [true, false, false, true, true, false, true, false, false, true], [false, true, false, true, true, false, true, false, false, true], [true, true, false, true, true, false, true, false, false, true], [false, false, true, true, true, false, true, false, false, true], [true, false, true, true, true, false, true, false, false, true], [false, true, true, true, true, false, true, false, false, true], [true, true, true, true, true, false, true, false, false, true], [false, false, false, false, false, true, true, false, false, true], [true, false, false, false, false, true, true, false, false, true], [false, true, false, false, false, true, true, false, false, true], [true, true, false, false, false, true, true, false, false, true], [false, false, true, false, false, true, true, false, false, true], [true, false, true, false, false, true, true, false, false, true], [false, true, true, false, false, true, true, false, false, true], [true, true, true, false, false, true, true, false, false, true], [false, false, false, true, false, true, true, false, false, true], [true, false, false, true, false, true, true, false, false, true], [false, true, false, true, false, true, true, false, false, true], [true, true, false, true, false, true, true, false, false, true], [false, false, true, true, false, true, true, false, false, true], [true, false, true, true, false, true, true, false, false, true], [false, true, true, true, false, true, true, false, false, true], [true, true, true, true, false, true, true, false, false, true], [false, false, false, false, true, true, true, false, false, true], [true, false, false, false, true, true, true, false, false, true], [false, true, false, false, true, true, true, false, false, true], [true, true, false, false, true, true, true, false, false, true], [false, false, true, false, true, true, true, false, false, true], [true, false, true, false, true, true, true, false, false, true], [false, true, true, false, true, true, true, false, false, true], [true, true, true, false, true, true, true, false, false, true], [false, false, false, true, true, true, true, false, false, true], [true, false, false, true, true, true, true, false, false, true], [false, true, false, true, true, true, true, false, false, true], [true, true, false, true, true, true, true, false, false, true], [false, false, true, true, true, true, true, false, false, true], [true, false, true, true, true, true, true, false, false, true], [false, true, true, true, true, true, true, false, false, true], [true, true, true, true, true, true, true, false, false, true], [false, false, false, false, false, false, false, true, false, true], [true, false, false, false, false, false, false, true, false, true], [false, true, false, false, false, false, false, true, false, true], [true, true, false, false, false, false, false, true, false, true], [false, false, true, false, false, false, false, true, false, true], [true, false, true, false, false, false, false, true, false, true], [false, true, true, false, false, false, false, true, false, true], [true, true, true, false, false, false, false, true, false, true], [false, false, false, true, false, false, false, true, false, true], [true, false, false, true, false, false, false, true, false, true], [false, true, false, true, false, false, false, true, false, true], [true, true, false, true, false, false, false, true, false, true], [false, false, true, true, false, false, false, true, false, true], [true, false, true, true, false, false, false, true, false, true], [false, true, true, true, false, false, false, true, false, true], [true, true, true, true, false, false, false, true, false, true], [false, false, false, false, true, false, false, true, false, true], [true, false, false, false, true, false, false, true, false, true], [false, true, false, false, true, false, false, true, false, true], [true, true, false, false, true, false, false, true, false, true], [false, false, true, false, true, false, false, true, false, true], [true, false, true, false, true, false, false, true, false, true], [false, true, true, false, true, false, false, true, false, true], [true, true, true, false, true, false, false, true, false, true], [false, false, false, true, true, false, false, true, false, true], [true, false, false, true, true, false, false, true, false, true], [false, true, false, true, true, false, false, true, false, true], [true, true, false, true, true, false, false, true, false, true], [false, false, true, true, true, false, false, true, false, true], [true, false, true, true, true, false, false, true, false, true], [false, true, true, true, true, false, false, true, false, true], [true, true, true, true, true, false, false, true, false, true], [false, false, false, false, false, true, false, true, false, true], [true, false, false, false, false, true, false, true, false, true], [false, true, false, false, false, true, false, true, false, true], [true, true, false, false, false, true, false, true, false, true], [false, false, true, false, false, true, false, true, false, true], [true, false, true, false, false, true, false, true, false, true], [false, true, true, false, false, true, false, true, false, true], [true, true, true, false, false, true, false, true, false, true], [false, false, false, true, false, true, false, true, false, true], [true, false, false, true, false, true, false, true, false, true], [false, true, false, true, false, true, false, true, false, true], [true, true, false, true, false, true, false, true, false, true], [false, false, true, true, false, true, false, true, false, true], [true, false, true, true, false, true, false, true, false, true], [false, true, true, true, false, true, false, true, false, true], [true, true, true, true, false, true, false, true, false, true], [false, false, false, false, true, true, false, true, false, true], [true, false, false, false, true, true, false, true, false, true], [false, true, false, false, true, true, false, true, false, true], [true, true, false, false, true, true, false, true, false, true], [false, false, true, false, true, true, false, true, false, true], [true, false, true, false, true, true, false, true, false, true], [false, true, true, false, true, true, false, true, false, true], [true, true, true, false, true, true, false, true, false, true], [false, false, false, true, true, true, false, true, false, true], [true, false, false, true, true, true, false, true, false, true], [false, true, false, true, true, true, false, true, false, true], [true, true, false, true, true, true, false, true, false, true], [false, false, true, true, true, true, false, true, false, true], [true, false, true, true, true, true, false, true, false, true], [false, true, true, true, true, true, false, true, false, true], [true, true, true, true, true, true, false, true, false, true], [false, false, false, false, false, false, true, true, false, true], [true, false, false, false, false, false, true, true, false, true], [false, true, false, false, false, false, true, true, false, true], [true, true, false, false, false, false, true, true, false, true], [false, false, true, false, false, false, true, true, false, true], [true, false, true, false, false, false, true, true, false, true], [false, true, true, false, false, false, true, true, false, true], [true, true, true, false, false, false, true, true, false, true], [false, false, false, true, false, false, true, true, false, true], [true, false, false, true, false, false, true, true, false, true], [false, true, false, true, false, false, true, true, false, true], [true, true, false, true, false, false, true, true, false, true], [false, false, true, true, false, false, true, true, false, true], [true, false, true, true, false, false, true, true, false, true], [false, true, true, true, false, false, true, true, false, true], [true, true, true, true, false, false, true, true, false, true], [false, false, false, false, true, false, true, true, false, true], [true, false, false, false, true, false, true, true, false, true], [false, true, false, false, true, false, true, true, false, true], [true, true, false, false, true, false, true, true, false, true], [false, false, true, false, true, false, true, true, false, true], [true, false, true, false, true, false, true, true, false, true], [false, true, true, false, true, false, true, true, false, true], [true, true, true, false, true, false, true, true, false, true], [false, false, false, true, true, false, true, true, false, true], [true, false, false, true, true, false, true, true, false, true], [false, true, false, true, true, false, true, true, false, true], [true, true, false, true, true, false, true, true, false, true], [false, false, true, true, true, false, true, true, false, true], [true, false, true, true, true, false, true, true, false, true], [false, true, true, true, true, false, true, true, false, true], [true, true, true, true, true, false, true, true, false, true], [false, false, false, false, false, true, true, true, false, true], [true, false, false, false, false, true, true, true, false, true], [false, true, false, false, false, true, true, true, false, true], [true, true, false, false, false, true, true, true, false, true], [false, false, true, false, false, true, true, true, false, true], [true, false, true, false, false, true, true, true, false, true], [false, true, true, false, false, true, true, true, false, true], [true, true, true, false, false, true, true, true, false, true], [false, false, false, true, false, true, true, true, false, true], [true, false, false, true, false, true, true, true, false, true], [false, true, false, true, false, true, true, true, false, true], [true, true, false, true, false, true, true, true, false, true], [false, false, true, true, false, true, true, true, false, true], [true, false, true, true, false, true, true, true, false, true], [false, true, true, true, false, true, true, true, false, true], [true, true, true, true, false, true, true, true, false, true], [false, false, false, false, true, true, true, true, false, true], [true, false, false, false, true, true, true, true, false, true], [false, true, false, false, true, true, true, true, false, true], [true, true, false, false, true, true, true, true, false, true], [false, false, true, false, true, true, true, true, false, true], [true, false, true, false, true, true, true, true, false, true], [false, true, true, false, true, true, true, true, false, true], [true, true, true, false, true, true, true, true, false, true], [false, false, false, true, true, true, true, true, false, true], [true, false, false, true, true, true, true, true, false, true], [false, true, false, true, true, true, true, true, false, true], [true, true, false, true, true, true, true, true, false, true], [false, false, true, true, true, true, true, true, false, true], [true, false, true, true, true, true, true, true, false, true], [false, true, true, true, true, true, true, true, false, true], [true, true, true, true, true, true, true, true, false, true], [false, false, false, false, false, false, false, false, true, true], [true, false, false, false, false, false, false, false, true, true], [false, true, false, false, false, false, false, false, true, true], [true, true, false, false, false, false, false, false, true, true], [false, false, true, false, false, false, false, false, true, true], [true, false, true, false, false, false, false, false, true, true], [false, true, true, false, false, false, false, false, true, true], [true, true, true, false, false, false, false, false, true, true], [false, false, false, true, false, false, false, false, true, true], [true, false, false, true, false, false, false, false, true, true], [false, true, false, true, false, false, false, false, true, true], [true, true, false, true, false, false, false, false, true, true], [false, false, true, true, false, false, false, false, true, true], [true, false, true, true, false, false, false, false, true, true], [false, true, true, true, false, false, false, false, true, true], [true, true, true, true, false, false, false, false, true, true], [false, false, false, false, true, false, false, false, true, true], [true, false, false, false, true, false, false, false, true, true], [false, true, false, false, true, false, false, false, true, true], [true, true, false, false, true, false, false, false, true, true], [false, false, true, false, true, false, false, false, true, true], [true, false, true, false, true, false, false, false, true, true], [false, true, true, false, true, false, false, false, true, true], [true, true, true, false, true, false, false, false, true, true], [false, false, false, true, true, false, false, false, true, true], [true, false, false, true, true, false, false, false, true, true], [false, true, false, true, true, false, false, false, true, true], [true, true, false, true, true, false, false, false, true, true], [false, false, true, true, true, false, false, false, true, true], [true, false, true, true, true, false, false, false, true, true], [false, true, true, true, true, false, false, false, true, true], [true, true, true, true, true, false, false, false, true, true], [false, false, false, false, false, true, false, false, true, true], [true, false, false, false, false, true, false, false, true, true], [false, true, false, false, false, true, false, false, true, true], [true, true, false, false, false, true, false, false, true, true], [false, false, true, false, false, true, false, false, true, true], [true, false, true, false, false, true, false, false, true, true], [false, true, true, false, false, true, false, false, true, true], [true, true, true, false, false, true, false, false, true, true], [false, false, false, true, false, true, false, false, true, true], [true, false, false, true, false, true, false, false, true, true], [false, true, false, true, false, true, false, false, true, true], [true, true, false, true, false, true, false, false, true, true], [false, false, true, true, false, true, false, false, true, true], [true, false, true, true, false, true, false, false, true, true], [false, true, true, true, false, true, false, false, true, true], [true, true, true, true, false, true, false, false, true, true], [false, false, false, false, true, true, false, false, true, true], [true, false, false, false, true, true, false, false, true, true], [false, true, false, false, true, true, false, false, true, true], [true, true, false, false, true, true, false, false, true, true], [false, false, true, false, true, true, false, false, true, true], [true, false, true, false, true, true, false, false, true, true], [false, true, true, false, true, true, false, false, true, true], [true, true, true, false, true, true, false, false, true, true], [false, false, false, true, true, true, false, false, true, true], [true, false, false, true, true, true, false, false, true, true], [false, true, false, true, true, true, false, false, true, true], [true, true, false, true, true, true, false, false, true, true], [false, false, true, true, true, true, false, false, true, true], [true, false, true, true, true, true, false, false, true, true], [false, true, true, true, true, true, false, false, true, true], [true, true, true, true, true, true, false, false, true, true], [false, false, false, false, false, false, true, false, true, true], [true, false, false, false, false, false, true, false, true, true], [false, true, false, false, false, false, true, false, true, true], [true, true, false, false, false, false, true, false, true, true], [false, false, true, false, false, false, true, false, true, true], [true, false, true, false, false, false, true, false, true, true], [false, true, true, false, false, false, true, false, true, true], [true, true, true, false, false, false, true, false, true, true], [false, false, false, true, false, false, true, false, true, true], [true, false, false, true, false, false, true, false, true, true], [false, true, false, true, false, false, true, false, true, true], [true, true, false, true, false, false, true, false, true, true], [false, false, true, true, false, false, true, false, true, true], [true, false, true, true, false, false, true, false, true, true], [false, true, true, true, false, false, true, false, true, true], [true, true, true, true, false, false, true, false, true, true], [false, false, false, false, true, false, true, false, true, true], [true, false, false, false, true, false, true, false, true, true], [false, true, false, false, true, false, true, false, true, true], [true, true, false, false, true, false, true, false, true, true], [false, false, true, false, true, false, true, false, true, true], [true, false, true, false, true, false, true, false, true, true], [false, true, true, false, true, false, true, false, true, true], [true, true, true, false, true, false, true, false, true, true], [false, false, false, true, true, false, true, false, true, true], [true, false, false, true, true, false, true, false, true, true], [false, true, false, true, true, false, true, false, true, true], [true, true, false, true, true, false, true, false, true, true], [false, false, true, true, true, false, true, false, true, true], [true, false, true, true, true, false, true, false, true, true], [false, true, true, true, true, false, true, false, true, true], [true, true, true, true, true, false, true, false, true, true], [false, false, false, false, false, true, true, false, true, true], [true, false, false, false, false, true, true, false, true, true], [false, true, false, false, false, true, true, false, true, true], [true, true, false, false, false, true, true, false, true, true], [false, false, true, false, false, true, true, false, true, true], [true, false, true, false, false, true, true, false, true, true], [false, true, true, false, false, true, true, false, true, true], [true, true, true, false, false, true, true, false, true, true], [false, false, false, true, false, true, true, false, true, true], [true, false, false, true, false, true, true, false, true, true], [false, true, false, true, false, true, true, false, true, true], [true, true, false, true, false, true, true, false, true, true], [false, false, true, true, false, true, true, false, true, true], [true, false, true, true, false, true, true, false, true, true], [false, true, true, true, false, true, true, false, true, true], [true, true, true, true, false, true, true, false, true, true], [false, false, false, false, true, true, true, false, true, true], [true, false, false, false, true, true, true, false, true, true], [false, true, false, false, true, true, true, false, true, true], [true, true, false, false, true, true, true, false, true, true], [false, false, true, false, true, true, true, false, true, true], [true, false, true, false, true, true, true, false, true, true], [false, true, true, false, true, true, true, false, true, true], [true, true, true, false, true, true, true, false, true, true], [false, false, false, true, true, true, true, false, true, true], [true, false, false, true, true, true, true, false, true, true], [false, true, false, true, true, true, true, false, true, true], [true, true, false, true, true, true, true, false, true, true], [false, false, true, true, true, true, true, false, true, true], [true, false, true, true, true, true, true, false, true, true], [false, true, true, true, true, true, true, false, true, true], [true, true, true, true, true, true, true, false, true, true], [false, false, false, false, false, false, false, true, true, true], [true, false, false, false, false, false, false, true, true, true], [false, true, false, false, false, false, false, true, true, true], [true, true, false, false, false, false, false, true, true, true], [false, false, true, false, false, false, false, true, true, true], [true, false, true, false, false, false, false, true, true, true], [false, true, true, false, false, false, false, true, true, true], [true, true, true, false, false, false, false, true, true, true], [false, false, false, true, false, false, false, true, true, true], [true, false, false, true, false, false, false, true, true, true], [false, true, false, true, false, false, false, true, true, true], [true, true, false, true, false, false, false, true, true, true], [false, false, true, true, false, false, false, true, true, true], [true, false, true, true, false, false, false, true, true, true], [false, true, true, true, false, false, false, true, true, true], [true, true, true, true, false, false, false, true, true, true], [false, false, false, false, true, false, false, true, true, true], [true, false, false, false, true, false, false, true, true, true], [false, true, false, false, true, false, false, true, true, true], [true, true, false, false, true, false, false, true, true, true], [false, false, true, false, true, false, false, true, true, true], [true, false, true, false, true, false, false, true, true, true], [false, true, true, false, true, false, false, true, true, true], [true, true, true, false, true, false, false, true, true, true], [false, false, false, true, true, false, false, true, true, true], [true, false, false, true, true, false, false, true, true, true], [false, true, false, true, true, false, false, true, true, true], [true, true, false, true, true, false, false, true, true, true], [false, false, true, true, true, false, false, true, true, true], [true, false, true, true, true, false, false, true, true, true], [false, true, true, true, true, false, false, true, true, true], [true, true, true, true, true, false, false, true, true, true], [false, false, false, false, false, true, false, true, true, true], [true, false, false, false, false, true, false, true, true, true], [false, true, false, false, false, true, false, true, true, true], [true, true, false, false, false, true, false, true, true, true], [false, false, true, false, false, true, false, true, true, true], [true, false, true, false, false, true, false, true, true, true], [false, true, true, false, false, true, false, true, true, true], [true, true, true, false, false, true, false, true, true, true], [false, false, false, true, false, true, false, true, true, true], [true, false, false, true, false, true, false, true, true, true], [false, true, false, true, false, true, false, true, true, true], [true, true, false, true, false, true, false, true, true, true], [false, false, true, true, false, true, false, true, true, true], [true, false, true, true, false, true, false, true, true, true], [false, true, true, true, false, true, false, true, true, true], [true, true, true, true, false, true, false, true, true, true], [false, false, false, false, true, true, false, true, true, true], [true, false, false, false, true, true, false, true, true, true], [false, true, false, false, true, true, false, true, true, true], [true, true, false, false, true, true, false, true, true, true], [false, false, true, false, true, true, false, true, true, true], [true, false, true, false, true, true, false, true, true, true], [false, true, true, false, true, true, false, true, true, true], [true, true, true, false, true, true, false, true, true, true], [false, false, false, true, true, true, false, true, true, true], [true, false, false, true, true, true, false, true, true, true], [false, true, false, true, true, true, false, true, true, true], [true, true, false, true, true, true, false, true, true, true], [false, false, true, true, true, true, false, true, true, true], [true, false, true, true, true, true, false, true, true, true], [false, true, true, true, true, true, false, true, true, true], [true, true, true, true, true, true, false, true, true, true], [false, false, false, false, false, false, true, true, true, true], [true, false, false, false, false, false, true, true, true, true], [false, true, false, false, false, false, true, true, true, true], [true, true, false, false, false, false, true, true, true, true], [false, false, true, false, false, false, true, true, true, true], [true, false, true, false, false, false, true, true, true, true], [false, true, true, false, false, false, true, true, true, true], [true, true, true, false, false, false, true, true, true, true], [false, false, false, true, false, false, true, true, true, true], [true, false, false, true, false, false, true, true, true, true], [false, true, false, true, false, false, true, true, true, true], [true, true, false, true, false, false, true, true, true, true], [false, false, true, true, false, false, true, true, true, true], [true, false, true, true, false, false, true, true, true, true], [false, true, true, true, false, false, true, true, true, true], [true, true, true, true, false, false, true, true, true, true], [false, false, false, false, true, false, true, true, true, true], [true, false, false, false, true, false, true, true, true, true], [false, true, false, false, true, false, true, true, true, true], [true, true, false, false, true, false, true, true, true, true], [false, false, true, false, true, false, true, true, true, true], [true, false, true, false, true, false, true, true, true, true], [false, true, true, false, true, false, true, true, true, true], [true, true, true, false, true, false, true, true, true, true], [false, false, false, true, true, false, true, true, true, true], [true, false, false, true, true, false, true, true, true, true], [false, true, false, true, true, false, true, true, true, true], [true, true, false, true, true, false, true, true, true, true], [false, false, true, true, true, false, true, true, true, true], [true, false, true, true, true, false, true, true, true, true], [false, true, true, true, true, false, true, true, true, true], [true, true, true, true, true, false, true, true, true, true], [false, false, false, false, false, true, true, true, true, true], [true, false, false, false, false, true, true, true, true, true], [false, true, false, false, false, true, true, true, true, true], [true, true, false, false, false, true, true, true, true, true], [false, false, true, false, false, true, true, true, true, true], [true, false, true, false, false, true, true, true, true, true], [false, true, true, false, false, true, true, true, true, true], [true, true, true, false, false, true, true, true, true, true], [false, false, false, true, false, true, true, true, true, true], [true, false, false, true, false, true, true, true, true, true], [false, true, false, true, false, true, true, true, true, true], [true, true, false, true, false, true, true, true, true, true], [false, false, true, true, false, true, true, true, true, true], [true, false, true, true, false, true, true, true, true, true], [false, true, true, true, false, true, true, true, true, true], [true, true, true, true, false, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true], [true, false, false, false, true, true, true, true, true, true], [false, true, false, false, true, true, true, true, true, true], [true, true, false, false, true, true, true, true, true, true], [false, false, true, false, true, true, true, true, true, true], [true, false, true, false, true, true, true, true, true, true], [false, true, true, false, true, true, true, true, true, true], [true, true, true, false, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true], [true, false, false, true, true, true, true, true, true, true], [false, true, false, true, true, true, true, true, true, true], [true, true, false, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true], [true, false, true, true, true, true, true, true, true, true], [false, true, true, true, true, true, true, true, true, true], [true, true, true, true, true, true, true, true, true, true]] := by decide +kernel

set_option maxRecDepth 100000 in
theorem all_chunks : ∀ p ∈ allBits 10, R p := by
  rw [allBitsK]
  exact List.forall_mem_cons.2 ⟨chunk0, List.forall_mem_cons.2 ⟨chunk1, List.forall_mem_cons.2 ⟨chunk2, List.forall_mem_cons.2 ⟨chunk3, List.forall_mem_cons.2 ⟨chunk4, List.forall_mem_cons.2 ⟨chunk5, List.forall_mem_cons.2 ⟨chunk6, List.forall_mem_cons.2 ⟨chunk7, List.forall_mem_cons.2 ⟨chunk8, List.forall_mem_cons.2 ⟨chunk9, List.forall_mem_cons.2 ⟨chunk10, List.forall_mem_cons.2 ⟨chunk11, List.forall_mem_cons.2 ⟨chunk12, List.forall_mem_cons.2 ⟨chunk13, List.forall_mem_cons.2 ⟨chunk14, List.forall_mem_cons.2 ⟨chunk15, List.forall_mem_cons.2 ⟨chunk16, List.forall_mem_cons.2 ⟨chunk17, List.forall_mem_cons.2 ⟨chunk18, List.forall_mem_cons.2 ⟨chunk19, List.forall_mem_cons.2 ⟨chunk20, List.forall_mem_cons.2 ⟨chunk21, List.forall_mem_cons.2 ⟨chunk22, List.forall_mem_cons.2 ⟨chunk23, List.forall_mem_cons.2 ⟨chunk24, List.forall_mem_cons.2 ⟨chunk25, List.forall_mem_cons.2 ⟨chunk26, List.forall_mem_cons.2 ⟨chunk27, List.forall_mem_cons.2 ⟨chunk28, List.forall_mem_cons.2 ⟨chunk29, List.forall_mem_cons.2 ⟨chunk30, List.forall_mem_cons.2 ⟨chunk31, List.forall_mem_cons.2 ⟨chunk32, List.forall_mem_cons.2 ⟨chunk33, List.forall_mem_cons.2 ⟨chunk34, List.forall_mem_cons.2 ⟨chunk35, List.forall_mem_cons.2 ⟨chunk36, List.forall_mem_cons.2 ⟨chunk37, List.forall_mem_cons.2 ⟨chunk38, List.forall_mem_cons.2 ⟨chunk39, List.forall_mem_cons.2 ⟨chunk40, List.forall_mem_cons.2 ⟨chunk41, List.forall_mem_cons.2 ⟨chunk42, List.forall_mem_cons.2 ⟨chunk43, List.forall_mem_cons.2 ⟨chunk44, List.forall_mem_cons.2 ⟨chunk45, List.forall_mem_cons.2 ⟨chunk46, List.forall_mem_cons.2 ⟨chunk47, List.forall_mem_cons.2 ⟨chunk48, List.forall_mem_cons.2 ⟨chunk49, List.forall_mem_cons.2 ⟨chunk50, List.forall_mem_cons.2 ⟨chunk51, List.forall_mem_cons.2 ⟨chunk52, List.forall_mem_cons.2 ⟨chunk53, List.forall_mem_cons.2 ⟨chunk54, List.forall_mem_cons.2 ⟨chunk55, List.forall_mem_cons.2 ⟨chunk56, List.forall_mem_cons.2 ⟨chunk57, List.forall_mem_cons.2 ⟨chunk58, List.forall_mem_cons.2 ⟨chunk59, List.forall_mem_cons.2 ⟨chunk60, List.forall_mem_cons.2 ⟨chunk61, List.forall_mem_cons.2 ⟨chunk62, List.forall_mem_cons.2 ⟨chunk63, List.forall_mem_cons.2 ⟨chunk64, List.forall_mem_cons.2 ⟨chunk65, List.forall_mem_cons.2 ⟨chunk66, List.forall_mem_cons.2 ⟨chunk67, List.forall_mem_cons.2 ⟨chunk68, List.forall_mem_cons.2 ⟨chunk69, List.forall_mem_cons.2 ⟨chunk70, List.forall_mem_cons.2 ⟨chunk71, List.forall_mem_cons.2 ⟨chunk72, List.forall_mem_cons.2 ⟨chunk73, List.forall_mem_cons.2 ⟨chunk74, List.forall_mem_cons.2 ⟨chunk75, List.forall_mem_cons.2 ⟨chunk76, List.forall_mem_cons.2 ⟨chunk77, List.forall_mem_cons.2 ⟨chunk78, List.forall_mem_cons.2 ⟨chunk79, List.forall_mem_cons.2 ⟨chunk80, List.forall_mem_cons.2 ⟨chunk81, List.forall_mem_cons.2 ⟨chunk82, List.forall_mem_cons.2 ⟨chunk83, List.forall_mem_cons.2 ⟨chunk84, List.forall_mem_cons.2 ⟨chunk85, List.forall_mem_cons.2 ⟨chunk86, List.forall_mem_cons.2 ⟨chunk87, List.forall_mem_cons.2 ⟨chunk88, List.forall_mem_cons.2 ⟨chunk89, List.forall_mem_cons.2 ⟨chunk90, List.forall_mem_cons.2 ⟨chunk91, List.forall_mem_cons.2 ⟨chunk92, List.forall_mem_cons.2 ⟨chunk93, List.forall_mem_cons.2 ⟨chunk94, List.forall_mem_cons.2 ⟨chunk95, List.forall_mem_cons.2 ⟨chunk96, List.forall_mem_cons.2 ⟨chunk97, List.forall_mem_cons.2 ⟨chunk98, List.forall_mem_cons.2 ⟨chunk99, List.forall_mem_cons.2 ⟨chunk100, List.forall_mem_cons.2 ⟨chunk101, List.forall_mem_cons.2 ⟨chunk102, List.forall_mem_cons.2 ⟨chunk103, List.forall_mem_cons.2 ⟨chunk104, List.forall_mem_cons.2 ⟨chunk105, List.forall_mem_cons.2 ⟨chunk106, List.forall_mem_cons.2 ⟨chunk107, List.forall_mem_cons.2 ⟨chunk108, List.forall_mem_cons.2 ⟨chunk109, List.forall_mem_cons.2 ⟨chunk110, List.forall_mem_cons.2 ⟨chunk111, List.forall_mem_cons.2 ⟨chunk112, List.forall_mem_cons.2 ⟨chunk113, List.forall_mem_cons.2 ⟨chunk114, List.forall_mem_cons.2 ⟨chunk115, List.forall_mem_cons.2 ⟨chunk116, List.forall_mem_cons.2 ⟨chunk117, List.forall_mem_cons.2 ⟨chunk118, List.forall_mem_cons.2 ⟨chunk119, List.forall_mem_cons.2 ⟨chunk120, List.forall_mem_cons.2 ⟨chunk121, List.forall_mem_cons.2 ⟨chunk122, List.forall_mem_cons.2 ⟨chunk123, List.forall_mem_cons.2 ⟨chunk124, List.forall_mem_cons.2 ⟨chunk125, List.forall_mem_cons.2 ⟨chunk126, List.forall_mem_cons.2 ⟨chunk127, List.forall_mem_cons.2 ⟨chunk128, List.forall_mem_cons.2 ⟨chunk129, List.forall_mem_cons.2 ⟨chunk130, List.forall_mem_cons.2 ⟨chunk131, List.forall_mem_cons.2 ⟨chunk132, List.forall_mem_cons.2 ⟨chunk133, List.forall_mem_cons.2 ⟨chunk134, List.forall_mem_cons.2 ⟨chunk135, List.forall_mem_cons.2 ⟨chunk136, List.forall_mem_cons.2 ⟨chunk137, List.forall_mem_cons.2 ⟨chunk138, List.forall_mem_cons.2 ⟨chunk139, List.forall_mem_cons.2 ⟨chunk140, List.forall_mem_cons.2 ⟨chunk141, List.forall_mem_cons.2 ⟨chunk142, List.forall_mem_cons.2 ⟨chunk143, List.forall_mem_cons.2 ⟨chunk144, List.forall_mem_cons.2 ⟨chunk145, List.forall_mem_cons.2 ⟨chunk146, List.forall_mem_cons.2 ⟨chunk147, List.forall_mem_cons.2 ⟨chunk148, List.forall_mem_cons.2 ⟨chunk149, List.forall_mem_cons.2 ⟨chunk150, List.forall_mem_cons.2 ⟨chunk151, List.forall_mem_cons.2 ⟨chunk152, List.forall_mem_cons.2 ⟨chunk153, List.forall_mem_cons.2 ⟨chunk154, List.forall_mem_cons.2 ⟨chunk155, List.forall_mem_cons.2 ⟨chunk156, List.forall_mem_cons.2 ⟨chunk157, List.forall_mem_cons.2 ⟨chunk158, List.forall_mem_cons.2 ⟨chunk159, List.forall_mem_cons.2 ⟨chunk160, List.forall_mem_cons.2 ⟨chunk161, List.forall_mem_cons.2 ⟨chunk162, List.forall_mem_cons.2 ⟨chunk163, List.forall_mem_cons.2 ⟨chunk164, List.forall_mem_cons.2 ⟨chunk165, List.forall_mem_cons.2 ⟨chunk166, List.forall_mem_cons.2 ⟨chunk167, List.forall_mem_cons.2 ⟨chunk168, List.forall_mem_cons.2 ⟨chunk169, List.forall_mem_cons.2 ⟨chunk170, List.forall_mem_cons.2 ⟨chunk171, List.forall_mem_cons.2 ⟨chunk172, List.forall_mem_cons.2 ⟨chunk173, List.forall_mem_cons.2 ⟨chunk174, List.forall_mem_cons.2 ⟨chunk175, List.forall_mem_cons.2 ⟨chunk176, List.forall_mem_cons.2 ⟨chunk177, List.forall_mem_cons.2 ⟨chunk178, List.forall_mem_cons.2 ⟨chunk179, List.forall_mem_cons.2 ⟨chunk180, List.forall_mem_cons.2 ⟨chunk181, List.forall_mem_cons.2 ⟨chunk182, List.forall_mem_cons.2 ⟨chunk183, List.forall_mem_cons.2 ⟨chunk184, List.forall_mem_cons.2 ⟨chunk185, List.forall_mem_cons.2 ⟨chunk186, List.forall_mem_cons.2 ⟨chunk187, List.forall_mem_cons.2 ⟨chunk188, List.forall_mem_cons.2 ⟨chunk189, List.forall_mem_cons.2 ⟨chunk190, List.forall_mem_cons.2 ⟨chunk191, List.forall_mem_cons.2 ⟨chunk192, List.forall_mem_cons.2 ⟨chunk193, List.forall_mem_cons.2 ⟨chunk194, List.forall_mem_cons.2 ⟨chunk195, List.forall_mem_cons.2 ⟨chunk196, List.forall_mem_cons.2 ⟨chunk197, List.forall_mem_cons.2 ⟨chunk198, List.forall_mem_cons.2 ⟨chunk199, List.forall_mem_cons.2 ⟨chunk200, List.forall_mem_cons.2 ⟨chunk201, List.forall_mem_cons.2 ⟨chunk202, List.forall_mem_cons.2 ⟨chunk203, List.forall_mem_cons.2 ⟨chunk204, List.forall_mem_cons.2 ⟨chunk205, List.forall_mem_cons.2 ⟨chunk206, List.forall_mem_cons.2 ⟨chunk207, List.forall_mem_cons.2 ⟨chunk208, List.forall_mem_cons.2 ⟨chunk209, List.forall_mem_cons.2 ⟨chunk210, List.forall_mem_cons.2 ⟨chunk211, List.forall_mem_cons.2 ⟨chunk212, List.forall_mem_cons.2 ⟨chunk213, List.forall_mem_cons.2 ⟨chunk214, List.forall_mem_cons.2 ⟨chunk215, List.forall_mem_cons.2 ⟨chunk216, List.forall_mem_cons.2 ⟨chunk217, List.forall_mem_cons.2 ⟨chunk218, List.forall_mem_cons.2 ⟨chunk219, List.forall_mem_cons.2 ⟨chunk220, List.forall_mem_cons.2 ⟨chunk221, List.forall_mem_cons.2 ⟨chunk222, List.forall_mem_cons.2 ⟨chunk223, List.forall_mem_cons.2 ⟨chunk224, List.forall_mem_cons.2 ⟨chunk225, List.forall_mem_cons.2 ⟨chunk226, List.forall_mem_cons.2 ⟨chunk227, List.forall_mem_cons.2 ⟨chunk228, List.forall_mem_cons.2 ⟨chunk229, List.forall_mem_cons.2 ⟨chunk230, List.forall_mem_cons.2 ⟨chunk231, List.forall_mem_cons.2 ⟨chunk232, List.forall_mem_cons.2 ⟨chunk233, List.forall_mem_cons.2 ⟨chunk234, List.forall_mem_cons.2 ⟨chunk235, List.forall_mem_cons.2 ⟨chunk236, List.forall_mem_cons.2 ⟨chunk237, List.forall_mem_cons.2 ⟨chunk238, List.forall_mem_cons.2 ⟨chunk239, List.forall_mem_cons.2 ⟨chunk240, List.forall_mem_cons.2 ⟨chunk241, List.forall_mem_cons.2 ⟨chunk242, List.forall_mem_cons.2 ⟨chunk243, List.forall_mem_cons.2 ⟨chunk244, List.forall_mem_cons.2 ⟨chunk245, List.forall_mem_cons.2 ⟨chunk246, List.forall_mem_cons.2 ⟨chunk247, List.forall_mem_cons.2 ⟨chunk248, List.forall_mem_cons.2 ⟨chunk249, List.forall_mem_cons.2 ⟨chunk250, List.forall_mem_cons.2 ⟨chunk251, List.forall_mem_cons.2 ⟨chunk252, List.forall_mem_cons.2 ⟨chunk253, List.forall_mem_cons.2 ⟨chunk254, List.forall_mem_cons.2 ⟨chunk255, List.forall_mem_cons.2 ⟨chunk256, List.forall_mem_cons.2 ⟨chunk257, List.forall_mem_cons.2 ⟨chunk258, List.forall_mem_cons.2 ⟨chunk259, List.forall_mem_cons.2 ⟨chunk260, List.forall_mem_cons.2 ⟨chunk261, List.forall_mem_cons.2 ⟨chunk262, List.forall_mem_cons.2 ⟨chunk263, List.forall_mem_cons.2 ⟨chunk264, List.forall_mem_cons.2 ⟨chunk265, List.forall_mem_cons.2 ⟨chunk266, List.forall_mem_cons.2 ⟨chunk267, List.forall_mem_cons.2 ⟨chunk268, List.forall_mem_cons.2 ⟨chunk269, List.forall_mem_cons.2 ⟨chunk270, List.forall_mem_cons.2 ⟨chunk271, List.forall_mem_cons.2 ⟨chunk272, List.forall_mem_cons.2 ⟨chunk273, List.forall_mem_cons.2 ⟨chunk274, List.forall_mem_cons.2 ⟨chunk275, List.forall_mem_cons.2 ⟨chunk276, List.forall_mem_cons.2 ⟨chunk277, List.forall_mem_cons.2 ⟨chunk278, List.forall_mem_cons.2 ⟨chunk279, List.forall_mem_cons.2 ⟨chunk280, List.forall_mem_cons.2 ⟨chunk281, List.forall_mem_cons.2 ⟨chunk282, List.forall_mem_cons.2 ⟨chunk283, List.forall_mem_cons.2 ⟨chunk284, List.forall_mem_cons.2 ⟨chunk285, List.forall_mem_cons.2 ⟨chunk286, List.forall_mem_cons.2 ⟨chunk287, List.forall_mem_cons.2 ⟨chunk288, List.forall_mem_cons.2 ⟨chunk289, List.forall_mem_cons.2 ⟨chunk290, List.forall_mem_cons.2 ⟨chunk291, List.forall_mem_cons.2 ⟨chunk292, List.forall_mem_cons.2 ⟨chunk293, List.forall_mem_cons.2 ⟨chunk294, List.forall_mem_cons.2 ⟨chunk295, List.forall_mem_cons.2 ⟨chunk296, List.forall_mem_cons.2 ⟨chunk297, List.forall_mem_cons.2 ⟨chunk298, List.forall_mem_cons.2 ⟨chunk299, List.forall_mem_cons.2 ⟨chunk300, List.forall_mem_cons.2 ⟨chunk301, List.forall_mem_cons.2 ⟨chunk302, List.forall_mem_cons.2 ⟨chunk303, List.forall_mem_cons.2 ⟨chunk304, List.forall_mem_cons.2 ⟨chunk305, List.forall_mem_cons.2 ⟨chunk306, List.forall_mem_cons.2 ⟨chunk307, List.forall_mem_cons.2 ⟨chunk308, List.forall_mem_cons.2 ⟨chunk309, List.forall_mem_cons.2 ⟨chunk310, List.forall_mem_cons.2 ⟨chunk311, List.forall_mem_cons.2 ⟨chunk312, List.forall_mem_cons.2 ⟨chunk313, List.forall_mem_cons.2 ⟨chunk314, List.forall_mem_cons.2 ⟨chunk315, List.forall_mem_cons.2 ⟨chunk316, List.forall_mem_cons.2 ⟨chunk317, List.forall_mem_cons.2 ⟨chunk318, List.forall_mem_cons.2 ⟨chunk319, List.forall_mem_cons.2 ⟨chunk320, List.forall_mem_cons.2 ⟨chunk321, List.forall_mem_cons.2 ⟨chunk322, List.forall_mem_cons.2 ⟨chunk323, List.forall_mem_cons.2 ⟨chunk324, List.forall_mem_cons.2 ⟨chunk325, List.forall_mem_cons.2 ⟨chunk326, List.forall_mem_cons.2 ⟨chunk327, List.forall_mem_cons.2 ⟨chunk328, List.forall_mem_cons.2 ⟨chunk329, List.forall_mem_cons.2 ⟨chunk330, List.forall_mem_cons.2 ⟨chunk331, List.forall_mem_cons.2 ⟨chunk332, List.forall_mem_cons.2 ⟨chunk333, List.forall_mem_cons.2 ⟨chunk334, List.forall_mem_cons.2 ⟨chunk335, List.forall_mem_cons.2 ⟨chunk336, List.forall_mem_cons.2 ⟨chunk337, List.forall_mem_cons.2 ⟨chunk338, List.forall_mem_cons.2 ⟨chunk339, List.forall_mem_cons.2 ⟨chunk340, List.forall_mem_cons.2 ⟨chunk341, List.forall_mem_cons.2 ⟨chunk342, List.forall_mem_cons.2 ⟨chunk343, List.forall_mem_cons.2 ⟨chunk344, List.forall_mem_cons.2 ⟨chunk345, List.forall_mem_cons.2 ⟨chunk346, List.forall_mem_cons.2 ⟨chunk347, List.forall_mem_cons.2 ⟨chunk348, List.forall_mem_cons.2 ⟨chunk349, List.forall_mem_cons.2 ⟨chunk350, List.forall_mem_cons.2 ⟨chunk351, List.forall_mem_cons.2 ⟨chunk352, List.forall_mem_cons.2 ⟨chunk353, List.forall_mem_cons.2 ⟨chunk354, List.forall_mem_cons.2 ⟨chunk355, List.forall_mem_cons.2 ⟨chunk356, List.forall_mem_cons.2 ⟨chunk357, List.forall_mem_cons.2 ⟨chunk358, List.forall_mem_cons.2 ⟨chunk359, List.forall_mem_cons.2 ⟨chunk360, List.forall_mem_cons.2 ⟨chunk361, List.forall_mem_cons.2 ⟨chunk362, List.forall_mem_cons.2 ⟨chunk363, List.forall_mem_cons.2 ⟨chunk364, List.forall_mem_cons.2 ⟨chunk365, List.forall_mem_cons.2 ⟨chunk366, List.forall_mem_cons.2 ⟨chunk367, List.forall_mem_cons.2 ⟨chunk368, List.forall_mem_cons.2 ⟨chunk369, List.forall_mem_cons.2 ⟨chunk370, List.forall_mem_cons.2 ⟨chunk371, List.forall_mem_cons.2 ⟨chunk372, List.forall_mem_cons.2 ⟨chunk373, List.forall_mem_cons.2 ⟨chunk374, List.forall_mem_cons.2 ⟨chunk375, List.forall_mem_cons.2 ⟨chunk376, List.forall_mem_cons.2 ⟨chunk377, List.forall_mem_cons.2 ⟨chunk378, List.forall_mem_cons.2 ⟨chunk379, List.forall_mem_cons.2 ⟨chunk380, List.forall_mem_cons.2 ⟨chunk381, List.forall_mem_cons.2 ⟨chunk382, List.forall_mem_cons.2 ⟨chunk383, List.forall_mem_cons.2 ⟨chunk384, List.forall_mem_cons.2 ⟨chunk385, List.forall_mem_cons.2 ⟨chunk386, List.forall_mem_cons.2 ⟨chunk387, List.forall_mem_cons.2 ⟨chunk388, List.forall_mem_cons.2 ⟨chunk389, List.forall_mem_cons.2 ⟨chunk390, List.forall_mem_cons.2 ⟨chunk391, List.forall_mem_cons.2 ⟨chunk392, List.forall_mem_cons.2 ⟨chunk393, List.forall_mem_cons.2 ⟨chunk394, List.forall_mem_cons.2 ⟨chunk395, List.forall_mem_cons.2 ⟨chunk396, List.forall_mem_cons.2 ⟨chunk397, List.forall_mem_cons.2 ⟨chunk398, List.forall_mem_cons.2 ⟨chunk399, List.forall_mem_cons.2 ⟨chunk400, List.forall_mem_cons.2 ⟨chunk401, List.forall_mem_cons.2 ⟨chunk402, List.forall_mem_cons.2 ⟨chunk403, List.forall_mem_cons.2 ⟨chunk404, List.forall_mem_cons.2 ⟨chunk405, List.forall_mem_cons.2 ⟨chunk406, List.forall_mem_cons.2 ⟨chunk407, List.forall_mem_cons.2 ⟨chunk408, List.forall_mem_cons.2 ⟨chunk409, List.forall_mem_cons.2 ⟨chunk410, List.forall_mem_cons.2 ⟨chunk411, List.forall_mem_cons.2 ⟨chunk412, List.forall_mem_cons.2 ⟨chunk413, List.forall_mem_cons.2 ⟨chunk414, List.forall_mem_cons.2 ⟨chunk415, List.forall_mem_cons.2 ⟨chunk416, List.forall_mem_cons.2 ⟨chunk417, List.forall_mem_cons.2 ⟨chunk418, List.forall_mem_cons.2 ⟨chunk419, List.forall_mem_cons.2 ⟨chunk420, List.forall_mem_cons.2 ⟨chunk421, List.forall_mem_cons.2 ⟨chunk422, List.forall_mem_cons.2 ⟨chunk423, List.forall_mem_cons.2 ⟨chunk424, List.forall_mem_cons.2 ⟨chunk425, List.forall_mem_cons.2 ⟨chunk426, List.forall_mem_cons.2 ⟨chunk427, List.forall_mem_cons.2 ⟨chunk428, List.forall_mem_cons.2 ⟨chunk429, List.forall_mem_cons.2 ⟨chunk430, List.forall_mem_cons.2 ⟨chunk431, List.forall_mem_cons.2 ⟨chunk432, List.forall_mem_cons.2 ⟨chunk433, List.forall_mem_cons.2 ⟨chunk434, List.forall_mem_cons.2 ⟨chunk435, List.forall_mem_cons.2 ⟨chunk436, List.forall_mem_cons.2 ⟨chunk437, List.forall_mem_cons.2 ⟨chunk438, List.forall_mem_cons.2 ⟨chunk439, List.forall_mem_cons.2 ⟨chunk440, List.forall_mem_cons.2 ⟨chunk441, List.forall_mem_cons.2 ⟨chunk442, List.forall_mem_cons.2 ⟨chunk443, List.forall_mem_cons.2 ⟨chunk444, List.forall_mem_cons.2 ⟨chunk445, List.forall_mem_cons.2 ⟨chunk446, List.forall_mem_cons.2 ⟨chunk447, List.forall_mem_cons.2 ⟨chunk448, List.forall_mem_cons.2 ⟨chunk449, List.forall_mem_cons.2 ⟨chunk450, List.forall_mem_cons.2 ⟨chunk451, List.forall_mem_cons.2 ⟨chunk452, List.forall_mem_cons.2 ⟨chunk453, List.forall_mem_cons.2 ⟨chunk454, List.forall_mem_cons.2 ⟨chunk455, List.forall_mem_cons.2 ⟨chunk456, List.forall_mem_cons.2 ⟨chunk457, List.forall_mem_cons.2 ⟨chunk458, List.forall_mem_cons.2 ⟨chunk459, List.forall_mem_cons.2 ⟨chunk460, List.forall_mem_cons.2 ⟨chunk461, List.forall_mem_cons.2 ⟨chunk462, List.forall_mem_cons.2 ⟨chunk463, List.forall_mem_cons.2 ⟨chunk464, List.forall_mem_cons.2 ⟨chunk465, List.forall_mem_cons.2 ⟨chunk466, List.forall_mem_cons.2 ⟨chunk467, List.forall_mem_cons.2 ⟨chunk468, List.forall_mem_cons.2 ⟨chunk469, List.forall_mem_cons.2 ⟨chunk470, List.forall_mem_cons.2 ⟨chunk471, List.forall_mem_cons.2 ⟨chunk472, List.forall_mem_cons.2 ⟨chunk473, List.forall_mem_cons.2 ⟨chunk474, List.forall_mem_cons.2 ⟨chunk475, List.forall_mem_cons.2 ⟨chunk476, List.forall_mem_cons.2 ⟨chunk477, List.forall_mem_cons.2 ⟨chunk478, List.forall_mem_cons.2 ⟨chunk479, List.forall_mem_cons.2 ⟨chunk480, List.forall_mem_cons.2 ⟨chunk481, List.forall_mem_cons.2 ⟨chunk482, List.forall_mem_cons.2 ⟨chunk483, List.forall_mem_cons.2 ⟨chunk484, List.forall_mem_cons.2 ⟨chunk485, List.forall_mem_cons.2 ⟨chunk486, List.forall_mem_cons.2 ⟨chunk487, List.forall_mem_cons.2 ⟨chunk488, List.forall_mem_cons.2 ⟨chunk489, List.forall_mem_cons.2 ⟨chunk490, List.forall_mem_cons.2 ⟨chunk491, List.forall_mem_cons.2 ⟨chunk492, List.forall_mem_cons.2 ⟨chunk493, List.forall_mem_cons.2 ⟨chunk494, List.forall_mem_cons.2 ⟨chunk495, List.forall_mem_cons.2 ⟨chunk496, List.forall_mem_cons.2 ⟨chunk497, List.forall_mem_cons.2 ⟨chunk498, List.forall_mem_cons.2 ⟨chunk499, List.forall_mem_cons.2 ⟨chunk500, List.forall_mem_cons.2 ⟨chunk501, List.forall_mem_cons.2 ⟨chunk502, List.forall_mem_cons.2 ⟨chunk503, List.forall_mem_cons.2 ⟨chunk504, List.forall_mem_cons.2 ⟨chunk505, List.forall_mem_cons.2 ⟨chunk506, List.forall_mem_cons.2 ⟨chunk507, List.forall_mem_cons.2 ⟨chunk508, List.forall_mem_cons.2 ⟨chunk509, List.forall_mem_cons.2 ⟨chunk510, List.forall_mem_cons.2 ⟨chunk511, List.forall_mem_cons.2 ⟨chunk512, List.forall_mem_cons.2 ⟨chunk513, List.forall_mem_cons.2 ⟨chunk514, List.forall_mem_cons.2 ⟨chunk515, List.forall_mem_cons.2 ⟨chunk516, List.forall_mem_cons.2 ⟨chunk517, List.forall_mem_cons.2 ⟨chunk518, List.forall_mem_cons.2 ⟨chunk519, List.forall_mem_cons.2 ⟨chunk520, List.forall_mem_cons.2 ⟨chunk521, List.forall_mem_cons.2 ⟨chunk522, List.forall_mem_cons.2 ⟨chunk523, List.forall_mem_cons.2 ⟨chunk524, List.forall_mem_cons.2 ⟨chunk525, List.forall_mem_cons.2 ⟨chunk526, List.forall_mem_cons.2 ⟨chunk527, List.forall_mem_cons.2 ⟨chunk528, List.forall_mem_cons.2 ⟨chunk529, List.forall_mem_cons.2 ⟨chunk530, List.forall_mem_cons.2 ⟨chunk531, List.forall_mem_cons.2 ⟨chunk532, List.forall_mem_cons.2 ⟨chunk533, List.forall_mem_cons.2 ⟨chunk534, List.forall_mem_cons.2 ⟨chunk535, List.forall_mem_cons.2 ⟨chunk536, List.forall_mem_cons.2 ⟨chunk537, List.forall_mem_cons.2 ⟨chunk538, List.forall_mem_cons.2 ⟨chunk539, List.forall_mem_cons.2 ⟨chunk540, List.forall_mem_cons.2 ⟨chunk541, List.forall_mem_cons.2 ⟨chunk542, List.forall_mem_cons.2 ⟨chunk543, List.forall_mem_cons.2 ⟨chunk544, List.forall_mem_cons.2 ⟨chunk545, List.forall_mem_cons.2 ⟨chunk546, List.forall_mem_cons.2 ⟨chunk547, List.forall_mem_cons.2 ⟨chunk548, List.forall_mem_cons.2 ⟨chunk549, List.forall_mem_cons.2 ⟨chunk550, List.forall_mem_cons.2 ⟨chunk551, List.forall_mem_cons.2 ⟨chunk552, List.forall_mem_cons.2 ⟨chunk553, List.forall_mem_cons.2 ⟨chunk554, List.forall_mem_cons.2 ⟨chunk555, List.forall_mem_cons.2 ⟨chunk556, List.forall_mem_cons.2 ⟨chunk557, List.forall_mem_cons.2 ⟨chunk558, List.forall_mem_cons.2 ⟨chunk559, List.forall_mem_cons.2 ⟨chunk560, List.forall_mem_cons.2 ⟨chunk561, List.forall_mem_cons.2 ⟨chunk562, List.forall_mem_cons.2 ⟨chunk563, List.forall_mem_cons.2 ⟨chunk564, List.forall_mem_cons.2 ⟨chunk565, List.forall_mem_cons.2 ⟨chunk566, List.forall_mem_cons.2 ⟨chunk567, List.forall_mem_cons.2 ⟨chunk568, List.forall_mem_cons.2 ⟨chunk569, List.forall_mem_cons.2 ⟨chunk570, List.forall_mem_cons.2 ⟨chunk571, List.forall_mem_cons.2 ⟨chunk572, List.forall_mem_cons.2 ⟨chunk573, List.forall_mem_cons.2 ⟨chunk574, List.forall_mem_cons.2 ⟨chunk575, List.forall_mem_cons.2 ⟨chunk576, List.forall_mem_cons.2 ⟨chunk577, List.forall_mem_cons.2 ⟨chunk578, List.forall_mem_cons.2 ⟨chunk579, List.forall_mem_cons.2 ⟨chunk580, List.forall_mem_cons.2 ⟨chunk581, List.forall_mem_cons.2 ⟨chunk582, List.forall_mem_cons.2 ⟨chunk583, List.forall_mem_cons.2 ⟨chunk584, List.forall_mem_cons.2 ⟨chunk585, List.forall_mem_cons.2 ⟨chunk586, List.forall_mem_cons.2 ⟨chunk587, List.forall_mem_cons.2 ⟨chunk588, List.forall_mem_cons.2 ⟨chunk589, List.forall_mem_cons.2 ⟨chunk590, List.forall_mem_cons.2 ⟨chunk591, List.forall_mem_cons.2 ⟨chunk592, List.forall_mem_cons.2 ⟨chunk593, List.forall_mem_cons.2 ⟨chunk594, List.forall_mem_cons.2 ⟨chunk595, List.forall_mem_cons.2 ⟨chunk596, List.forall_mem_cons.2 ⟨chunk597, List.forall_mem_cons.2 ⟨chunk598, List.forall_mem_cons.2 ⟨chunk599, List.forall_mem_cons.2 ⟨chunk600, List.forall_mem_cons.2 ⟨chunk601, List.forall_mem_cons.2 ⟨chunk602, List.forall_mem_cons.2 ⟨chunk603, List.forall_mem_cons.2 ⟨chunk604, List.forall_mem_cons.2 ⟨chunk605, List.forall_mem_cons.2 ⟨chunk606, List.forall_mem_cons.2 ⟨chunk607, List.forall_mem_cons.2 ⟨chunk608, List.forall_mem_cons.2 ⟨chunk609, List.forall_mem_cons.2 ⟨chunk610, List.forall_mem_cons.2 ⟨chunk611, List.forall_mem_cons.2 ⟨chunk612, List.forall_mem_cons.2 ⟨chunk613, List.forall_mem_cons.2 ⟨chunk614, List.forall_mem_cons.2 ⟨chunk615, List.forall_mem_cons.2 ⟨chunk616, List.forall_mem_cons.2 ⟨chunk617, List.forall_mem_cons.2 ⟨chunk618, List.forall_mem_cons.2 ⟨chunk619, List.forall_mem_cons.2 ⟨chunk620, List.forall_mem_cons.2 ⟨chunk621, List.forall_mem_cons.2 ⟨chunk622, List.forall_mem_cons.2 ⟨chunk623, List.forall_mem_cons.2 ⟨chunk624, List.forall_mem_cons.2 ⟨chunk625, List.forall_mem_cons.2 ⟨chunk626, List.forall_mem_cons.2 ⟨chunk627, List.forall_mem_cons.2 ⟨chunk628, List.forall_mem_cons.2 ⟨chunk629, List.forall_mem_cons.2 ⟨chunk630, List.forall_mem_cons.2 ⟨chunk631, List.forall_mem_cons.2 ⟨chunk632, List.forall_mem_cons.2 ⟨chunk633, List.forall_mem_cons.2 ⟨chunk634, List.forall_mem_cons.2 ⟨chunk635, List.forall_mem_cons.2 ⟨chunk636, List.forall_mem_cons.2 ⟨chunk637, List.forall_mem_cons.2 ⟨chunk638, List.forall_mem_cons.2 ⟨chunk639, List.forall_mem_cons.2 ⟨chunk640, List.forall_mem_cons.2 ⟨chunk641, List.forall_mem_cons.2 ⟨chunk642, List.forall_mem_cons.2 ⟨chunk643, List.forall_mem_cons.2 ⟨chunk644, List.forall_mem_cons.2 ⟨chunk645, List.forall_mem_cons.2 ⟨chunk646, List.forall_mem_cons.2 ⟨chunk647, List.forall_mem_cons.2 ⟨chunk648, List.forall_mem_cons.2 ⟨chunk649, List.forall_mem_cons.2 ⟨chunk650, List.forall_mem_cons.2 ⟨chunk651, List.forall_mem_cons.2 ⟨chunk652, List.forall_mem_cons.2 ⟨chunk653, List.forall_mem_cons.2 ⟨chunk654, List.forall_mem_cons.2 ⟨chunk655, List.forall_mem_cons.2 ⟨chunk656, List.forall_mem_cons.2 ⟨chunk657, List.forall_mem_cons.2 ⟨chunk658, List.forall_mem_cons.2 ⟨chunk659, List.forall_mem_cons.2 ⟨chunk660, List.forall_mem_cons.2 ⟨chunk661, List.forall_mem_cons.2 ⟨chunk662, List.forall_mem_cons.2 ⟨chunk663, List.forall_mem_cons.2 ⟨chunk664, List.forall_mem_cons.2 ⟨chunk665, List.forall_mem_cons.2 ⟨chunk666, List.forall_mem_cons.2 ⟨chunk667, List.forall_mem_cons.2 ⟨chunk668, List.forall_mem_cons.2 ⟨chunk669, List.forall_mem_cons.2 ⟨chunk670, List.forall_mem_cons.2 ⟨chunk671, List.forall_mem_cons.2 ⟨chunk672, List.forall_mem_cons.2 ⟨chunk673, List.forall_mem_cons.2 ⟨chunk674, List.forall_mem_cons.2 ⟨chunk675, List.forall_mem_cons.2 ⟨chunk676, List.forall_mem_cons.2 ⟨chunk677, List.forall_mem_cons.2 ⟨chunk678, List.forall_mem_cons.2 ⟨chunk679, List.forall_mem_cons.2 ⟨chunk680, List.forall_mem_cons.2 ⟨chunk681, List.forall_mem_cons.2 ⟨chunk682, List.forall_mem_cons.2 ⟨chunk683, List.forall_mem_cons.2 ⟨chunk684, List.forall_mem_cons.2 ⟨chunk685, List.forall_mem_cons.2 ⟨chunk686, List.forall_mem_cons.2 ⟨chunk687, List.forall_mem_cons.2 ⟨chunk688, List.forall_mem_cons.2 ⟨chunk689, List.forall_mem_cons.2 ⟨chunk690, List.forall_mem_cons.2 ⟨chunk691, List.forall_mem_cons.2 ⟨chunk692, List.forall_mem_cons.2 ⟨chunk693, List.forall_mem_cons.2 ⟨chunk694, List.forall_mem_cons.2 ⟨chunk695, List.forall_mem_cons.2 ⟨chunk696, List.forall_mem_cons.2 ⟨chunk697, List.forall_mem_cons.2 ⟨chunk698, List.forall_mem_cons.2 ⟨chunk699, List.forall_mem_cons.2 ⟨chunk700, List.forall_mem_cons.2 ⟨chunk701, List.forall_mem_cons.2 ⟨chunk702, List.forall_mem_cons.2 ⟨chunk703, List.forall_mem_cons.2 ⟨chunk704, List.forall_mem_cons.2 ⟨chunk705, List.forall_mem_cons.2 ⟨chunk706, List.forall_mem_cons.2 ⟨chunk707, List.forall_mem_cons.2 ⟨chunk708, List.forall_mem_cons.2 ⟨chunk709, List.forall_mem_cons.2 ⟨chunk710, List.forall_mem_cons.2 ⟨chunk711, List.forall_mem_cons.2 ⟨chunk712, List.forall_mem_cons.2 ⟨chunk713, List.forall_mem_cons.2 ⟨chunk714, List.forall_mem_cons.2 ⟨chunk715, List.forall_mem_cons.2 ⟨chunk716, List.forall_mem_cons.2 ⟨chunk717, List.forall_mem_cons.2 ⟨chunk718, List.forall_mem_cons.2 ⟨chunk719, List.forall_mem_cons.2 ⟨chunk720, List.forall_mem_cons.2 ⟨chunk721, List.forall_mem_cons.2 ⟨chunk722, List.forall_mem_cons.2 ⟨chunk723, List.forall_mem_cons.2 ⟨chunk724, List.forall_mem_cons.2 ⟨chunk725, List.forall_mem_cons.2 ⟨chunk726, List.forall_mem_cons.2 ⟨chunk727, List.forall_mem_cons.2 ⟨chunk728, List.forall_mem_cons.2 ⟨chunk729, List.forall_mem_cons.2 ⟨chunk730, List.forall_mem_cons.2 ⟨chunk731, List.forall_mem_cons.2 ⟨chunk732, List.forall_mem_cons.2 ⟨chunk733, List.forall_mem_cons.2 ⟨chunk734, List.forall_mem_cons.2 ⟨chunk735, List.forall_mem_cons.2 ⟨chunk736, List.forall_mem_cons.2 ⟨chunk737, List.forall_mem_cons.2 ⟨chunk738, List.forall_mem_cons.2 ⟨chunk739, List.forall_mem_cons.2 ⟨chunk740, List.forall_mem_cons.2 ⟨chunk741, List.forall_mem_cons.2 ⟨chunk742, List.forall_mem_cons.2 ⟨chunk743, List.forall_mem_cons.2 ⟨chunk744, List.forall_mem_cons.2 ⟨chunk745, List.forall_mem_cons.2 ⟨chunk746, List.forall_mem_cons.2 ⟨chunk747, List.forall_mem_cons.2 ⟨chunk748, List.forall_mem_cons.2 ⟨chunk749, List.forall_mem_cons.2 ⟨chunk750, List.forall_mem_cons.2 ⟨chunk751, List.forall_mem_cons.2 ⟨chunk752, List.forall_mem_cons.2 ⟨chunk753, List.forall_mem_cons.2 ⟨chunk754, List.forall_mem_cons.2 ⟨chunk755, List.forall_mem_cons.2 ⟨chunk756, List.forall_mem_cons.2 ⟨chunk757, List.forall_mem_cons.2 ⟨chunk758, List.forall_mem_cons.2 ⟨chunk759, List.forall_mem_cons.2 ⟨chunk760, List.forall_mem_cons.2 ⟨chunk761, List.forall_mem_cons.2 ⟨chunk762, List.forall_mem_cons.2 ⟨chunk763, List.forall_mem_cons.2 ⟨chunk764, List.forall_mem_cons.2 ⟨chunk765, List.forall_mem_cons.2 ⟨chunk766, List.forall_mem_cons.2 ⟨chunk767, List.forall_mem_cons.2 ⟨chunk768, List.forall_mem_cons.2 ⟨chunk769, List.forall_mem_cons.2 ⟨chunk770, List.forall_mem_cons.2 ⟨chunk771, List.forall_mem_cons.2 ⟨chunk772, List.forall_mem_cons.2 ⟨chunk773, List.forall_mem_cons.2 ⟨chunk774, List.forall_mem_cons.2 ⟨chunk775, List.forall_mem_cons.2 ⟨chunk776, List.forall_mem_cons.2 ⟨chunk777, List.forall_mem_cons.2 ⟨chunk778, List.forall_mem_cons.2 ⟨chunk779, List.forall_mem_cons.2 ⟨chunk780, List.forall_mem_cons.2 ⟨chunk781, List.forall_mem_cons.2 ⟨chunk782, List.forall_mem_cons.2 ⟨chunk783, List.forall_mem_cons.2 ⟨chunk784, List.forall_mem_cons.2 ⟨chunk785, List.forall_mem_cons.2 ⟨chunk786, List.forall_mem_cons.2 ⟨chunk787, List.forall_mem_cons.2 ⟨chunk788, List.forall_mem_cons.2 ⟨chunk789, List.forall_mem_cons.2 ⟨chunk790, List.forall_mem_cons.2 ⟨chunk791, List.forall_mem_cons.2 ⟨chunk792, List.forall_mem_cons.2 ⟨chunk793, List.forall_mem_cons.2 ⟨chunk794, List.forall_mem_cons.2 ⟨chunk795, List.forall_mem_cons.2 ⟨chunk796, List.forall_mem_cons.2 ⟨chunk797, List.forall_mem_cons.2 ⟨chunk798, List.forall_mem_cons.2 ⟨chunk799, List.forall_mem_cons.2 ⟨chunk800, List.forall_mem_cons.2 ⟨chunk801, List.forall_mem_cons.2 ⟨chunk802, List.forall_mem_cons.2 ⟨chunk803, List.forall_mem_cons.2 ⟨chunk804, List.forall_mem_cons.2 ⟨chunk805, List.forall_mem_cons.2 ⟨chunk806, List.forall_mem_cons.2 ⟨chunk807, List.forall_mem_cons.2 ⟨chunk808, List.forall_mem_cons.2 ⟨chunk809, List.forall_mem_cons.2 ⟨chunk810, List.forall_mem_cons.2 ⟨chunk811, List.forall_mem_cons.2 ⟨chunk812, List.forall_mem_cons.2 ⟨chunk813, List.forall_mem_cons.2 ⟨chunk814, List.forall_mem_cons.2 ⟨chunk815, List.forall_mem_cons.2 ⟨chunk816, List.forall_mem_cons.2 ⟨chunk817, List.forall_mem_cons.2 ⟨chunk818, List.forall_mem_cons.2 ⟨chunk819, List.forall_mem_cons.2 ⟨chunk820, List.forall_mem_cons.2 ⟨chunk821, List.forall_mem_cons.2 ⟨chunk822, List.forall_mem_cons.2 ⟨chunk823, List.forall_mem_cons.2 ⟨chunk824, List.forall_mem_cons.2 ⟨chunk825, List.forall_mem_cons.2 ⟨chunk826, List.forall_mem_cons.2 ⟨chunk827, List.forall_mem_cons.2 ⟨chunk828, List.forall_mem_cons.2 ⟨chunk829, List.forall_mem_cons.2 ⟨chunk830, List.forall_mem_cons.2 ⟨chunk831, List.forall_mem_cons.2 ⟨chunk832, List.forall_mem_cons.2 ⟨chunk833, List.forall_mem_cons.2 ⟨chunk834, List.forall_mem_cons.2 ⟨chunk835, List.forall_mem_cons.2 ⟨chunk836, List.forall_mem_cons.2 ⟨chunk837, List.forall_mem_cons.2 ⟨chunk838, List.forall_mem_cons.2 ⟨chunk839, List.forall_mem_cons.2 ⟨chunk840, List.forall_mem_cons.2 ⟨chunk841, List.forall_mem_cons.2 ⟨chunk842, List.forall_mem_cons.2 ⟨chunk843, List.forall_mem_cons.2 ⟨chunk844, List.forall_mem_cons.2 ⟨chunk845, List.forall_mem_cons.2 ⟨chunk846, List.forall_mem_cons.2 ⟨chunk847, List.forall_mem_cons.2 ⟨chunk848, List.forall_mem_cons.2 ⟨chunk849, List.forall_mem_cons.2 ⟨chunk850, List.forall_mem_cons.2 ⟨chunk851, List.forall_mem_cons.2 ⟨chunk852, List.forall_mem_cons.2 ⟨chunk853, List.forall_mem_cons.2 ⟨chunk854, List.forall_mem_cons.2 ⟨chunk855, List.forall_mem_cons.2 ⟨chunk856, List.forall_mem_cons.2 ⟨chunk857, List.forall_mem_cons.2 ⟨chunk858, List.forall_mem_cons.2 ⟨chunk859, List.forall_mem_cons.2 ⟨chunk860, List.forall_mem_cons.2 ⟨chunk861, List.forall_mem_cons.2 ⟨chunk862, List.forall_mem_cons.2 ⟨chunk863, List.forall_mem_cons.2 ⟨chunk864, List.forall_mem_cons.2 ⟨chunk865, List.forall_mem_cons.2 ⟨chunk866, List.forall_mem_cons.2 ⟨chunk867, List.forall_mem_cons.2 ⟨chunk868, List.forall_mem_cons.2 ⟨chunk869, List.forall_mem_cons.2 ⟨chunk870, List.forall_mem_cons.2 ⟨chunk871, List.forall_mem_cons.2 ⟨chunk872, List.forall_mem_cons.2 ⟨chunk873, List.forall_mem_cons.2 ⟨chunk874, List.forall_mem_cons.2 ⟨chunk875, List.forall_mem_cons.2 ⟨chunk876, List.forall_mem_cons.2 ⟨chunk877, List.forall_mem_cons.2 ⟨chunk878, List.forall_mem_cons.2 ⟨chunk879, List.forall_mem_cons.2 ⟨chunk880, List.forall_mem_cons.2 ⟨chunk881, List.forall_mem_cons.2 ⟨chunk882, List.forall_mem_cons.2 ⟨chunk883, List.forall_mem_cons.2 ⟨chunk884, List.forall_mem_cons.2 ⟨chunk885, List.forall_mem_cons.2 ⟨chunk886, List.forall_mem_cons.2 ⟨chunk887, List.forall_mem_cons.2 ⟨chunk888, List.forall_mem_cons.2 ⟨chunk889, List.forall_mem_cons.2 ⟨chunk890, List.forall_mem_cons.2 ⟨chunk891, List.forall_mem_cons.2 ⟨chunk892, List.forall_mem_cons.2 ⟨chunk893, List.forall_mem_cons.2 ⟨chunk894, List.forall_mem_cons.2 ⟨chunk895, List.forall_mem_cons.2 ⟨chunk896, List.forall_mem_cons.2 ⟨chunk897, List.forall_mem_cons.2 ⟨chunk898, List.forall_mem_cons.2 ⟨chunk899, List.forall_mem_cons.2 ⟨chunk900, List.forall_mem_cons.2 ⟨chunk901, List.forall_mem_cons.2 ⟨chunk902, List.forall_mem_cons.2 ⟨chunk903, List.forall_mem_cons.2 ⟨chunk904, List.forall_mem_cons.2 ⟨chunk905, List.forall_mem_cons.2 ⟨chunk906, List.forall_mem_cons.2 ⟨chunk907, List.forall_mem_cons.2 ⟨chunk908, List.forall_mem_cons.2 ⟨chunk909, List.forall_mem_cons.2 ⟨chunk910, List.forall_mem_cons.2 ⟨chunk911, List.forall_mem_cons.2 ⟨chunk912, List.forall_mem_cons.2 ⟨chunk913, List.forall_mem_cons.2 ⟨chunk914, List.forall_mem_cons.2 ⟨chunk915, List.forall_mem_cons.2 ⟨chunk916, List.forall_mem_cons.2 ⟨chunk917, List.forall_mem_cons.2 ⟨chunk918, List.forall_mem_cons.2 ⟨chunk919, List.forall_mem_cons.2 ⟨chunk920, List.forall_mem_cons.2 ⟨chunk921, List.forall_mem_cons.2 ⟨chunk922, List.forall_mem_cons.2 ⟨chunk923, List.forall_mem_cons.2 ⟨chunk924, List.forall_mem_cons.2 ⟨chunk925, List.forall_mem_cons.2 ⟨chunk926, List.forall_mem_cons.2 ⟨chunk927, List.forall_mem_cons.2 ⟨chunk928, List.forall_mem_cons.2 ⟨chunk929, List.forall_mem_cons.2 ⟨chunk930, List.forall_mem_cons.2 ⟨chunk931, List.forall_mem_cons.2 ⟨chunk932, List.forall_mem_cons.2 ⟨chunk933, List.forall_mem_cons.2 ⟨chunk934, List.forall_mem_cons.2 ⟨chunk935, List.forall_mem_cons.2 ⟨chunk936, List.forall_mem_cons.2 ⟨chunk937, List.forall_mem_cons.2 ⟨chunk938, List.forall_mem_cons.2 ⟨chunk939, List.forall_mem_cons.2 ⟨chunk940, List.forall_mem_cons.2 ⟨chunk941, List.forall_mem_cons.2 ⟨chunk942, List.forall_mem_cons.2 ⟨chunk943, List.forall_mem_cons.2 ⟨chunk944, List.forall_mem_cons.2 ⟨chunk945, List.forall_mem_cons.2 ⟨chunk946, List.forall_mem_cons.2 ⟨chunk947, List.forall_mem_cons.2 ⟨chunk948, List.forall_mem_cons.2 ⟨chunk949, List.forall_mem_cons.2 ⟨chunk950, List.forall_mem_cons.2 ⟨chunk951, List.forall_mem_cons.2 ⟨chunk952, List.forall_mem_cons.2 ⟨chunk953, List.forall_mem_cons.2 ⟨chunk954, List.forall_mem_cons.2 ⟨chunk955, List.forall_mem_cons.2 ⟨chunk956, List.forall_mem_cons.2 ⟨chunk957, List.forall_mem_cons.2 ⟨chunk958, List.forall_mem_cons.2 ⟨chunk959, List.forall_mem_cons.2 ⟨chunk960, List.forall_mem_cons.2 ⟨chunk961, List.forall_mem_cons.2 ⟨chunk962, List.forall_mem_cons.2 ⟨chunk963, List.forall_mem_cons.2 ⟨chunk964, List.forall_mem_cons.2 ⟨chunk965, List.forall_mem_cons.2 ⟨chunk966, List.forall_mem_cons.2 ⟨chunk967, List.forall_mem_cons.2 ⟨chunk968, List.forall_mem_cons.2 ⟨chunk969, List.forall_mem_cons.2 ⟨chunk970, List.forall_mem_cons.2 ⟨chunk971, List.forall_mem_cons.2 ⟨chunk972, List.forall_mem_cons.2 ⟨chunk973, List.forall_mem_cons.2 ⟨chunk974, List.forall_mem_cons.2 ⟨chunk975, List.forall_mem_cons.2 ⟨chunk976, List.forall_mem_cons.2 ⟨chunk977, List.forall_mem_cons.2 ⟨chunk978, List.forall_mem_cons.2 ⟨chunk979, List.forall_mem_cons.2 ⟨chunk980, List.forall_mem_cons.2 ⟨chunk981, List.forall_mem_cons.2 ⟨chunk982, List.forall_mem_cons.2 ⟨chunk983, List.forall_mem_cons.2 ⟨chunk984, List.forall_mem_cons.2 ⟨chunk985, List.forall_mem_cons.2 ⟨chunk986, List.forall_mem_cons.2 ⟨chunk987, List.forall_mem_cons.2 ⟨chunk988, List.forall_mem_cons.2 ⟨chunk989, List.forall_mem_cons.2 ⟨chunk990, List.forall_mem_cons.2 ⟨chunk991, List.forall_mem_cons.2 ⟨chunk992, List.forall_mem_cons.2 ⟨chunk993, List.forall_mem_cons.2 ⟨chunk994, List.forall_mem_cons.2 ⟨chunk995, List.forall_mem_cons.2 ⟨chunk996, List.forall_mem_cons.2 ⟨chunk997, List.forall_mem_cons.2 ⟨chunk998, List.forall_mem_cons.2 ⟨chunk999, List.forall_mem_cons.2 ⟨chunk1000, List.forall_mem_cons.2 ⟨chunk1001, List.forall_mem_cons.2 ⟨chunk1002, List.forall_mem_cons.2 ⟨chunk1003, List.forall_mem_cons.2 ⟨chunk1004, List.forall_mem_cons.2 ⟨chunk1005, List.forall_mem_cons.2 ⟨chunk1006, List.forall_mem_cons.2 ⟨chunk1007, List.forall_mem_cons.2 ⟨chunk1008, List.forall_mem_cons.2 ⟨chunk1009, List.forall_mem_cons.2 ⟨chunk1010, List.forall_mem_cons.2 ⟨chunk1011, List.forall_mem_cons.2 ⟨chunk1012, List.forall_mem_cons.2 ⟨chunk1013, List.forall_mem_cons.2 ⟨chunk1014, List.forall_mem_cons.2 ⟨chunk1015, List.forall_mem_cons.2 ⟨chunk1016, List.forall_mem_cons.2 ⟨chunk1017, List.forall_mem_cons.2 ⟨chunk1018, List.forall_mem_cons.2 ⟨chunk1019, List.forall_mem_cons.2 ⟨chunk1020, List.forall_mem_cons.2 ⟨chunk1021, List.forall_mem_cons.2 ⟨chunk1022, List.forall_mem_cons.2 ⟨chunk1023, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem Q_of_length (b : List Bool) (hb : b.length = 16) (hne : b ≠ List.replicate 16 true) :
    Q b := by
  have hp : (b.take 10).length = 10 := by simp [hb]
  have hs : (b.drop 10).length = 6 := by simp [hb]
  have h1 : b.take 10 ∈ allBits 10 := by have := mem_allBits (b.take 10); rwa [hp] at this
  have h2 : b.drop 10 ∈ allBits 6 := by have := mem_allBits (b.drop 10); rwa [hs] at this
  have h := all_chunks (b.take 10) h1 (b.drop 10) h2
  rw [List.take_append_drop] at h
  exact h hne

theorem ofBits_replicate : (ofBits (List.replicate 16 true) : Finset (Fin 16)) = Finset.univ := by
  decide +kernel

theorem dist_lt (x y : Fin 16) : G.dist x y < 4 := by
  rw [dist_eq]; have := D_le x y; omega

theorem not_isMResolving (W : Finset (Fin 16)) (hW : W ≠ Finset.univ) : ¬ IsMResolving G W := by
  set b := List.ofFn (fun i : Fin 16 => decide (i ∈ W)) with hbdef
  have hWb : W = ofBits b := eq_ofBits W
  have hb : b.length = 16 := by simp [hbdef]
  have hne : b ≠ List.replicate 16 true := by
    intro h; apply hW; rw [hWb, h, ofBits_replicate]
  obtain ⟨u, v, huv, h⟩ := Q_of_length b hb hne
  rw [hWb]
  exact not_isMResolving_of_counts G _ u v huv 4 dist_lt (by simpa only [dist_eq] using h)

theorem univ_counts : ∀ u v : Fin 16, u ≠ v → ∃ d, d < 4 ∧
    ((Finset.univ : Finset (Fin 16)).filter (fun w => D u w = d)).card ≠
    ((Finset.univ : Finset (Fin 16)).filter (fun w => D v w = d)).card := by
  decide +kernel

theorem isMResolving_univ : IsMResolving G Finset.univ := by
  apply isMResolving_of_counts
  intro u v huv
  obtain ⟨d, -, hd⟩ := univ_counts u v huv
  exact ⟨d, by simpa only [dist_eq] using hd⟩

theorem mdim_eq : mdim G = 16 := by
  apply le_antisymm
  · calc mdim G ≤ ((Finset.univ : Finset (Fin 16)).card : ℕ∞) :=
          iInf₂_le (f := fun (W : Finset (Fin 16)) (_ : IsMResolving G W) => (W.card : ℕ∞))
            Finset.univ isMResolving_univ
      _ = 16 := by simp
  · refine le_iInf₂ (fun W hW => ?_)
    by_cases h : W = Finset.univ
    · subst h; simp
    · exact absurd hW (not_isMResolving W h)

end MultisetDim.Graph16
