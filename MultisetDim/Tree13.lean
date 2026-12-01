module

public import MultisetDim.Tree13Part0
public import MultisetDim.Counting

@[expose] public section

/-!
# No proper subset of `V(G)` is m-resolving, so `mdim G = 13`

The decision-tree certificate (`MultisetDim.Tree`): the subtrees below depth 7 are checked in
`Tree13Part*`; here they are glued with `Tree.good_node`.
-/

set_option linter.unusedSectionVars false

namespace MultisetDim.Graph13

theorem g_00100 : Tree.Good D 6412 4 :=
  Tree.good_node' D 6412 4 10 7436 1028 (by decide) (by decide) (by decide) (by decide) g_001000 g_001001

theorem g_0010 : Tree.Good D 2316 4 :=
  Tree.good_node' D 2316 4 12 6412 4100 (by decide) (by decide) (by decide) (by decide) g_00100 g_00101

theorem g_001101 : Tree.Good D 7436 1036 :=
  Tree.good_node' D 7436 1036 1 7438 1038 (by decide) (by decide) (by decide) (by decide) g_0011010 g_0011011

theorem g_00110 : Tree.Good D 6412 12 :=
  Tree.good_node' D 6412 12 10 7436 1036 (by decide) (by decide) (by decide) (by decide) g_001100 g_001101

theorem g_001110 : Tree.Good D 7436 4108 :=
  Tree.good_node' D 7436 4108 1 7438 4110 (by decide) (by decide) (by decide) (by decide) g_0011100 g_0011101

theorem g_00111 : Tree.Good D 6412 4108 :=
  Tree.good_node' D 6412 4108 10 7436 5132 (by decide) (by decide) (by decide) (by decide) g_001110 g_001111

theorem g_0011 : Tree.Good D 2316 12 :=
  Tree.good_node' D 2316 12 12 6412 4108 (by decide) (by decide) (by decide) (by decide) g_00110 g_00111

theorem g_001 : Tree.Good D 2308 4 :=
  Tree.good_node' D 2308 4 3 2316 12 (by decide) (by decide) (by decide) (by decide) g_0010 g_0011

theorem g_00 : Tree.Good D 2304 0 :=
  Tree.good_node' D 2304 0 2 2308 4 (by decide) (by decide) (by decide) (by decide) g_000 g_001

theorem g_01000 : Tree.Good D 6412 2048 :=
  Tree.good_node' D 6412 2048 10 7436 3072 (by decide) (by decide) (by decide) (by decide) g_010000 g_010001

theorem g_0100 : Tree.Good D 2316 2048 :=
  Tree.good_node' D 2316 2048 12 6412 6144 (by decide) (by decide) (by decide) (by decide) g_01000 g_01001

theorem g_010101 : Tree.Good D 7436 3080 :=
  Tree.good_node' D 7436 3080 1 7438 3082 (by decide) (by decide) (by decide) (by decide) g_0101010 g_0101011

theorem g_01010 : Tree.Good D 6412 2056 :=
  Tree.good_node' D 6412 2056 10 7436 3080 (by decide) (by decide) (by decide) (by decide) g_010100 g_010101

theorem g_010110 : Tree.Good D 7436 6152 :=
  Tree.good_node' D 7436 6152 1 7438 6154 (by decide) (by decide) (by decide) (by decide) g_0101100 g_0101101

theorem g_01011 : Tree.Good D 6412 6152 :=
  Tree.good_node' D 6412 6152 10 7436 7176 (by decide) (by decide) (by decide) (by decide) g_010110 g_010111

theorem g_0101 : Tree.Good D 2316 2056 :=
  Tree.good_node' D 2316 2056 12 6412 6152 (by decide) (by decide) (by decide) (by decide) g_01010 g_01011

theorem g_010 : Tree.Good D 2308 2048 :=
  Tree.good_node' D 2308 2048 3 2316 2056 (by decide) (by decide) (by decide) (by decide) g_0100 g_0101

theorem g_01 : Tree.Good D 2304 2048 :=
  Tree.good_node' D 2304 2048 2 2308 2052 (by decide) (by decide) (by decide) (by decide) g_010 g_011

theorem g_0 : Tree.Good D 256 0 :=
  Tree.good_node' D 256 0 11 2304 2048 (by decide) (by decide) (by decide) (by decide) g_00 g_01

theorem g_100001 : Tree.Good D 7436 1280 :=
  Tree.good_node' D 7436 1280 1 7438 1282 (by decide) (by decide) (by decide) (by decide) g_1000010 g_1000011

theorem g_10000 : Tree.Good D 6412 256 :=
  Tree.good_node' D 6412 256 10 7436 1280 (by decide) (by decide) (by decide) (by decide) g_100000 g_100001

theorem g_100011 : Tree.Good D 7436 5376 :=
  Tree.good_node' D 7436 5376 1 7438 5378 (by decide) (by decide) (by decide) (by decide) g_1000110 g_1000111

theorem g_10001 : Tree.Good D 6412 4352 :=
  Tree.good_node' D 6412 4352 10 7436 5376 (by decide) (by decide) (by decide) (by decide) g_100010 g_100011

theorem g_1000 : Tree.Good D 2316 256 :=
  Tree.good_node' D 2316 256 12 6412 4352 (by decide) (by decide) (by decide) (by decide) g_10000 g_10001

theorem g_100101 : Tree.Good D 7436 1288 :=
  Tree.good_node' D 7436 1288 1 7438 1290 (by decide) (by decide) (by decide) (by decide) g_1001010 g_1001011

theorem g_10010 : Tree.Good D 6412 264 :=
  Tree.good_node' D 6412 264 10 7436 1288 (by decide) (by decide) (by decide) (by decide) g_100100 g_100101

theorem g_100111 : Tree.Good D 7436 5384 :=
  Tree.good_node' D 7436 5384 1 7438 5386 (by decide) (by decide) (by decide) (by decide) g_1001110 g_1001111

theorem g_10011 : Tree.Good D 6412 4360 :=
  Tree.good_node' D 6412 4360 10 7436 5384 (by decide) (by decide) (by decide) (by decide) g_100110 g_100111

theorem g_1001 : Tree.Good D 2316 264 :=
  Tree.good_node' D 2316 264 12 6412 4360 (by decide) (by decide) (by decide) (by decide) g_10010 g_10011

theorem g_100 : Tree.Good D 2308 256 :=
  Tree.good_node' D 2308 256 3 2316 264 (by decide) (by decide) (by decide) (by decide) g_1000 g_1001

theorem g_10100 : Tree.Good D 6412 260 :=
  Tree.good_node' D 6412 260 10 7436 1284 (by decide) (by decide) (by decide) (by decide) g_101000 g_101001

theorem g_10101 : Tree.Good D 6412 4356 :=
  Tree.good_node' D 6412 4356 10 7436 5380 (by decide) (by decide) (by decide) (by decide) g_101010 g_101011

theorem g_1010 : Tree.Good D 2316 260 :=
  Tree.good_node' D 2316 260 12 6412 4356 (by decide) (by decide) (by decide) (by decide) g_10100 g_10101

theorem g_101100 : Tree.Good D 7436 268 :=
  Tree.good_node' D 7436 268 1 7438 270 (by decide) (by decide) (by decide) (by decide) g_1011000 g_1011001

theorem g_101101 : Tree.Good D 7436 1292 :=
  Tree.good_node' D 7436 1292 1 7438 1294 (by decide) (by decide) (by decide) (by decide) g_1011010 g_1011011

theorem g_10110 : Tree.Good D 6412 268 :=
  Tree.good_node' D 6412 268 10 7436 1292 (by decide) (by decide) (by decide) (by decide) g_101100 g_101101

theorem g_101110 : Tree.Good D 7436 4364 :=
  Tree.good_node' D 7436 4364 1 7438 4366 (by decide) (by decide) (by decide) (by decide) g_1011100 g_1011101

theorem g_101111 : Tree.Good D 7436 5388 :=
  Tree.good_node' D 7436 5388 1 7438 5390 (by decide) (by decide) (by decide) (by decide) g_1011110 g_1011111

theorem g_10111 : Tree.Good D 6412 4364 :=
  Tree.good_node' D 6412 4364 10 7436 5388 (by decide) (by decide) (by decide) (by decide) g_101110 g_101111

theorem g_1011 : Tree.Good D 2316 268 :=
  Tree.good_node' D 2316 268 12 6412 4364 (by decide) (by decide) (by decide) (by decide) g_10110 g_10111

theorem g_101 : Tree.Good D 2308 260 :=
  Tree.good_node' D 2308 260 3 2316 268 (by decide) (by decide) (by decide) (by decide) g_1010 g_1011

theorem g_10 : Tree.Good D 2304 256 :=
  Tree.good_node' D 2304 256 2 2308 260 (by decide) (by decide) (by decide) (by decide) g_100 g_101

theorem g_110000 : Tree.Good D 7436 2304 :=
  Tree.good_node' D 7436 2304 1 7438 2306 (by decide) (by decide) (by decide) (by decide) g_1100000 g_1100001

theorem g_110001 : Tree.Good D 7436 3328 :=
  Tree.good_node' D 7436 3328 1 7438 3330 (by decide) (by decide) (by decide) (by decide) g_1100010 g_1100011

theorem g_11000 : Tree.Good D 6412 2304 :=
  Tree.good_node' D 6412 2304 10 7436 3328 (by decide) (by decide) (by decide) (by decide) g_110000 g_110001

theorem g_110010 : Tree.Good D 7436 6400 :=
  Tree.good_node' D 7436 6400 1 7438 6402 (by decide) (by decide) (by decide) (by decide) g_1100100 g_1100101

theorem g_110011 : Tree.Good D 7436 7424 :=
  Tree.good_node' D 7436 7424 1 7438 7426 (by decide) (by decide) (by decide) (by decide) g_1100110 g_1100111

theorem g_11001 : Tree.Good D 6412 6400 :=
  Tree.good_node' D 6412 6400 10 7436 7424 (by decide) (by decide) (by decide) (by decide) g_110010 g_110011

theorem g_1100 : Tree.Good D 2316 2304 :=
  Tree.good_node' D 2316 2304 12 6412 6400 (by decide) (by decide) (by decide) (by decide) g_11000 g_11001

theorem g_110100 : Tree.Good D 7436 2312 :=
  Tree.good_node' D 7436 2312 1 7438 2314 (by decide) (by decide) (by decide) (by decide) g_1101000 g_1101001

theorem g_11010 : Tree.Good D 6412 2312 :=
  Tree.good_node' D 6412 2312 10 7436 3336 (by decide) (by decide) (by decide) (by decide) g_110100 g_110101

theorem g_110110 : Tree.Good D 7436 6408 :=
  Tree.good_node' D 7436 6408 1 7438 6410 (by decide) (by decide) (by decide) (by decide) g_1101100 g_1101101

theorem g_11011 : Tree.Good D 6412 6408 :=
  Tree.good_node' D 6412 6408 10 7436 7432 (by decide) (by decide) (by decide) (by decide) g_110110 g_110111

theorem g_1101 : Tree.Good D 2316 2312 :=
  Tree.good_node' D 2316 2312 12 6412 6408 (by decide) (by decide) (by decide) (by decide) g_11010 g_11011

theorem g_110 : Tree.Good D 2308 2304 :=
  Tree.good_node' D 2308 2304 3 2316 2312 (by decide) (by decide) (by decide) (by decide) g_1100 g_1101

theorem g_111000 : Tree.Good D 7436 2308 :=
  Tree.good_node' D 7436 2308 1 7438 2310 (by decide) (by decide) (by decide) (by decide) g_1110000 g_1110001

theorem g_11100 : Tree.Good D 6412 2308 :=
  Tree.good_node' D 6412 2308 10 7436 3332 (by decide) (by decide) (by decide) (by decide) g_111000 g_111001

theorem g_111010 : Tree.Good D 7436 6404 :=
  Tree.good_node' D 7436 6404 1 7438 6406 (by decide) (by decide) (by decide) (by decide) g_1110100 g_1110101

theorem g_11101 : Tree.Good D 6412 6404 :=
  Tree.good_node' D 6412 6404 10 7436 7428 (by decide) (by decide) (by decide) (by decide) g_111010 g_111011

theorem g_1110 : Tree.Good D 2316 2308 :=
  Tree.good_node' D 2316 2308 12 6412 6404 (by decide) (by decide) (by decide) (by decide) g_11100 g_11101

theorem g_111100 : Tree.Good D 7436 2316 :=
  Tree.good_node' D 7436 2316 1 7438 2318 (by decide) (by decide) (by decide) (by decide) g_1111000 g_1111001

theorem g_111101 : Tree.Good D 7436 3340 :=
  Tree.good_node' D 7436 3340 1 7438 3342 (by decide) (by decide) (by decide) (by decide) g_1111010 g_1111011

theorem g_11110 : Tree.Good D 6412 2316 :=
  Tree.good_node' D 6412 2316 10 7436 3340 (by decide) (by decide) (by decide) (by decide) g_111100 g_111101

theorem g_111110 : Tree.Good D 7436 6412 :=
  Tree.good_node' D 7436 6412 1 7438 6414 (by decide) (by decide) (by decide) (by decide) g_1111100 g_1111101

theorem g_111111 : Tree.Good D 7436 7436 :=
  Tree.good_node' D 7436 7436 1 7438 7438 (by decide) (by decide) (by decide) (by decide) g_1111110 g_1111111

theorem g_11111 : Tree.Good D 6412 6412 :=
  Tree.good_node' D 6412 6412 10 7436 7436 (by decide) (by decide) (by decide) (by decide) g_111110 g_111111

theorem g_1111 : Tree.Good D 2316 2316 :=
  Tree.good_node' D 2316 2316 12 6412 6412 (by decide) (by decide) (by decide) (by decide) g_11110 g_11111

theorem g_111 : Tree.Good D 2308 2308 :=
  Tree.good_node' D 2308 2308 3 2316 2316 (by decide) (by decide) (by decide) (by decide) g_1110 g_1111

theorem g_11 : Tree.Good D 2304 2304 :=
  Tree.good_node' D 2304 2304 2 2308 2308 (by decide) (by decide) (by decide) (by decide) g_110 g_111

theorem g_1 : Tree.Good D 256 256 :=
  Tree.good_node' D 256 256 11 2304 2304 (by decide) (by decide) (by decide) (by decide) g_10 g_11

theorem g_root : Tree.Good D 0 0 :=
  Tree.good_node' D 0 0 8 256 256 (by decide) (by decide) (by decide) (by decide) g_0 g_1

theorem dist_lt (x y : Fin 13) : G.dist x y < 4 := by
  rw [dist_eq]; exact D_lt x y

theorem not_isMResolving (W : Finset (Fin 13)) (hW : W ≠ Finset.univ) : ¬ IsMResolving G W := by
  obtain ⟨u, v, huv, h⟩ := g_root W (fun w hw => by simp at hw) hW
  exact not_isMResolving_of_counts G W u v huv 4 dist_lt (fun d _ => by simpa only [dist_eq] using h d)

theorem univ_counts : ∀ u v : Fin 13, u ≠ v → ∃ d, d < 4 ∧
    ((Finset.univ : Finset (Fin 13)).filter (fun w => D u w = d)).card ≠
    ((Finset.univ : Finset (Fin 13)).filter (fun w => D v w = d)).card := by
  decide +kernel

theorem isMResolving_univ : IsMResolving G Finset.univ := by
  apply isMResolving_of_counts
  intro u v huv
  obtain ⟨d, -, hd⟩ := univ_counts u v huv
  exact ⟨d, by simpa only [dist_eq] using hd⟩

theorem mdim_eq : mdim G = 13 := by
  apply le_antisymm
  · calc mdim G ≤ ((Finset.univ : Finset (Fin 13)).card : ℕ∞) :=
          iInf₂_le (f := fun (W : Finset (Fin 13)) (_ : IsMResolving G W) => (W.card : ℕ∞))
            Finset.univ isMResolving_univ
      _ = 13 := by simp
  · refine le_iInf₂ (fun W hW => ?_)
    by_cases h : W = Finset.univ
    · subst h; simp
    · exact absurd hW (not_isMResolving W h)

end MultisetDim.Graph13
