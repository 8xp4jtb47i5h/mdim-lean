module

public import MultisetDim.Tree16Part0
public import MultisetDim.Tree16Part1
public import MultisetDim.Counting

@[expose] public section

/-!
# No proper subset of `V(G)` is m-resolving, so `mdim G = 16`

The decision-tree certificate (`MultisetDim.Tree`): the subtrees below depth 7 are checked in
`Tree16Part*`; here they are glued with `Tree.good_node`.
-/

set_option linter.unusedSectionVars false

namespace MultisetDim.Graph16

theorem g_001000 : Tree.Good D 43332 8192 :=
  Tree.good_node' D 43332 8192 1 43334 8194 (by decide) (by decide) (by decide) (by decide) g_0010000 g_0010001

theorem g_001001 : Tree.Good D 43332 8196 :=
  Tree.good_node' D 43332 8196 1 43334 8198 (by decide) (by decide) (by decide) (by decide) g_0010010 g_0010011

theorem g_00100 : Tree.Good D 43328 8192 :=
  Tree.good_node' D 43328 8192 2 43332 8196 (by decide) (by decide) (by decide) (by decide) g_001000 g_001001

theorem g_001010 : Tree.Good D 43332 10240 :=
  Tree.good_node' D 43332 10240 1 43334 10242 (by decide) (by decide) (by decide) (by decide) g_0010100 g_0010101

theorem g_001011 : Tree.Good D 43332 10244 :=
  Tree.good_node' D 43332 10244 1 43334 10246 (by decide) (by decide) (by decide) (by decide) g_0010110 g_0010111

theorem g_00101 : Tree.Good D 43328 10240 :=
  Tree.good_node' D 43328 10240 2 43332 10244 (by decide) (by decide) (by decide) (by decide) g_001010 g_001011

theorem g_0010 : Tree.Good D 41280 8192 :=
  Tree.good_node' D 41280 8192 11 43328 10240 (by decide) (by decide) (by decide) (by decide) g_00100 g_00101

theorem g_001100 : Tree.Good D 43332 8256 :=
  Tree.good_node' D 43332 8256 1 43334 8258 (by decide) (by decide) (by decide) (by decide) g_0011000 g_0011001

theorem g_001101 : Tree.Good D 43332 8260 :=
  Tree.good_node' D 43332 8260 1 43334 8262 (by decide) (by decide) (by decide) (by decide) g_0011010 g_0011011

theorem g_00110 : Tree.Good D 43328 8256 :=
  Tree.good_node' D 43328 8256 2 43332 8260 (by decide) (by decide) (by decide) (by decide) g_001100 g_001101

theorem g_001110 : Tree.Good D 43332 10304 :=
  Tree.good_node' D 43332 10304 1 43334 10306 (by decide) (by decide) (by decide) (by decide) g_0011100 g_0011101

theorem g_001111 : Tree.Good D 43332 10308 :=
  Tree.good_node' D 43332 10308 1 43334 10310 (by decide) (by decide) (by decide) (by decide) g_0011110 g_0011111

theorem g_00111 : Tree.Good D 43328 10304 :=
  Tree.good_node' D 43328 10304 2 43332 10308 (by decide) (by decide) (by decide) (by decide) g_001110 g_001111

theorem g_0011 : Tree.Good D 41280 8256 :=
  Tree.good_node' D 41280 8256 11 43328 10304 (by decide) (by decide) (by decide) (by decide) g_00110 g_00111

theorem g_001 : Tree.Good D 41216 8192 :=
  Tree.good_node' D 41216 8192 6 41280 8256 (by decide) (by decide) (by decide) (by decide) g_0010 g_0011

theorem g_00 : Tree.Good D 33024 0 :=
  Tree.good_node' D 33024 0 13 41216 8192 (by decide) (by decide) (by decide) (by decide) g_000 g_001

theorem g_010000 : Tree.Good D 43332 256 :=
  Tree.good_node' D 43332 256 1 43334 258 (by decide) (by decide) (by decide) (by decide) g_0100000 g_0100001

theorem g_010001 : Tree.Good D 43332 260 :=
  Tree.good_node' D 43332 260 1 43334 262 (by decide) (by decide) (by decide) (by decide) g_0100010 g_0100011

theorem g_01000 : Tree.Good D 43328 256 :=
  Tree.good_node' D 43328 256 2 43332 260 (by decide) (by decide) (by decide) (by decide) g_010000 g_010001

theorem g_010011 : Tree.Good D 43332 2308 :=
  Tree.good_node' D 43332 2308 1 43334 2310 (by decide) (by decide) (by decide) (by decide) g_0100110 g_0100111

theorem g_01001 : Tree.Good D 43328 2304 :=
  Tree.good_node' D 43328 2304 2 43332 2308 (by decide) (by decide) (by decide) (by decide) g_010010 g_010011

theorem g_0100 : Tree.Good D 41280 256 :=
  Tree.good_node' D 41280 256 11 43328 2304 (by decide) (by decide) (by decide) (by decide) g_01000 g_01001

theorem g_010100 : Tree.Good D 43332 320 :=
  Tree.good_node' D 43332 320 1 43334 322 (by decide) (by decide) (by decide) (by decide) g_0101000 g_0101001

theorem g_010101 : Tree.Good D 43332 324 :=
  Tree.good_node' D 43332 324 1 43334 326 (by decide) (by decide) (by decide) (by decide) g_0101010 g_0101011

theorem g_01010 : Tree.Good D 43328 320 :=
  Tree.good_node' D 43328 320 2 43332 324 (by decide) (by decide) (by decide) (by decide) g_010100 g_010101

theorem g_010110 : Tree.Good D 43332 2368 :=
  Tree.good_node' D 43332 2368 1 43334 2370 (by decide) (by decide) (by decide) (by decide) g_0101100 g_0101101

theorem g_010111 : Tree.Good D 43332 2372 :=
  Tree.good_node' D 43332 2372 1 43334 2374 (by decide) (by decide) (by decide) (by decide) g_0101110 g_0101111

theorem g_01011 : Tree.Good D 43328 2368 :=
  Tree.good_node' D 43328 2368 2 43332 2372 (by decide) (by decide) (by decide) (by decide) g_010110 g_010111

theorem g_0101 : Tree.Good D 41280 320 :=
  Tree.good_node' D 41280 320 11 43328 2368 (by decide) (by decide) (by decide) (by decide) g_01010 g_01011

theorem g_010 : Tree.Good D 41216 256 :=
  Tree.good_node' D 41216 256 6 41280 320 (by decide) (by decide) (by decide) (by decide) g_0100 g_0101

theorem g_011001 : Tree.Good D 43332 8452 :=
  Tree.good_node' D 43332 8452 1 43334 8454 (by decide) (by decide) (by decide) (by decide) g_0110010 g_0110011

theorem g_01100 : Tree.Good D 43328 8448 :=
  Tree.good_node' D 43328 8448 2 43332 8452 (by decide) (by decide) (by decide) (by decide) g_011000 g_011001

theorem g_011010 : Tree.Good D 43332 10496 :=
  Tree.good_node' D 43332 10496 1 43334 10498 (by decide) (by decide) (by decide) (by decide) g_0110100 g_0110101

theorem g_01101 : Tree.Good D 43328 10496 :=
  Tree.good_node' D 43328 10496 2 43332 10500 (by decide) (by decide) (by decide) (by decide) g_011010 g_011011

theorem g_0110 : Tree.Good D 41280 8448 :=
  Tree.good_node' D 41280 8448 11 43328 10496 (by decide) (by decide) (by decide) (by decide) g_01100 g_01101

theorem g_011100 : Tree.Good D 43332 8512 :=
  Tree.good_node' D 43332 8512 1 43334 8514 (by decide) (by decide) (by decide) (by decide) g_0111000 g_0111001

theorem g_011101 : Tree.Good D 43332 8516 :=
  Tree.good_node' D 43332 8516 1 43334 8518 (by decide) (by decide) (by decide) (by decide) g_0111010 g_0111011

theorem g_01110 : Tree.Good D 43328 8512 :=
  Tree.good_node' D 43328 8512 2 43332 8516 (by decide) (by decide) (by decide) (by decide) g_011100 g_011101

theorem g_011111 : Tree.Good D 43332 10564 :=
  Tree.good_node' D 43332 10564 1 43334 10566 (by decide) (by decide) (by decide) (by decide) g_0111110 g_0111111

theorem g_01111 : Tree.Good D 43328 10560 :=
  Tree.good_node' D 43328 10560 2 43332 10564 (by decide) (by decide) (by decide) (by decide) g_011110 g_011111

theorem g_0111 : Tree.Good D 41280 8512 :=
  Tree.good_node' D 41280 8512 11 43328 10560 (by decide) (by decide) (by decide) (by decide) g_01110 g_01111

theorem g_011 : Tree.Good D 41216 8448 :=
  Tree.good_node' D 41216 8448 6 41280 8512 (by decide) (by decide) (by decide) (by decide) g_0110 g_0111

theorem g_01 : Tree.Good D 33024 256 :=
  Tree.good_node' D 33024 256 13 41216 8448 (by decide) (by decide) (by decide) (by decide) g_010 g_011

theorem g_0 : Tree.Good D 32768 0 :=
  Tree.good_node' D 32768 0 8 33024 256 (by decide) (by decide) (by decide) (by decide) g_00 g_01

theorem g_100001 : Tree.Good D 43332 32772 :=
  Tree.good_node' D 43332 32772 1 43334 32774 (by decide) (by decide) (by decide) (by decide) g_1000010 g_1000011

theorem g_10000 : Tree.Good D 43328 32768 :=
  Tree.good_node' D 43328 32768 2 43332 32772 (by decide) (by decide) (by decide) (by decide) g_100000 g_100001

theorem g_100010 : Tree.Good D 43332 34816 :=
  Tree.good_node' D 43332 34816 1 43334 34818 (by decide) (by decide) (by decide) (by decide) g_1000100 g_1000101

theorem g_10001 : Tree.Good D 43328 34816 :=
  Tree.good_node' D 43328 34816 2 43332 34820 (by decide) (by decide) (by decide) (by decide) g_100010 g_100011

theorem g_1000 : Tree.Good D 41280 32768 :=
  Tree.good_node' D 41280 32768 11 43328 34816 (by decide) (by decide) (by decide) (by decide) g_10000 g_10001

theorem g_100100 : Tree.Good D 43332 32832 :=
  Tree.good_node' D 43332 32832 1 43334 32834 (by decide) (by decide) (by decide) (by decide) g_1001000 g_1001001

theorem g_100101 : Tree.Good D 43332 32836 :=
  Tree.good_node' D 43332 32836 1 43334 32838 (by decide) (by decide) (by decide) (by decide) g_1001010 g_1001011

theorem g_10010 : Tree.Good D 43328 32832 :=
  Tree.good_node' D 43328 32832 2 43332 32836 (by decide) (by decide) (by decide) (by decide) g_100100 g_100101

theorem g_100111 : Tree.Good D 43332 34884 :=
  Tree.good_node' D 43332 34884 1 43334 34886 (by decide) (by decide) (by decide) (by decide) g_1001110 g_1001111

theorem g_10011 : Tree.Good D 43328 34880 :=
  Tree.good_node' D 43328 34880 2 43332 34884 (by decide) (by decide) (by decide) (by decide) g_100110 g_100111

theorem g_1001 : Tree.Good D 41280 32832 :=
  Tree.good_node' D 41280 32832 11 43328 34880 (by decide) (by decide) (by decide) (by decide) g_10010 g_10011

theorem g_100 : Tree.Good D 41216 32768 :=
  Tree.good_node' D 41216 32768 6 41280 32832 (by decide) (by decide) (by decide) (by decide) g_1000 g_1001

theorem g_101001 : Tree.Good D 43332 40964 :=
  Tree.good_node' D 43332 40964 1 43334 40966 (by decide) (by decide) (by decide) (by decide) g_1010010 g_1010011

theorem g_10100 : Tree.Good D 43328 40960 :=
  Tree.good_node' D 43328 40960 2 43332 40964 (by decide) (by decide) (by decide) (by decide) g_101000 g_101001

theorem g_101010 : Tree.Good D 43332 43008 :=
  Tree.good_node' D 43332 43008 1 43334 43010 (by decide) (by decide) (by decide) (by decide) g_1010100 g_1010101

theorem g_10101 : Tree.Good D 43328 43008 :=
  Tree.good_node' D 43328 43008 2 43332 43012 (by decide) (by decide) (by decide) (by decide) g_101010 g_101011

theorem g_1010 : Tree.Good D 41280 40960 :=
  Tree.good_node' D 41280 40960 11 43328 43008 (by decide) (by decide) (by decide) (by decide) g_10100 g_10101

theorem g_101100 : Tree.Good D 43332 41024 :=
  Tree.good_node' D 43332 41024 1 43334 41026 (by decide) (by decide) (by decide) (by decide) g_1011000 g_1011001

theorem g_101101 : Tree.Good D 43332 41028 :=
  Tree.good_node' D 43332 41028 1 43334 41030 (by decide) (by decide) (by decide) (by decide) g_1011010 g_1011011

theorem g_10110 : Tree.Good D 43328 41024 :=
  Tree.good_node' D 43328 41024 2 43332 41028 (by decide) (by decide) (by decide) (by decide) g_101100 g_101101

theorem g_101111 : Tree.Good D 43332 43076 :=
  Tree.good_node' D 43332 43076 1 43334 43078 (by decide) (by decide) (by decide) (by decide) g_1011110 g_1011111

theorem g_10111 : Tree.Good D 43328 43072 :=
  Tree.good_node' D 43328 43072 2 43332 43076 (by decide) (by decide) (by decide) (by decide) g_101110 g_101111

theorem g_1011 : Tree.Good D 41280 41024 :=
  Tree.good_node' D 41280 41024 11 43328 43072 (by decide) (by decide) (by decide) (by decide) g_10110 g_10111

theorem g_101 : Tree.Good D 41216 40960 :=
  Tree.good_node' D 41216 40960 6 41280 41024 (by decide) (by decide) (by decide) (by decide) g_1010 g_1011

theorem g_10 : Tree.Good D 33024 32768 :=
  Tree.good_node' D 33024 32768 13 41216 40960 (by decide) (by decide) (by decide) (by decide) g_100 g_101

theorem g_111001 : Tree.Good D 43332 41220 :=
  Tree.good_node' D 43332 41220 1 43334 41222 (by decide) (by decide) (by decide) (by decide) g_1110010 g_1110011

theorem g_11100 : Tree.Good D 43328 41216 :=
  Tree.good_node' D 43328 41216 2 43332 41220 (by decide) (by decide) (by decide) (by decide) g_111000 g_111001

theorem g_11101 : Tree.Good D 43328 43264 :=
  Tree.good_node' D 43328 43264 2 43332 43268 (by decide) (by decide) (by decide) (by decide) g_111010 g_111011

theorem g_1110 : Tree.Good D 41280 41216 :=
  Tree.good_node' D 41280 41216 11 43328 43264 (by decide) (by decide) (by decide) (by decide) g_11100 g_11101

theorem g_111100 : Tree.Good D 43332 41280 :=
  Tree.good_node' D 43332 41280 1 43334 41282 (by decide) (by decide) (by decide) (by decide) g_1111000 g_1111001

theorem g_111101 : Tree.Good D 43332 41284 :=
  Tree.good_node' D 43332 41284 1 43334 41286 (by decide) (by decide) (by decide) (by decide) g_1111010 g_1111011

theorem g_11110 : Tree.Good D 43328 41280 :=
  Tree.good_node' D 43328 41280 2 43332 41284 (by decide) (by decide) (by decide) (by decide) g_111100 g_111101

theorem g_111111 : Tree.Good D 43332 43332 :=
  Tree.good_node' D 43332 43332 1 43334 43334 (by decide) (by decide) (by decide) (by decide) g_1111110 g_1111111

theorem g_11111 : Tree.Good D 43328 43328 :=
  Tree.good_node' D 43328 43328 2 43332 43332 (by decide) (by decide) (by decide) (by decide) g_111110 g_111111

theorem g_1111 : Tree.Good D 41280 41280 :=
  Tree.good_node' D 41280 41280 11 43328 43328 (by decide) (by decide) (by decide) (by decide) g_11110 g_11111

theorem g_111 : Tree.Good D 41216 41216 :=
  Tree.good_node' D 41216 41216 6 41280 41280 (by decide) (by decide) (by decide) (by decide) g_1110 g_1111

theorem g_11 : Tree.Good D 33024 33024 :=
  Tree.good_node' D 33024 33024 13 41216 41216 (by decide) (by decide) (by decide) (by decide) g_110 g_111

theorem g_1 : Tree.Good D 32768 32768 :=
  Tree.good_node' D 32768 32768 8 33024 33024 (by decide) (by decide) (by decide) (by decide) g_10 g_11

theorem g_root : Tree.Good D 0 0 :=
  Tree.good_node' D 0 0 15 32768 32768 (by decide) (by decide) (by decide) (by decide) g_0 g_1

theorem dist_lt (x y : Fin 16) : G.dist x y < 4 := by
  rw [dist_eq]; exact D_lt x y

theorem not_isMResolving (W : Finset (Fin 16)) (hW : W ≠ Finset.univ) : ¬ IsMResolving G W := by
  obtain ⟨u, v, huv, h⟩ := g_root W (fun w hw => by simp at hw) hW
  exact not_isMResolving_of_counts G W u v huv 4 dist_lt (fun d _ => by simpa only [dist_eq] using h d)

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
