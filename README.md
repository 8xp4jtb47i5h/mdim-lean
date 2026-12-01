# Graphs whose multiset dimension equals their order, on 12 to 24 vertices, in Lean 4

For a set `W` of vertices (landmarks) of a connected graph `G`, the *multiset representation* of a
vertex `v` is the multiset of distances from `v` to the vertices of `W`. The set `W` is
*m-resolving* if distinct vertices have distinct representations, and the *multiset dimension*
`mdim(G)` is the least size of an m-resolving set (`∞` if there is none).

J. Allikvere, [*The Multiset Dimension of Graphs: Extremal Values and King Grids*](https://arxiv.org/abs/2607.28813)
(arXiv:2607.28813), finds by exhaustive search that the connected graphs with `mdim(G) = n(G)` on at
most 11 vertices are exactly eight graphs on 11 vertices. The paper notes that its one-vertex
extensions of these eight graphs give no example on 12 vertices, and asks (Problem `prob:all-n`):

> Does a graph of order `n` with `mdim(G) = n` exist for infinitely many `n`? More strongly, does
> one exist for every `n ≥ 11`?

This repository gives connected graphs with `mdim(G) = n(G)` for every `n` from 12 to 24:

- `MultisetDim.exists_mdim_eq_card_12`
- `MultisetDim.exists_mdim_eq_card_13`
- `MultisetDim.exists_mdim_eq_card_14`
- `MultisetDim.exists_mdim_eq_card_15`
- `MultisetDim.exists_mdim_eq_card_16`
- `MultisetDim.exists_mdim_eq_card_17`
- `MultisetDim.exists_mdim_eq_card_18`
- `MultisetDim.exists_mdim_eq_card_19`
- `MultisetDim.exists_mdim_eq_card_20`
- `MultisetDim.exists_mdim_eq_card_21`
- `MultisetDim.exists_mdim_eq_card_22`
- `MultisetDim.exists_mdim_eq_card_23`
- `MultisetDim.exists_mdim_eq_card_24`

each stating `∃ G : SimpleGraph (Fin n), G.Connected ∧ mdim G = n`. The question for infinitely many
`n` stays open.

## The graphs

All thirteen have diameter 3, like the eight graphs of the paper.

- `n = 12` (graph6 `KeeP^oQ^?EQG`, 27 edges): 0-1, 0-3, 0-4, 0-5, 0-7, 0-11, 1-3, 1-7, 1-9, 2-6, 2-7, 2-9, 3-4, 3-5, 3-7, 3-8, 3-9, 3-11, 4-6, 4-7, 4-9, 5-6, 5-9, 6-8, 6-10, 7-10, 7-11.
- `n = 13` (graph6 `LlJOpmcTYRNGQO`, 34 edges): 0-1, 0-3, 0-5, 0-8, 1-2, 1-5, 1-9, 1-10, 1-11, 1-12, 2-3, 2-4, 2-7, 2-8, 2-11, 3-5, 3-6, 3-7, 3-9, 3-11, 4-6, 4-10, 4-11, 4-12, 5-7, 5-8, 5-9, 6-7, 7-9, 7-10, 7-11, 7-12, 8-9, 8-10.
- `n = 14` (graph6 `MvHemyAs}Wp_TKaC?`, 41 edges): 0-1, 0-2, 0-3, 0-6, 0-7, 0-8, 0-9, 0-10, 0-11, 0-13, 1-3, 1-5, 1-6, 1-7, 1-9, 1-10, 1-12, 2-3, 2-4, 2-5, 3-6, 3-7, 3-9, 3-12, 4-7, 4-10, 4-11, 4-13, 5-6, 5-7, 5-10, 5-11, 5-12, 6-8, 6-9, 7-9, 8-9, 8-12, 9-10, 9-12, 9-13.
- `n = 15` (graph6 `Nt`EAZfUkA\}?Wq\AtO`, 48 edges): 0-1, 0-2, 0-3, 0-4, 0-6, 0-8, 0-10, 0-11, 0-13, 1-5, 1-6, 1-7, 1-8, 1-9, 1-11, 1-13, 2-3, 2-8, 2-11, 3-9, 3-14, 4-7, 4-9, 4-11, 4-13, 5-7, 5-8, 5-11, 5-14, 6-8, 6-9, 6-11, 6-14, 7-8, 7-10, 7-11, 7-12, 7-13, 8-9, 8-11, 8-12, 8-13, 8-14, 9-11, 9-13, 10-14, 11-13, 12-14.
- `n = 16` (graph6 `OQPwKtmbAu@?XGR@rvz\F`, 55 edges): 0-2, 0-7, 0-9, 0-14, 1-3, 1-4, 1-5, 1-8, 1-10, 1-12, 1-13, 1-15, 2-5, 2-8, 2-12, 2-15, 3-5, 3-7, 3-10, 3-14, 4-5, 4-7, 4-8, 4-9, 4-10, 4-11, 4-13, 4-14, 4-15, 5-6, 5-8, 5-9, 5-12, 5-13, 5-14, 5-15, 6-7, 6-8, 6-10, 6-14, 6-15, 7-10, 8-12, 8-14, 8-15, 9-14, 10-14, 11-13, 11-14, 12-13, 12-14, 12-15, 13-14, 13-15, 14-15.
- `n = 17` (graph6 `PEgSfcoP]qqgbrbve?sMaGCc`, 58 edges): 0-3, 0-4, 0-6, 0-7, 0-10, 0-11, 0-12, 0-13, 0-15, 1-3, 1-7, 1-9, 1-10, 2-4, 2-7, 2-8, 2-14, 2-16, 3-5, 3-6, 3-7, 3-8, 3-10, 3-11, 3-14, 4-10, 4-12, 4-13, 5-9, 5-11, 5-12, 5-13, 5-15, 6-7, 6-12, 6-13, 6-15, 7-9, 7-10, 7-11, 7-12, 7-13, 7-15, 8-9, 9-10, 9-13, 9-15, 9-16, 10-12, 10-13, 11-12, 11-13, 11-14, 12-13, 12-14, 12-16, 13-15, 15-16.
- `n = 18` (graph6 `QUG[d@KhMhCGoPuuGH]DZsQRDHW`, 63 edges): 0-2, 0-3, 0-6, 0-7, 0-9, 0-10, 0-12, 0-13, 0-15, 0-16, 0-17, 1-3, 1-8, 1-10, 1-12, 1-13, 1-14, 1-15, 1-16, 1-17, 2-4, 2-7, 2-9, 2-11, 3-5, 3-6, 3-10, 3-13, 3-16, 4-5, 4-8, 4-13, 5-8, 5-9, 5-10, 5-17, 6-13, 6-15, 7-11, 7-12, 7-13, 7-14, 7-16, 7-17, 8-9, 8-10, 8-15, 9-13, 10-13, 10-14, 10-15, 10-16, 10-17, 11-12, 11-15, 12-14, 13-14, 13-15, 13-16, 13-17, 14-15, 15-17, 16-17.
- `n = 19` (graph6 `RAu_^tW]oHAAOK_C\MeoPSKa?E_^~o`, 68 edges): 0-4, 0-5, 0-7, 0-13, 0-14, 0-15, 0-17, 1-3, 1-4, 1-7, 1-8, 1-9, 1-12, 1-14, 1-15, 1-16, 2-5, 2-7, 2-9, 2-14, 3-4, 3-7, 3-8, 3-9, 3-11, 3-15, 3-16, 4-6, 4-7, 4-8, 4-9, 4-14, 4-15, 4-18, 5-6, 5-10, 5-18, 6-7, 6-9, 6-18, 7-9, 7-14, 7-18, 8-10, 8-12, 8-14, 8-16, 8-18, 9-11, 9-12, 9-13, 9-14, 9-16, 9-18, 10-15, 10-18, 11-14, 11-17, 11-18, 12-16, 12-17, 12-18, 13-18, 14-15, 14-17, 14-18, 15-18, 16-18.
- `n = 20` (graph6 `SAu_^tW]oHAAOK_C\MaoPSKa?E_^~oR`s`, 75 edges): 0-4, 0-5, 0-7, 0-13, 0-14, 0-17, 1-3, 1-4, 1-7, 1-8, 1-9, 1-12, 1-14, 1-15, 1-16, 2-5, 2-7, 2-9, 2-14, 3-4, 3-7, 3-8, 3-9, 3-11, 3-15, 3-16, 4-6, 4-7, 4-8, 4-9, 4-14, 4-15, 4-18, 4-19, 5-6, 5-10, 5-18, 6-7, 6-9, 6-18, 7-9, 7-14, 7-18, 7-19, 8-10, 8-12, 8-14, 8-16, 8-18, 8-19, 9-11, 9-12, 9-13, 9-14, 9-16, 9-18, 9-19, 10-15, 10-18, 11-14, 11-17, 11-18, 12-16, 12-17, 12-18, 13-18, 14-15, 14-17, 14-18, 14-19, 15-18, 15-19, 16-18, 16-19, 18-19.
- `n = 21` (graph6 `T??ODSOSOGC?GA?J_DoG]Ac[WU{Dny\R~fml`, 77 edges): 0-7, 0-18, 0-20, 1-9, 1-19, 1-20, 2-7, 2-11, 2-12, 2-20, 3-5, 3-8, 3-9, 3-17, 4-7, 4-16, 4-17, 4-19, 5-10, 5-15, 5-19, 5-20, 6-7, 6-16, 6-18, 6-19, 6-20, 7-9, 7-20, 8-13, 8-14, 8-18, 8-19, 8-20, 9-16, 9-17, 9-18, 10-12, 10-13, 10-14, 10-15, 10-19, 10-20, 11-13, 11-14, 11-15, 11-17, 11-18, 11-20, 12-13, 12-14, 12-15, 12-17, 12-18, 12-20, 13-15, 13-16, 13-18, 13-19, 14-16, 14-17, 14-18, 14-19, 14-20, 15-16, 15-17, 15-18, 15-19, 16-17, 16-18, 16-19, 16-20, 17-18, 17-19, 17-20, 18-19, 19-20.
- `n = 22` (graph6 `U??ODSOSOGC?GA?J_DoG]Ad[WU{Dny\R~fmlC@Hw`, 85 edges): 0-7, 0-18, 0-20, 1-9, 1-19, 1-20, 2-7, 2-11, 2-12, 2-20, 3-5, 3-8, 3-9, 3-17, 3-21, 4-7, 4-16, 4-17, 4-19, 5-10, 5-15, 5-19, 5-20, 6-7, 6-16, 6-18, 6-19, 6-20, 7-9, 7-20, 8-13, 8-14, 8-18, 8-19, 8-20, 9-16, 9-17, 9-18, 10-12, 10-13, 10-14, 10-15, 10-19, 10-20, 11-13, 11-14, 11-15, 11-16, 11-17, 11-18, 11-20, 11-21, 12-13, 12-14, 12-15, 12-17, 12-18, 12-20, 13-15, 13-16, 13-18, 13-19, 14-16, 14-17, 14-18, 14-19, 14-20, 14-21, 15-16, 15-17, 15-18, 15-19, 16-17, 16-18, 16-19, 16-20, 17-18, 17-19, 17-20, 17-21, 18-19, 18-21, 19-20, 19-21, 20-21.
- `n = 23` (graph6 `V??ODSOSOGC?GA?J_DoG]Ad[WU{Dny\V~fmlC@HwaH\?`, 94 edges): 0-7, 0-18, 0-20, 1-9, 1-19, 1-20, 2-7, 2-11, 2-12, 2-20, 3-5, 3-8, 3-9, 3-17, 3-21, 3-22, 4-7, 4-16, 4-17, 4-19, 5-10, 5-15, 5-19, 5-20, 6-7, 6-16, 6-18, 6-19, 6-20, 7-9, 7-20, 7-22, 8-13, 8-14, 8-18, 8-19, 8-20, 9-16, 9-17, 9-18, 10-12, 10-13, 10-14, 10-15, 10-19, 10-20, 11-13, 11-14, 11-15, 11-16, 11-17, 11-18, 11-20, 11-21, 11-22, 12-13, 12-14, 12-15, 12-17, 12-18, 12-19, 12-20, 13-15, 13-16, 13-18, 13-19, 14-16, 14-17, 14-18, 14-19, 14-20, 14-21, 14-22, 15-16, 15-17, 15-18, 15-19, 16-17, 16-18, 16-19, 16-20, 16-22, 17-18, 17-19, 17-20, 17-21, 17-22, 18-19, 18-21, 18-22, 19-20, 19-21, 20-21, 20-22.
- `n = 24` (graph6 `W??ODSOSOGC?GA?J_DoG]Ad[WU{Dny\V~fmnC@HwaH\AGts`, 104 edges): 0-7, 0-18, 0-20, 1-9, 1-19, 1-20, 2-7, 2-11, 2-12, 2-20, 3-5, 3-8, 3-9, 3-17, 3-21, 3-22, 3-23, 4-7, 4-16, 4-17, 4-19, 5-10, 5-15, 5-19, 5-20, 6-7, 6-16, 6-18, 6-19, 6-20, 7-9, 7-20, 7-22, 7-23, 8-13, 8-14, 8-18, 8-19, 8-20, 9-16, 9-17, 9-18, 10-12, 10-13, 10-14, 10-15, 10-19, 10-20, 11-13, 11-14, 11-15, 11-16, 11-17, 11-18, 11-20, 11-21, 11-22, 11-23, 12-13, 12-14, 12-15, 12-17, 12-18, 12-19, 12-20, 12-23, 13-15, 13-16, 13-18, 13-19, 14-16, 14-17, 14-18, 14-19, 14-20, 14-21, 14-22, 14-23, 15-16, 15-17, 15-18, 15-19, 16-17, 16-18, 16-19, 16-20, 16-22, 16-23, 17-18, 17-19, 17-20, 17-21, 17-22, 17-23, 18-19, 18-20, 18-21, 18-22, 18-23, 19-20, 19-21, 20-21, 20-22, 20-23.

They were found by simulated annealing over graphs (edge flips), minimising the number of pairs of
vertices with equal distance multisets towards `V(G)` plus the number of m-resolving proper subsets.
The search found four graphs on 12 vertices, two on 13, one on 14 and one on 15. The graphs on 16 to 19 vertices were found by a GPU version of the same annealer (`mdim-search/gpu/mdim.hip` and, with 5-bit distance counts, `mdim17.hip` for n = 17, `mdim18w.hip` for n = 18 and `mdim19w.hip` for n = 19, in the search directory). The graph on 20 vertices is a one-vertex extension of the one on 19, with one edge of the old graph toggled (`mdim-search/extend.cpp`, which tries every neighbourhood of the new vertex and every single edge toggle; it found three such graphs on 20 vertices and none on 21). Walking from these (delete a vertex, extend again) gave 34 graphs on 20 vertices and 52 on 21; from there, single extensions gave the graphs on 22, 23 and 24 vertices (each an extension of the previous one, with at most one edge toggled; `mdim-search/walk.py`, `chain.py`). Each was re-checked by an
independent Python script that tests all `2^n − 2` proper nonempty subsets.

## The proof

- `MultisetDim/Bridge.lean`: a function `f` with `f s = 0`, a neighbour one step closer for every
  `v ≠ s`, and growth at most one along every edge is the distance from `s`. This turns an explicit
  distance table into Mathlib's `SimpleGraph.dist`, and also gives connectedness.
- `MultisetDim/Counting.lean`: two representations are equal if and only if the numbers of
  landmarks at each distance agree; subsets of `Fin n` as bit lists.
- `MultisetDim/Graph<n>.lean`: the graph and its distance table, checked by `decide`.
- `MultisetDim/Tree.lean`: decision-tree certificates, proved sound once for all `n`. A node
  fixes membership in `W` for the vertices of a bit mask `F` (members: the bits of `S`). A leaf names
  two vertices `u ≠ v` with `D u w = D v w` for every `w` outside `F`, and with equally many members
  of `F ∩ S` at each distance from `u` and from `v`; the vertices outside `F` then add equally to
  both counts, so `u` and `v` get the same representation from every `W` in the node. The only
  other leaf is `F = S = V`, i.e. `W = V`. The check `Tree.check` uses only `Nat` bit operations
  (the distance classes are packed into one number, checked against the table by `decide`).
- `MultisetDim/Tree<n>.lean` (with `Tree<n>Defs` and `Tree<n>Part*`): the certificate for the graph
  on `n` vertices, generated by `gentree.py` (504 leaves for n = 12, up to 34133 for n = 18 and
  22153 for n = 19, 32439 for n = 20 and at most 106454 for n = 21 to 24, instead of `2^n` subsets), checked by `decide +kernel` in subtrees below depth 7
  and glued with `Tree.good_node'`. With `V(G)` m-resolving (`decide`), `mdim G = n`.

## Repository map

- `Challenge.lean`: the definitions and statements. This is the file to audit.
- `Solution.lean`: the same statements, proved.
- `MultisetDim/Defs.lean`: the definitions again, for the proof to import.
- `gen.py`, `gentree.py`: generators of the `Graph<n>` and `Tree<n>*` files.
- `comparator.json`, `formalization.yaml`: Comparator configuration and metadata.

## Build and check

```
lake exe cache get
lake build
scripts/verify-comparator.sh
```

Toolchain: Lean `v4.35.0-rc2`, Mathlib `v4.35.0-rc2`.

## Palomar

This project is prepared for the [Palomar registry](https://palomar-registry.org/); submissions go
through https://submit.palomar-registry.org/.
