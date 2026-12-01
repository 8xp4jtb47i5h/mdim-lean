"""Emit a decision-tree certificate that no proper subset of V(G) is m-resolving, and mdim G = n.
usage: gentree.py G6 diam [cut] [parts]
Writes MultisetDim/Tree<n>Part<p>.lean (subtrees below depth `cut`, each with its kernel check) and
MultisetDim/Tree<n>.lean (the glue above depth `cut` and `mdim_eq`). See MultisetDim/Tree.lean."""
import sys
from collections import deque
G6 = sys.argv[1]; diam = int(sys.argv[2])
cut = int(sys.argv[3]) if len(sys.argv) > 3 else 7
parts = int(sys.argv[4]) if len(sys.argv) > 4 else 1
m = diam + 1
def g6(s):
    n = ord(s[0]) - 63; bits = []
    for ch in s[1:]:
        x = ord(ch) - 63; bits += [(x >> (5 - i)) & 1 for i in range(6)]
    A = [[0]*n for _ in range(n)]; k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]: A[i][j] = A[j][i] = 1
            k += 1
    return n, A
n, A = g6(G6)
D = []
for s in range(n):
    d = [-1]*n; d[s] = 0; q = deque([s])
    while q:
        u = q.popleft()
        for v in range(n):
            if A[u][v] and d[v] < 0: d[v] = d[u] + 1; q.append(v)
    D.append(d)
assert max(max(r) for r in D) == diam
ALL = (1 << n) - 1
pairs = []
for u in range(n):
    for v in range(u + 1, n):
        B = sum(1 << w for w in range(n) if D[u][w] != D[v][w])
        pairs.append((bin(B).count('1'), B, u, v))
pairs.sort()
def agree(u, v, F, S):
    cu = [0]*m; cv = [0]*m
    for w in range(n):
        if F >> w & 1 and S >> w & 1: cu[D[u][w]] += 1; cv[D[v][w]] += 1
    return cu == cv
# tree: ('top',) | ('leaf',u,v) | ('node',i,t0,t1)
def build(F, S):
    if F == ALL and S == ALL: return ('top',)
    for (_, B, u, v) in pairs:
        if B & ~F == 0 and agree(u, v, F, S): return ('leaf', u, v, F, S)
    score = [0.0]*n
    for (_, B, u, v) in pairs:
        rem = B & ~F; r = bin(rem).count('1')
        if r == 0: continue
        for w in range(n):
            if rem >> w & 1: score[w] += 1.0 / (4 ** r)
    i = max((w for w in range(n) if not F >> w & 1), key=lambda w: score[w])
    return ('node', i, build(F | 1 << i, S), build(F | 1 << i, S | 1 << i))
tree = build(0, 0)
def leaves(t): return 1 if t[0] != 'node' else leaves(t[2]) + leaves(t[3])
print(f"n={n} leaves={leaves(tree)}", file=sys.stderr)
def term(t):
    if t[0] == 'top': return ".top"
    if t[0] == 'leaf': return f"(.leaf {t[1]} {t[2]} {t[3]} {t[4]})"
    return f"(.node {t[1]} {term(t[2])} {term(t[3])})"
subs = []   # (path, F, S, subtree)
glue = []   # (path, F, S, i)
def walk(t, path, F, S):
    if t[0] != 'node' or len(path) == cut:
        subs.append((path, F, S, t)); return
    i = t[1]; F2 = F | 1 << i
    walk(t[2], path + "0", F2, S); walk(t[3], path + "1", F2, S | 1 << i)
    glue.append((path, F, S, i))
walk(tree, "", 0, 0)
packed = sum(sum(1 << w for w in range(n) if D[u][w] == d) << ((u * m + d) * n) for u in range(n) for d in range(m))
open(f"MultisetDim/Tree{n}Defs.lean", "w").write(f"""module

public import MultisetDim.Graph{n}
public import MultisetDim.Tree

@[expose] public section

/-! # Distance masks for the decision-tree certificate of the graph on {n} vertices -/

namespace MultisetDim.Graph{n}

theorem D_lt (x y : Fin {n}) : D x y < {m} := by have := D_le x y; omega

/-- Bits `(u * {m} + d) * {n}` to `(u * {m} + d) * {n} + {n-1}` of `masks` are the set of `w` with `D u w = d`. -/
def masks : ℕ := {packed}

theorem masks_spec : ∀ u w : Fin {n}, ∀ d, d < {m} → (Tree.mk (n := {n}) {m} masks u d).testBit w = decide (D u w = d) := by
  decide +kernel

end MultisetDim.Graph{n}
""")
per = -(-len(subs) // parts)
for p in range(parts):
    body = [f"""module

public import MultisetDim.Tree{n}Defs

@[expose] public section

/-! # Subtrees {p*per} to {min(len(subs), (p+1)*per) - 1} of the decision-tree certificate for the graph on {n} vertices -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace MultisetDim.Graph{n}
"""]
    for (path, F, S, t) in subs[p*per:(p+1)*per]:
        body.append(f"def t_{path or 'root'} : Tree.T := {term(t)}\n")
        body.append(f"theorem g_{path or 'root'} : Tree.Good D {F} {S} :=\n  Tree.good_of_check D {m} masks D_lt masks_spec t_{path or 'root'} _ _ (by decide +kernel)\n")
    body.append(f"end MultisetDim.Graph{n}\n")
    open(f"MultisetDim/Tree{n}Part{p}.lean", "w").write("\n".join(body))
imports = "\n".join(f"public import MultisetDim.Tree{n}Part{p}" for p in range(parts))
out = [f"""module

{imports}
public import MultisetDim.Counting

@[expose] public section

/-!
# No proper subset of `V(G)` is m-resolving, so `mdim G = {n}`

The decision-tree certificate (`MultisetDim.Tree`): the subtrees below depth {cut} are checked in
`Tree{n}Part*`; here they are glued with `Tree.good_node`.
-/

set_option linter.unusedSectionVars false

namespace MultisetDim.Graph{n}
"""]
for (path, F, S, i) in glue:   # children before parents
    out.append(f"theorem g_{path or 'root'} : Tree.Good D {F} {S} :=\n  Tree.good_node' D {F} {S} {i} {F | 1 << i} {S | 1 << i} (by decide) (by decide) (by decide) (by decide) g_{path}0 g_{path}1\n")
out.append(f'''theorem dist_lt (x y : Fin {n}) : G.dist x y < {m} := by
  rw [dist_eq]; exact D_lt x y

theorem not_isMResolving (W : Finset (Fin {n})) (hW : W ≠ Finset.univ) : ¬ IsMResolving G W := by
  obtain ⟨u, v, huv, h⟩ := g_root W (fun w hw => by simp at hw) hW
  exact not_isMResolving_of_counts G W u v huv {m} dist_lt (fun d _ => by simpa only [dist_eq] using h d)

theorem univ_counts : ∀ u v : Fin {n}, u ≠ v → ∃ d, d < {m} ∧
    ((Finset.univ : Finset (Fin {n})).filter (fun w => D u w = d)).card ≠
    ((Finset.univ : Finset (Fin {n})).filter (fun w => D v w = d)).card := by
  decide +kernel

theorem isMResolving_univ : IsMResolving G Finset.univ := by
  apply isMResolving_of_counts
  intro u v huv
  obtain ⟨d, -, hd⟩ := univ_counts u v huv
  exact ⟨d, by simpa only [dist_eq] using hd⟩

theorem mdim_eq : mdim G = {n} := by
  apply le_antisymm
  · calc mdim G ≤ ((Finset.univ : Finset (Fin {n})).card : ℕ∞) :=
          iInf₂_le (f := fun (W : Finset (Fin {n})) (_ : IsMResolving G W) => (W.card : ℕ∞))
            Finset.univ isMResolving_univ
      _ = {n} := by simp
  · refine le_iInf₂ (fun W hW => ?_)
    by_cases h : W = Finset.univ
    · subst h; simp
    · exact absurd hW (not_isMResolving W h)

end MultisetDim.Graph{n}
''')
open(f"MultisetDim/Tree{n}.lean", "w").write("\n".join(out))
