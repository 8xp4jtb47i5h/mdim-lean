"""Emit MultisetDim/Graph<n>.lean: the graph, its distance table and the basic facts. usage: gen.py G6"""
import sys
from collections import deque
G6 = sys.argv[1]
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
rows = [sum(1 << j for j in range(n) if A[i][j]) for i in range(n)]
edges = [(i, j) for i in range(n) for j in range(i+1, n) if A[i][j]]
out = f'''module

public import MultisetDim.Bridge

@[expose] public section

/-!
# The graph `{G6}` on {n} vertices

Edges: {", ".join(f"{i}-{j}" for i, j in edges)}.
-/

namespace MultisetDim.Graph{n}

/-- Adjacency rows as bit masks. -/
def rows : List ℕ := {rows}

def adjB (i j : Fin {n}) : Bool := (rows.getD i.val 0).testBit j.val

theorem adjB_symm : ∀ i j : Fin {n}, adjB i j = adjB j i := by decide

theorem adjB_irrefl : ∀ i : Fin {n}, adjB i i = false := by decide

/-- The graph. -/
def G : SimpleGraph (Fin {n}) where
  Adj i j := adjB i j = true
  symm := ⟨fun i j (h : adjB i j = true) => (adjB_symm j i).trans h⟩
  loopless := ⟨fun i (h : adjB i i = true) => by rw [adjB_irrefl] at h; exact Bool.false_ne_true h⟩

theorem G_adj (i j : Fin {n}) : G.Adj i j ↔ adjB i j = true := Iff.rfl

instance : DecidableRel G.Adj := fun i j => decidable_of_iff _ (G_adj i j).symm

/-- The distance table, computed by breadth-first search outside Lean. -/
def distTable : List (List ℕ) := {D}

def D (u v : Fin {n}) : ℕ := (distTable.getD u.val []).getD v.val 0

theorem D_self : ∀ s : Fin {n}, D s s = 0 := by decide

theorem D_step : ∀ s v : Fin {n}, v ≠ s → ∃ w, G.Adj v w ∧ D s w + 1 = D s v := by decide

theorem D_lip : ∀ s u w : Fin {n}, G.Adj u w → D s w ≤ D s u + 1 := by decide

theorem D_le : ∀ u v : Fin {n}, D u v ≤ {max(max(r) for r in D)} := by decide

theorem dist_eq (s v : Fin {n}) : G.dist s v = D s v :=
  (dist_eq_of_potential s (D s) (D_self s) (D_step s) (D_lip s) v).2

theorem connected : G.Connected := by
  have : Nonempty (Fin {n}) := ⟨0⟩
  exact ⟨fun u v => (dist_eq_of_potential u (D u) (D_self u) (D_step u) (D_lip u) v).1⟩

end MultisetDim.Graph{n}
'''
open(f"MultisetDim/Graph{n}.lean", "w").write(out)
