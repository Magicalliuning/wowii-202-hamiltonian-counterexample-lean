# Written on the Wall II Conjecture 202 Disproof

Pure-Mathlib Lean 4 formalization of `WrittenOnTheWallII.GraphConjecture202.conjecture202` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture202.lean).

## Overview

Unconditional pure-Mathlib Lean 4 formalization refuting WOWII Conjecture 202: there exists a 2-connected simple graph on 18 vertices with $\lambda_{\max}(G) = 2 = \kappa(G)$ that has no Hamiltonian path.

## Proof Summary

The 18-vertex counterexample consists of four disjoint triangles $T_1, T_2, T_3, T_4$ linked via six degree-2 bridge vertices $M$. Every vertex has neighborhood independence number at most $2$, and deleting any single vertex leaves the graph connected ($\kappa(G) \ge 2$). In any Hamiltonian path, each triangle $T_j$ contributes at most $2 + e(T_j)$ crossing edges to $M$ by degree parity (where $e(S)$ counts path endpoints in $S$), while $M$ requires $12 - e(M)$ crossing edges, yielding $12 - e(M) \le 8 + \sum_j e(T_j)$, i.e. $4 \le e(V) = 2$, a contradiction.

## Verification

- Toolchain: `leanprover/lean4:v4.35.0`
- Mathlib revision: `56a005855ea17e0b0958f73ec801ae140b0a1679`
- Permitted axioms: `propext`, `Quot.sound`, `Classical.choice`

```bash
lake build
./scripts/verify-comparator.sh
```
