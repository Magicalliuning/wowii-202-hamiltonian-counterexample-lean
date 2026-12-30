module

public import Wowii202HamiltonianCounterexample
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture202

open SimpleGraph

theorem conjecture202 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      Finset.univ.sup (fun v => indepNeighborsCard G v) ≤ G.vertexConnectivity →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  Wowii202HamiltonianCounterexample.main

end WrittenOnTheWallII.GraphConjecture202
