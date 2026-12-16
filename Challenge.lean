module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching

@[expose] public section

/-!
# Advertised statement: `WrittenOnTheWallII.GraphConjecture392f.conjecture392f`

Written on the Wall II (Graffiti.pc) Conjecture 392f claims that for every connected graph $G$
on $n > 2$ vertices,
$$\gamma_2(G) \le \mu(G) + \mu(G[N(A_2)]) + |\{v : |N(v) \cap N(A)| = 1\}|,$$
where $\gamma_2$ is the 2-domination number, $\mu$ the matching number, $A$ the set of
minimum-degree vertices and $A_2$ the set of degree-two vertices.

This file states that the claim is false. The proposition under `¬` is the body of
`WrittenOnTheWallII.GraphConjecture392f.conjecture392f` in `google-deepmind/formal-conjectures`
(`FormalConjectures/WrittenOnTheWallII/GraphConjecture392f.lean`), character for character, and
`SimpleGraph.IsKDominating`, `SimpleGraph.kDominationNumber` and `SimpleGraph.matchingNumber`
are reproduced verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/`.
-/

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A set `D` is `k`-dominating for `G` if every vertex outside `D` has at least `k`
neighbours in `D`. -/
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

instance (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) :
    Decidable (G.IsKDominating k D) := by
  unfold IsKDominating; infer_instance

/-- The `k`-domination number of `G`: the minimum size of a `k`-dominating set. -/
noncomputable def kDominationNumber (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsKDominating k D ∧ D.card = n}

open scoped Classical in
/-- `matchingNumber G` is the size of a maximum matching of `G`. -/
noncomputable def matchingNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  let matchings := { M : Subgraph G | M.IsMatching }
  sSup (Set.image (fun M => (M.edgeSet.toFinset.card : ℝ)) matchings)

end SimpleGraph

open SimpleGraph

open scoped Classical in
theorem WrittenOnTheWallII.GraphConjecture392f.conjecture392f : ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
    G.Connected → 2 < Fintype.card α →
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    let X := Finset.univ.filter fun v => (G.neighborFinset v ∩ N Ad).card = 1
    (G.kDominationNumber 2 : ℝ) ≤
      G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + X.card := by
  sorry
