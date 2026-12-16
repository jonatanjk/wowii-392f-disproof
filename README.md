# Counterexample to Written on the Wall II Conjecture 392f

Graffiti.pc conjecture 392f claims that every connected graph $G$ on $n > 2$ vertices satisfies

$$\gamma_2(G) \le \mu(G) + \mu(G[N(A_2)]) + |\{v : |N(v) \cap N(A)| = 1\}|,$$

where $\gamma_2$ is the 2-domination number, $\mu$ the matching number, $A$ the set of minimum-degree
vertices and $A_2$ the set of degree-two vertices.

This repository proves in Lean 4 that the claim is false. The counterexample has 40 vertices: four
copies of the nine-vertex graph with edges 01, 04, 34, 15, 45, 16, 26, 07, 57, 67, 28, 38, each joined
through vertex 8 to a hub, plus a vertex adjacent to the hub carrying two pendant vertices. Here
$\gamma_2 = 22$, while the right-hand side is $18 + 0 + 3 = 21$.

- `Challenge.lean`: the statement, the negation of `conjecture392f` from
  [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures), with its
  definitions copied verbatim.
- `Disproof392f.lean`: the proof. `Solution.lean` re-exports it for Comparator.

The proof depends only on `propext`, `Classical.choice` and `Quot.sound`.

The counterexample and the Lean proof were produced with AI assistance (gpt-6.3-astra, with Claude
Code running the builds); see `formalization.yaml`.
