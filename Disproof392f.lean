module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Tactic

@[expose] public section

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

/-!
# Disproof of Written on the Wall II, Conjecture 392f

Four nine-vertex blocks are attached to a common vertex. A further vertex
adjacent to the common vertex has two pendant neighbours.

The graph has 2-domination number at least 22, matching number at most 18,
and an edgeless induced graph on the neighbourhood of its degree-two
vertices. The remaining term in the conjectured bound is 3.
-/

open SimpleGraph Finset

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 512

namespace Counterexample392f

abbrev V := Fin 40

/- The graph -/

/-- The forward neighbours within a nine-vertex block. -/
def row : ℕ → List ℕ
  | 0 => [1, 4, 7]
  | 1 => [5, 6]
  | 2 => [6, 8]
  | 3 => [4, 8]
  | 4 => [5]
  | 5 => [7]
  | 6 => [7]
  | _ => []

/-- An orientation of the 55 edges of the counterexample. -/
def arc (x y : V) : Bool :=
  if x.val < 36 then
    if y.val < 36 then
      decide (x.val / 9 = y.val / 9 ∧ y.val % 9 ∈ row (x.val % 9))
    else
      decide (x.val % 9 = 8 ∧ y.val = 36)
  else
    decide ((x.val = 36 ∧ y.val = 37) ∨
      (x.val = 37 ∧ (y.val = 38 ∨ y.val = 39)))

def graph : SimpleGraph V :=
  SimpleGraph.fromRel (fun x y : V => arc x y = true)

instance graphDecidableAdj : DecidableRel graph.Adj := by
  unfold graph
  infer_instance

def B0 : Finset V := {0, 1, 2, 3, 4, 5, 6, 7, 8}
def B1 : Finset V := {9, 10, 11, 12, 13, 14, 15, 16, 17}
def B2 : Finset V := {18, 19, 20, 21, 22, 23, 24, 25, 26}
def B3 : Finset V := {27, 28, 29, 30, 31, 32, 33, 34, 35}
def leaves : Finset V := {38, 39}

/- Connectivity -/

/-- A rank decreasing along a suitable path towards vertex 36. -/
def height (v : V) : ℕ :=
  if v.val = 36 then 0
  else if v.val = 37 then 1
  else if 38 ≤ v.val then 2
  else
    match v.val % 9 with
    | 8 => 1
    | 2 => 2
    | 3 => 2
    | 4 => 3
    | 6 => 3
    | _ => 4

lemma descending :
    ∀ v : V, v ≠ 36 → ∃ w : V, graph.Adj v w ∧ height w < height v := by
  decide +kernel

lemma connected : graph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨36, ?_⟩
  have aux : ∀ n : ℕ, ∀ v : V, height v ≤ n → graph.Reachable 36 v := by
    intro n
    induction n with
    | zero =>
        intro v hv
        by_cases h : v = 36
        · subst v
          exact SimpleGraph.Reachable.refl _
        · obtain ⟨w, _, hw⟩ := descending v h
          omega
    | succ n ih =>
        intro v hv
        by_cases h : v = 36
        · subst v
          exact SimpleGraph.Reachable.refl _
        · obtain ⟨w, hadj, hw⟩ := descending v h
          exact (ih w (by omega)).trans hadj.symm.reachable
  intro v
  exact aux (height v) v le_rfl

/- The lower bound on 2-domination -/

/-- Subsets of a block of size below five which would 2-dominate it
if vertex 36 were also selected. -/
def smallCandidates (B : Finset V) : Finset (Finset V) :=
  B.powerset.filter fun S =>
    S.card < 5 ∧
      ∀ v ∈ B, v ∉ S → 2 ≤ ((insert 36 S).filter (graph.Adj v)).card

lemma noSmall0 : (smallCandidates B0).card = 0 := by
  decide +kernel

lemma noSmall1 : (smallCandidates B1).card = 0 := by
  decide +kernel

lemma noSmall2 : (smallCandidates B2).card = 0 := by
  decide +kernel

lemma noSmall3 : (smallCandidates B3).card = 0 := by
  decide +kernel

lemma closed0 :
    ∀ v ∈ B0, ∀ w : V, graph.Adj v w → w ∈ B0 ∨ w = 36 := by
  decide +kernel

lemma closed1 :
    ∀ v ∈ B1, ∀ w : V, graph.Adj v w → w ∈ B1 ∨ w = 36 := by
  decide +kernel

lemma closed2 :
    ∀ v ∈ B2, ∀ w : V, graph.Adj v w → w ∈ B2 ∨ w = 36 := by
  decide +kernel

lemma closed3 :
    ∀ v ∈ B3, ∀ w : V, graph.Adj v w → w ∈ B3 ∨ w = 36 := by
  decide +kernel

lemma block_lower (B D : Finset V)
    (hclosed : ∀ v ∈ B, ∀ w : V, graph.Adj v w → w ∈ B ∨ w = 36)
    (hsmall : (smallCandidates B).card = 0)
    (hD : graph.IsKDominating 2 D) :
    5 ≤ (D ∩ B).card := by
  by_contra! hlt
  have hmem : D ∩ B ∈ smallCandidates B := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hlt, ?_⟩
    intro v hv hvout
    have hvD : v ∉ D := by
      intro h
      exact hvout (Finset.mem_inter.mpr ⟨h, hv⟩)
    have hsub :
        D.filter (graph.Adj v) ⊆
          (insert 36 (D ∩ B)).filter (graph.Adj v) := by
      intro w hw
      obtain ⟨hwD, hadj⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨?_, hadj⟩
      rcases hclosed v hv w hadj with hwB | hw36
      · exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_inter.mpr ⟨hwD, hwB⟩))
      · exact Finset.mem_insert.mpr (Or.inl hw36)
    exact (hD v hvD).trans (Finset.card_le_card hsub)
  rw [Finset.card_eq_zero.mp hsmall] at hmem
  simp at hmem

lemma leaf_neighbours :
    ∀ v ∈ leaves, (Finset.univ.filter (graph.Adj v)).card < 2 := by
  decide +kernel

lemma leaves_lower (D : Finset V) (hD : graph.IsKDominating 2 D) :
    2 ≤ (D ∩ leaves).card := by
  have hsub : leaves ⊆ D := by
    intro v hv
    by_contra hvD
    have hle :
        (D.filter (graph.Adj v)).card ≤
          (Finset.univ.filter (graph.Adj v)).card := by
      apply Finset.card_le_card
      intro w hw
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
    exact (not_lt_of_ge ((hD v hvD).trans hle)) (leaf_neighbours v hv)
  have heq : D ∩ leaves = leaves := by
    apply Finset.Subset.antisymm
    · exact Finset.inter_subset_right
    · exact Finset.subset_inter hsub (Finset.Subset.refl _)
  rw [heq]
  decide

lemma add_block_lower (D S T : Finset V) (a b : ℕ)
    (hdisj : Disjoint S T)
    (hS : a ≤ (D ∩ S).card)
    (hT : b ≤ (D ∩ T).card) :
    a + b ≤ (D ∩ (S ∪ T)).card := by
  have hd : Disjoint (D ∩ S) (D ∩ T) := by
    rw [Finset.disjoint_left] at hdisj ⊢
    intro v hv hw
    exact hdisj (Finset.mem_inter.mp hv).2 (Finset.mem_inter.mp hw).2
  rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hd]
  exact Nat.add_le_add hS hT

lemma dominating_lower (D : Finset V) (hD : graph.IsKDominating 2 D) :
    22 ≤ D.card := by
  have h0 := block_lower B0 D closed0 noSmall0 hD
  have h1 := block_lower B1 D closed1 noSmall1 hD
  have h2 := block_lower B2 D closed2 noSmall2 hD
  have h3 := block_lower B3 D closed3 noSmall3 hD
  have h01 := add_block_lower D B0 B1 5 5 (by decide +kernel) h0 h1
  have h23 := add_block_lower D B2 B3 5 5 (by decide +kernel) h2 h3
  have hblocks := add_block_lower D (B0 ∪ B1) (B2 ∪ B3) 10 10
    (by decide +kernel) h01 h23
  have hall := add_block_lower D ((B0 ∪ B1) ∪ (B2 ∪ B3)) leaves 20 2
    (by decide +kernel) hblocks (leaves_lower D hD)
  exact hall.trans (Finset.card_le_card Finset.inter_subset_left)

lemma domination_lower : 22 ≤ graph.kDominationNumber 2 := by
  unfold SimpleGraph.kDominationNumber
  apply le_csInf
  · refine ⟨(Finset.univ : Finset V).card, Finset.univ, ?_, rfl⟩
    intro v hv
    exact False.elim (hv (Finset.mem_univ v))
  · rintro n ⟨D, hD, rfl⟩
    exact dominating_lower D hD

/- A finite-edge formulation of the matching upper bound -/

/-- A uniform upper bound for finite sets of pairwise vertex-disjoint edges
bounds the matching number defined using subgraphs and a real supremum. -/
lemma matching_upper {α : Type} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj] (n : ℕ)
    (bound : ∀ E : Finset (Sym2 α),
      (∀ e ∈ E, e ∈ H.edgeSet) →
      (∀ e ∈ E, ∀ f ∈ E, e ≠ f →
        Disjoint e.toFinset f.toFinset) →
      E.card ≤ n) :
    H.matchingNumber ≤ (n : ℝ) := by
  classical
  unfold SimpleGraph.matchingNumber
  apply csSup_le
  · have hb : (⊥ : H.Subgraph).IsMatching := by
      intro v hv
      simp at hv
    exact ⟨_, ⊥, hb, rfl⟩
  · rintro z ⟨M, hM, rfl⟩
    have hedge : ∀ e ∈ M.edgeSet.toFinset, e ∈ H.edgeSet := by
      intro e he
      exact M.edgeSet_subset (Set.mem_toFinset.mp he)
    have hdisj : ∀ e ∈ M.edgeSet.toFinset,
        ∀ f ∈ M.edgeSet.toFinset, e ≠ f →
          Disjoint e.toFinset f.toFinset := by
      intro e he f hf hef
      rw [Set.mem_toFinset] at he hf
      rw [Finset.disjoint_left]
      intro x hxe hxf
      rw [Sym2.mem_toFinset] at hxe hxf
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hxf
      rw [Subgraph.mem_edgeSet] at he hf
      apply hef
      rw [hM.eq_of_adj_left he hf]
    change (M.edgeSet.toFinset.card : ℝ) ≤ (n : ℝ)
    exact Nat.cast_le.mpr (bound M.edgeSet.toFinset hedge hdisj)

/- The matching number of the full graph -/

/-- Edges with both endpoints in a given block. -/
def inside (E : Finset (Sym2 V)) (B : Finset V) : Finset (Sym2 V) :=
  E.filter fun e => e.toFinset ⊆ B

/-- Edges incident to a specified vertex. -/
def incident (E : Finset (Sym2 V)) (v : V) : Finset (Sym2 V) :=
  E.filter fun e => v ∈ e.toFinset

lemma inside_upper (E : Finset (Sym2 V)) (B : Finset V)
    (hB : B.card = 9)
    (hedge : ∀ e ∈ E, e ∈ graph.edgeSet)
    (hdisj : ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
      Disjoint e.toFinset f.toFinset) :
    (inside E B).card ≤ 4 := by
  have hd : ∀ e ∈ inside E B, ∀ f ∈ inside E B, e ≠ f →
      Disjoint e.toFinset f.toFinset := by
    intro e he f hf hef
    exact hdisj e (Finset.mem_filter.mp he).1
      f (Finset.mem_filter.mp hf).1 hef
  have htwo : ∀ e ∈ inside E B, e.toFinset.card = 2 := by
    intro e he
    have heG := hedge e (Finset.mem_filter.mp he).1
    exact Sym2.card_toFinset_of_not_isDiag e
      (graph.not_isDiag_of_mem_edgeSet heG)
  have hsub : (inside E B).biUnion Sym2.toFinset ⊆ B := by
    rw [Finset.biUnion_subset]
    intro e he
    exact (Finset.mem_filter.mp he).2
  have hbound : 2 * (inside E B).card ≤ B.card := by
    calc
      2 * (inside E B).card
          = ∑ e ∈ inside E B, e.toFinset.card := by
              rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul]
              omega
      _ = ((inside E B).biUnion Sym2.toFinset).card :=
        (Finset.card_biUnion hd).symm
      _ ≤ B.card := Finset.card_le_card hsub
  omega

lemma incident_upper (E : Finset (Sym2 V)) (v : V)
    (hdisj : ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
      Disjoint e.toFinset f.toFinset) :
    (incident E v).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro e he f hf
  obtain ⟨heE, hve⟩ := Finset.mem_filter.mp he
  obtain ⟨hfE, hvf⟩ := Finset.mem_filter.mp hf
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj e heE f hfE hne) hve hvf

/-- Every edge is internal to a block or meets one of the two central vertices. -/
lemma edge_location :
    ∀ x y : V, graph.Adj x y →
      (((s(x, y).toFinset ⊆ B0 ∨ s(x, y).toFinset ⊆ B1) ∨
        (s(x, y).toFinset ⊆ B2 ∨ s(x, y).toFinset ⊆ B3)) ∨
        (36 ∈ s(x, y).toFinset ∨ 37 ∈ s(x, y).toFinset)) := by
  decide +kernel

lemma edge_cover (E : Finset (Sym2 V))
    (hedge : ∀ e ∈ E, e ∈ graph.edgeSet) :
    E ⊆ ((inside E B0 ∪ inside E B1) ∪
          (inside E B2 ∪ inside E B3)) ∪
          (incident E 36 ∪ incident E 37) := by
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro he
    have hxy : graph.Adj x y := hedge s(x, y) he
    simp only [Finset.mem_union, inside, incident, Finset.mem_filter, he, true_and]
    exact edge_location x y hxy

lemma union_upper {α : Type} [DecidableEq α]
    {S T : Finset α} {a b : ℕ}
    (hS : S.card ≤ a) (hT : T.card ≤ b) :
    (S ∪ T).card ≤ a + b :=
  (Finset.card_union_le S T).trans (Nat.add_le_add hS hT)

lemma full_matching_upper : graph.matchingNumber ≤ (18 : ℝ) := by
  apply matching_upper graph 18
  intro E hedge hdisj
  have h0 := inside_upper E B0 (by decide) hedge hdisj
  have h1 := inside_upper E B1 (by decide) hedge hdisj
  have h2 := inside_upper E B2 (by decide) hedge hdisj
  have h3 := inside_upper E B3 (by decide) hedge hdisj
  have hc := incident_upper E 36 hdisj
  have hd := incident_upper E 37 hdisj
  have hblocks := union_upper (union_upper h0 h1) (union_upper h2 h3)
  have hall := union_upper hblocks (union_upper hc hd)
  exact (Finset.card_le_card (edge_cover E hedge)).trans hall

/- The degree sets and their neighbourhoods -/

def Ad : Finset V :=
  Finset.univ.filter fun v => graph.degree v = graph.minDegree

def A2 : Finset V :=
  Finset.univ.filter fun v => graph.degree v = 2

def N (S : Finset V) : Finset V :=
  Finset.univ.filter fun v => ∃ u ∈ S, graph.Adj u v

def X : Finset V :=
  Finset.univ.filter fun v => (graph.neighborFinset v ∩ N Ad).card = 1

lemma min_degree : graph.minDegree = 1 := by
  decide +kernel

lemma Ad_eq : Ad = ({38, 39} : Finset V) := by
  unfold Ad
  rw [min_degree]
  decide +kernel

lemma A2_eq :
    A2 = ({2, 3, 11, 12, 20, 21, 29, 30} : Finset V) := by
  decide +kernel

lemma NAd_eq : N Ad = ({37} : Finset V) := by
  rw [Ad_eq]
  decide +kernel

lemma NA2_eq :
    N A2 = ({4, 6, 8, 13, 15, 17, 22, 24, 26, 31, 33, 35} : Finset V) := by
  rw [A2_eq]
  decide +kernel

lemma X_card : X.card = 3 := by
  unfold X
  rw [NAd_eq]
  decide +kernel

lemma no_internal_edges :
    ∀ x ∈ N A2, ∀ y ∈ N A2, ¬ graph.Adj x y := by
  rw [NA2_eq]
  decide +kernel

lemma induced_matching_upper :
    (graph.induce (↑(N A2) : Set V)).matchingNumber ≤ (0 : ℝ) := by
  refine (matching_upper (graph.induce (↑(N A2) : Set V)) 0 ?_).trans
    (by norm_num)
  intro E hedge _
  have hempty : E = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have hxy :
          (graph.induce (↑(N A2) : Set V)).Adj x y :=
        hedge s(x, y) he
      exact no_internal_edges x.val x.property y.val y.property hxy
  rw [hempty]
  simp

end Counterexample392f

open Counterexample392f

open scoped Classical in
theorem WrittenOnTheWallII.GraphConjecture392f.conjecture392f : ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
    G.Connected → 2 < Fintype.card α →
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    let X := Finset.univ.filter fun v => (G.neighborFinset v ∩ N Ad).card = 1
    (G.kDominationNumber 2 : ℝ) ≤
      G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + X.card := by
  intro conjecture
  have h := conjecture (Fin 40) graph connected (by decide)
  change (graph.kDominationNumber 2 : ℝ) ≤
    graph.matchingNumber +
      (graph.induce (↑(N A2) : Set V)).matchingNumber + (X.card : ℝ) at h
  have hdom : (22 : ℝ) ≤ (graph.kDominationNumber 2 : ℝ) := by
    exact_mod_cast domination_lower
  have hmatch := full_matching_upper
  have hind := induced_matching_upper
  rw [X_card] at h
  norm_num at h
  linarith
