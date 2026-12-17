import Mathlib

namespace CorrelationClustering

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An undirected, loop-free signed simple graph. Unlisted pairs have zero cost. -/
structure SignedGraph (V : Type*) [DecidableEq V] where
  pos : V → Finset V
  neg : V → Finset V
  pos_irrefl : ∀ v, v ∉ pos v
  neg_irrefl : ∀ v, v ∉ neg v
  pos_symm : ∀ u v, u ∈ pos v ↔ v ∈ pos u
  neg_symm : ∀ u v, u ∈ neg v ↔ v ∈ neg u
  signs_disjoint : ∀ v, Disjoint (pos v) (neg v)

namespace SignedGraph

variable (G : SignedGraph V)

def posErr {L : Type*} [DecidableEq L] (f : V → L) (v : V) : Finset V :=
  (G.pos v).filter (fun w => f w ≠ f v)

def negErr {L : Type*} [DecidableEq L] (f : V → L) (v : V) : Finset V :=
  (G.neg v).filter (fun w => f w = f v)

def cost {L : Type*} [DecidableEq L] (f : V → L) (v : V) : ℕ :=
  (G.posErr f v).card + (G.negErr f v).card

def Budget (q : V → V) (B : ℕ) : Prop := ∀ v, G.cost q v ≤ B

def common (u v : V) : Finset V := G.pos u ∩ G.pos v

def corePos (c : V → V) (v k : V) : Finset V :=
  (G.pos v).filter (fun w => c w = k)

def Refines (c q : V → V) : Prop := ∀ ⦃u v⦄, c u = c v → q u = q v

def CoreTerminal (c : V → V) (B : ℕ) : Prop :=
  (∀ u v, c u ≠ c v → (G.common u v).card ≤ 2 * B) ∧
  (∀ v k, c v ≠ k → (G.corePos c v k).card ≤ B)

def selected (c : V → V) (P : Finset V) : Finset V := P.image c

def sameCenters (c : V → V) (P : Finset V) (k : V) : Finset V :=
  P.filter (fun p => c p = k)

def otherCenters (c : V → V) (P : Finset V) (k : V) : Finset V :=
  P.filter (fun p => c p ≠ k)

/-- The combinatorial properties certified by a completed greedy cover. -/
structure CoverCertificate (T : ℕ) (P U : Finset V) : Prop where
  uncovered : ∀ v, v ∈ U ↔ ∀ p ∈ P, v ∉ G.pos p
  small : ∀ v, (G.pos v ∩ U).card ≤ T
  packing : P.card * (T + 1) ≤ Fintype.card V

/-- Left labels denote selected cores; right labels denote individual singletons. -/
abbrev Label (V : Type*) := Sum V V

/-- Exactly the grouping rule, including selected-core priority. -/
structure Assignment (c : V → V) (P U : Finset V) (f : V → Label V) : Prop where
  core : ∀ v, c v ∈ selected c P → f v = Sum.inl (c v)
  attach : ∀ v, c v ∉ selected c P → v ∉ U →
    ∃ p ∈ P, v ∈ G.pos p ∧ f v = Sum.inl (c p)
  singleton : ∀ v, c v ∉ selected c P → v ∈ U → f v = Sum.inr v

def clean (T : ℕ) (f : V → Label V) (v : V) : Label V :=
  if T < (G.negErr f v).card then Sum.inr v else f v

omit [Fintype V] in
theorem budget_pos {q : V → V} {B : ℕ} (h : G.Budget q B) (v : V) :
    (G.posErr q v).card ≤ B := by
  have := h v
  simp only [cost] at this
  omega

omit [Fintype V] in
theorem budget_neg {q : V → V} {B : ℕ} (h : G.Budget q B) (v : V) :
    (G.negErr q v).card ≤ B := by
  have := h v
  simp only [cost] at this
  omega

end SignedGraph
end CorrelationClustering
