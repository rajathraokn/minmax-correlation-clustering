import CorrelationClustering.AstraJobs
import CorrelationClustering.AstraFastTree

namespace CorrelationClustering.Astra.Exec
variable {V : Type*} [DecidableEq V] {vs : List V}

/-- Tabulate pair distances once per internal node. -/
def matrix (xs : List V) (d : V → V → ℚ) :=
  let tab := memo (xs.product xs) (fun p => d p.1 p.2) (fun _ => 0)
  fun a b => tab (a,b)

theorem matrix_eq (all : ∀ x, x ∈ vs) (d : V → V → ℚ) : matrix vs d = d := by
  unfold matrix
  rw [memo_eq (xs := vs.product vs) (by simp [all])]

abbrev Heavy (V : Type*) := Finset V → List V → Result V × ℕ

def branch (xs : List V) (H Q : Finset V) (heavy : Heavy V) : Result V × ℕ :=
  if 1 < Q.card then heavy H (enumerate xs Q) else ((rep xs (fun _ => ()),0),0)

def HeavySpec (n C : ℕ) (heavy : Heavy V) (g : Finset V → List V → V → V) :=
  ∀ S qs, 1 < qs.toFinset.card → qs.length ≤ n →
    (heavy S qs).1.1 = g S qs ∧ (heavy S qs).1.2 ≤ C ∧ (heavy S qs).2 ≤ treeCap n

theorem branch_spec (all : ∀ x, x ∈ vs) (H Q : Finset V) (C : ℕ)
    (heavy : Heavy V) (g : Finset V → List V → V → V) (h : HeavySpec vs.length C heavy g) :
    (branch vs H Q heavy).1.1 =
      (if 1 < Q.card then g H (enumerate vs Q) else rep vs (fun _ => ())) ∧
    (branch vs H Q heavy).1.2 ≤ C ∧ (branch vs H Q heavy).2 ≤ treeCap vs.length := by
  unfold branch
  split
  next many => exact h H _ (by rwa [enum_eq all]) (List.length_filter_le _ _)
  exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩

def dataCap (n k : ℕ) :=
  jobsCap n k + n^2 + treeCap n + n^2 + (n^2+n^2)

/-- The local counter separates the heavy child's own recursive work
from sorting the parent pairs and building its tree. -/
def layer (xs : List V) (d : V → V → ℚ) (S : Finset V) (D μ R t : ℚ) (k M : ℕ)
    (light : Finset V → Result V) (heavy : Heavy V) (fee : ℕ → ℕ) : Result V :=
  let prepared := grids xs d S D μ R t k M
  let out := prepared.1.1
  let U := out.2
  let ps := prepared.1.2
  let tab := runJobs xs U ps light
  let H := U.filter (fun v => tab.1 v = blank ps)
  let pack := packCount (fun a b => decide (d a b ≤ 2*R)) (enumerate xs H)
  let b := branch xs H pack.1 heavy
  let f := labelTable xs (splitKey tab.1 (blank ps) b.1.1)
  let joined := joinTable xs d S U μ out.1 f.1
  let work := tab.2.2 + pack.2 + b.2 + f.2 + joined.2
  (joined.1, fee (prepared.2+work) + tab.2.1 + b.1.2)

theorem layer_spec (all : ∀ x, x ∈ vs) (nd : vs.Nodup)
    (d : V → V → ℚ) (S : Finset V) (D μ R t : ℚ) (k M : ℕ)
    (light : Finset V → Result V) (heavy : Heavy V) (fee : ℕ → ℕ) (C A : ℕ)
    (f : Finset V → V → V) (g : Finset V → List V → V → V)
    (hl : ∀ P, (light P).1 = f P ∧ (light P).2 ≤ C)
    (hh : HeavySpec vs.length C heavy g)
    (paid : ∀ z ≤ gridCap vs.length k ⌊D / (32*μ)⌋₊ + dataCap vs.length k, fee z ≤ A) :
    (layer vs d S D μ R t k M light heavy fee).1 = assemble vs d S D μ R t k M f g ∧
    (layer vs d S D μ R t k M light heavy fee).2 ≤ A + vs.length * C + C := by
  let U := (Grid.outer d (enumerate vs S) k D μ).2
  let ps := passes vs d U R t k M
  let H := U.filter (fun v => codes U f ps v = blank ps)
  let near := fun a b => decide (d a b ≤ 2*R)
  let Q := roots near (enumerate vs H)
  obtain ⟨prepared,grid⟩ := grids_spec all d S D μ R t k M
  obtain ⟨same,total,jobs⟩ := runJobs_spec all nd U d R t k M C light f hl
  obtain ⟨pack,_,bound⟩ := packCount_spec near (enumerate vs H)
  have size := bound.trans (Nat.pow_le_pow_left (List.length_filter_le _ _) 2)
  obtain ⟨eq,recCost,tree⟩ := branch_spec all H Q C heavy g hh
  dsimp only [U] at same
  dsimp only [near,H,ps,U] at pack
  dsimp only [Q,near,H,ps,U] at eq
  simp only [layer,prepared,same,pack,eq]
  constructor
  · simp only [fun key => (labelTable_spec all key).1,
      fun T p f => (joinTable_spec all d S T μ p f).1]
    rfl
  · apply Nat.add_le_add _ recCost
    apply Nat.add_le_add _ total
    apply paid
    exact Nat.add_le_add grid (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add jobs size) tree) (labelTable_spec all _).2)
      (joinTable_spec all d S U μ _ _).2)

#print axioms matrix_eq
#print axioms branch_spec
#print axioms layer_spec
end CorrelationClustering.Astra.Exec
