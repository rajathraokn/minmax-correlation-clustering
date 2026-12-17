import CorrelationClustering.AstraUniqueScan
import CorrelationClustering.AstraListMask

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face
variable {κ ι : Type*} [DecidableEq κ]

/-- At most one coefficient and center lookup per summand and one RHS per
visited row. Cache the selected normal before inspecting its coordinates. -/
def scanLoads (l m : ℕ) := m*(2*l+1)+l

def scanCuts (cmp : κ → κ → Bool × ℕ) (ks js : List κ) (m : ℕ)
    (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (is : List ι) (δ t : ℚ) :
    ℕ → ℕ → Cut.State κ → ((Option (Cut.Vec κ) × ℕ) × ℕ) × ℕ
  | 0, _, _ => (((none,0),0),0)
  | k+1, i, S =>
    let w := widths m js.length M i
    let ans := scanTest js A b is w.1 δ S.c
    match ans.1 with
    | none => (((some S.c,0),ans.2),w.2)
    | some a =>
      let v := (Elim.store ks (0 : ℚ) a).1
      if scanZero M v js then (((none,0),ans.2),w.2) else
        let z := scanMove cmp ks js w.1 t S v
        let next := scanCuts cmp ks js m A b M is δ t k (i+1) z.1.1.1
        (((next.1.1.1,z.1.1.2+next.1.1.2),next.1.2+(ans.2+z.1.2)),next.2+(w.2+z.2))

variable [Fintype κ] [Fintype ι]

theorem scanCuts_eq {ks : List κ} (all : ∀ j, j ∈ ks) (cmp : κ → κ → Bool × ℕ)
    (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (is : List ι) (δ t : ℚ)
    (k i : ℕ) (S : Cut.State κ) (small : ∀ l j, |A l j| ≤ M) :
    scanCuts cmp ks ks.dedup (Fintype.card ι) A b M is δ t k i S =
      liveCuts cmp ks A b M is δ t k i S := by
  induction k generalizing i S with
  | zero => rfl
  | succ k ih =>
    rw [scanCuts,liveCuts,unique_card all,scanTest_eq]
    let w := (widths (Fintype.card ι) (Fintype.card κ) M i).1
    cases hit : (liveTest ks A b is w δ S.c).1 with
    | none => rfl
    | some a =>
      have bound : ∀ j, Width M (a j) := by
        unfold liveTest at hit
        obtain ⟨l,_,rfl⟩ := Option.map_eq_some_iff.mp hit
        exact fun j => Width.int (small l j)
      have cover : ∀ j, j ∈ ks.dedup := fun j => List.mem_dedup.mpr (all j)
      have zero := scanZero_spec a ks.dedup cover bound
      simp only [Elim.store_eq all,zero,scanMove_eq,ih]

#print axioms scanCuts_eq
end CorrelationClustering.Astra.Exec.Bits
