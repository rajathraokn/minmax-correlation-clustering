import CorrelationClustering.AstraCramerLoop

namespace CorrelationClustering.Astra.Exec.Bits
open LP Matrix
variable {κ : Type*}

def accumulate (w : ℕ) (u v : κ → Fraction) : List κ → Output
  | [] => ((0,1),0)
  | j::js =>
    let p := times (w+1) (u j) (v j)
    let z := accumulate w u v js
    let a := plus (w+1) p.1 z.1
    (a.1,z.2 + (p.2+a.2))

theorem accumulate_spec {a b w : ℕ} (u v : κ → ℚ) (hu : ∀ j, Width a (u j))
    (hv : ∀ j, Width b (v j)) (is : List κ) (cap : is.length * (a+b+1) ≤ w) :
    let z := accumulate w (fun j => word (u j)) (fun j => word (v j)) is
    let x := (is.map fun j => u j * v j).sum
    z.1 = word x ∧ Width (is.length*(a+b+1)) x ∧
    z.2 ≤ is.length * (scalarFee w + scalarFee w) := by
  induction is with
  | nil => simp [accumulate,word,Width]
  | cons j js ih =>
    rw [List.length_cons,Nat.succ_mul] at cap
    obtain ⟨eq,h,le⟩ := ih (by omega)
    have m := (hu j).mul (hv j)
    have bound := m.mono (by omega : a+b ≤ w)
    have tail := h.mono (by omega : js.length*(a+b+1) ≤ w)
    have x := (hu j).mono (by omega : a ≤ w)
    have y := (hv j).mono (by omega : b ≤ w)
    simp only [accumulate,List.length_cons,Nat.succ_mul js.length,List.map_cons,List.sum_cons,
      eq,(times_spec x y).1,(plus_spec bound tail).1]
    exact ⟨trivial,(m.add h).mono (by omega),Nat.add_le_add le
      (Nat.add_le_add (scalar_cost x y).1 (scalar_cost bound tail).2.2.1)⟩

variable [DecidableEq κ] [Fintype κ] {xs : List κ}

theorem dot_spec (all : ∀ j, j ∈ xs) {a b w : ℕ} (u v : κ → ℚ)
    (hu : ∀ j, Width a (u j)) (hv : ∀ j, Width b (v j))
    (cap : Fintype.card κ * (a+b+1) ≤ w) :
    let z := accumulate w (fun j => word (u j)) (fun j => word (v j)) xs.dedup
    z.1 = word (u ⬝ᵥ v) ∧ Width (Fintype.card κ*(a+b+1)) (u ⬝ᵥ v) ∧
    z.2 ≤ Fintype.card κ * (scalarFee w + scalarFee w) := by
  have eq : xs.dedup.toFinset = Finset.univ := by ext j; simp [all j]
  have len : xs.dedup.length = Fintype.card κ := by
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup xs),eq,Finset.card_univ]
  have h := accumulate_spec (w := w) u v hu hv xs.dedup (by rwa [len])
  simpa only [len,← List.sum_toFinset _ (List.nodup_dedup xs),eq,dotProduct] using h

theorem precision_width (m p M : ℕ) (pos : 1 ≤ M) :
    Width (Cut.radiusBits m p M) (weakPrecision m p M) := by
  let d := 2*pivotDen p M*(pivotGain p M+1)*pivotGain p M^m
  have dn : 0 < d := by
    have a : 0 < pivotDen p M := one_le_pivotDen _ _
    have c : 0 < pivotGain p M := one_le_pivotGain _ _ pos
    unfold d
    positivity
  have le : d ≤ 2^Cut.radiusBits m p M :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos (p*M))).trans (Cut.radius_bits m p M pos)
  refine Width.of_cell (D := d) ⟨1,Nat.one_le_pow _ _ (by decide),?_⟩ dn le
  have eq : weakPrecision m p M = 1/(d:ℚ) := by simp [weakPrecision,d]
  rw [eq,div_mul_cancel₀ _ (by positivity)]
  simp

#print axioms dot_spec
#print axioms precision_width
end CorrelationClustering.Astra.Exec.Bits
