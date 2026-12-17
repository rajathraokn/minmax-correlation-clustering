import CorrelationClustering.AstraTickGrid
import CorrelationClustering.AstraChosenWidth

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {V : Type*}

def widest (d : V → V → ℚ) : List (V × V) → ℕ
  | [] => 0
  | (x,y)::ps => max (digits (d x y)) (widest d ps)

theorem widest_le (d : V → V → ℚ) (ps : List (V × V)) (b : ℕ) :
    widest d ps ≤ b ↔ ∀ p ∈ ps, digits (d p.1 p.2) ≤ b := by
  induction ps with
  | nil => simp [widest]
  | cons p ps ih => cases p; simp [widest,max_le_iff,ih]

def room (xs : List V) (d : V → V → ℚ) (m k Z : ℕ) :=
  max (max (16*(xs.length+1)) (16*(m+1)))
    (max (524288*(k+1)*(Z+1)) (widest d (xs.product xs)))

def reserve (n reads H : ℕ) := H^6+(reads+n*n)*H^4

theorem room_bounds (xs : List V) (d : V → V → ℚ) (m k Z : ℕ) :
    let H := room xs d m k Z
    16*(xs.length+1) ≤ H ∧ 16*(m+1) ≤ H ∧ 16*(k+1) ≤ H ∧
    32768*Z ≤ H ∧ lightZ k Z ≤ H ∧ xs.length+2*Z ≤ H := by
  let H := room xs d m k Z
  have a : max (16*(xs.length+1)) (16*(m+1)) ≤ H := le_max_left _ _
  have b : 524288*(k+1)*(Z+1) ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have c := Nat.le_mul_of_pos_right (524288*(k+1)) (by omega : 0 < Z+1)
  have e := Nat.mul_le_mul_right (Z+1) (show 524288 ≤ 524288*(k+1) by omega)
  have f : lightZ k Z ≤ H := by unfold lightZ; exact le_trans (by gcongr <;> omega) b
  change _ ≤ H ∧ _ ≤ H ∧ _ ≤ H ∧ _ ≤ H ∧ _ ≤ H ∧ _ ≤ H
  omega

theorem room_test {xs : List V} (all : ∀ i, i ∈ xs) (d : V → V → ℚ) (m k Z : ℕ)
    (x y : V) {j : ℤ} {L : ℕ} (hj : j.natAbs ≤ 4*m+1 ∨ j.natAbs ≤ 8*k+1 ∨ j.natAbs ≤ 2)
    (hl : L ≤ 32768*Z ∨ L = lightZ k Z) :
    (test (d x y) j L).2 ≤ (room xs d m k Z)^4 := by
  obtain ⟨_,u,v,w,t,_⟩ := room_bounds xs d m k Z
  have a : widest d (xs.product xs) ≤ room xs d m k Z :=
    (le_max_right _ _).trans (le_max_right _ _)
  exact test_cost (by omega) ((widest_le _ _ _).mp a (x,y) (by simp [all])) (by omega) (by omega)

#print axioms room_bounds
#print axioms room_test
end CorrelationClustering.Astra.Exec.Bits.Radial
