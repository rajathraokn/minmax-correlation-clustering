import CorrelationClustering.AstraRadialRun

namespace CorrelationClustering.Astra.Exec
namespace Bits.Radial

def leRat (x y : ℚ) := cross x y.num y.den

theorem leRat_eq (x y : ℚ) : (leRat x y).1.1 = decide (x ≤ y) := by
  simp only [leRat,(cross_spec x y.num y.den y.den_pos).1,Rat.num_div_den]

theorem leRat_cost {x y : ℚ} {H : ℕ} (big : 16 ≤ H)
    (a : digits x ≤ H) (b : digits y ≤ H) : (leRat x y).2 ≤ H^4 := by
  have le : span x y.num y.den ≤ H := max_le a b
  apply (cross_spec x y.num y.den y.den_pos).2.trans
  apply le_trans (b := cmpFee H)
  · unfold cmpFee mulFee
    gcongr
  have h := Nat.mul_le_mul_right (H^2) big
  have k := Nat.mul_le_mul_right (H^3) big
  unfold cmpFee mulFee
  nlinarith

theorem room_compare {V : Type*} {xs : List V} (all : ∀ i, i ∈ xs) (d : V → V → ℚ)
    (m k Z : ℕ) (x y u v : V) :
    (leRat (d x y) (d u v)).2 ≤ (room xs d m k Z)^4 := by
  have b := (room_bounds xs d m k Z).1
  have a : widest d (xs.product xs) ≤ room xs d m k Z :=
    (le_max_right _ _).trans (le_max_right _ _)
  have f := (widest_le _ _ _).mp a
  exact leRat_cost (by omega) (f (x,y) (by simp [all])) (f (u,v) (by simp [all]))

#print axioms room_compare
end Bits.Radial

variable {V : Type*} [DecidableEq V]

def binaryTree (xs : List V) (d : V → V → ℚ) (qs : List V) :=
  let ps := qs.product qs
  let sorted := sortCount (fun a b : V × V => (Bits.Radial.leRat (d a.1 a.2) (d b.1 b.2)).1.1)
    ps.length ps
  let out := sweep xs sorted.1 ∅ id
  (out.1,sorted.2 + out.2)

theorem binaryTree_eq (xs : List V) (d : V → V → ℚ) (qs : List V) :
    binaryTree xs d qs = fastTree xs d qs := by
  simp only [binaryTree,fastTree,Bits.Radial.leRat_eq]

#print axioms binaryTree_eq
end CorrelationClustering.Astra.Exec
