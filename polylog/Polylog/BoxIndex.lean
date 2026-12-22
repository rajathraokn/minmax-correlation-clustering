import Polylog.RealBox
import Mathlib.Data.Fintype.EquivFin

/-! The finite interface of AstraUnitBox on the current toolchain.
Adapted from the earlier local release (Apache 2.0). The row list
already includes the inequalities needed to express equalities. -/
namespace Polylog.Exact.UnitBox

structure Question where
  rows : ℕ
  cols : ℕ
  coeff : Matrix (Fin rows) (Fin cols) ℤ
  rhs : Fin rows → ℤ

def Feasible (q : Question) : Prop :=
  ∃ x : Fin q.cols → ℝ,
    (∀ i, (∑ j, (q.coeff i j : ℝ) * x j) ≤ (q.rhs i : ℝ)) ∧ ∀ j, |x j| ≤ 1

def Small (q : Question) (L : ℕ) :=
  (∀ i j, (q.coeff i j).natAbs ≤ 2^L) ∧ (∀ i, (q.rhs i).natAbs ≤ 2^L)

def sizeCap (m n L : ℕ) :=
  let field := 3*L+6
  let row := 2*(n*(2*field+2))+1+field
  2*n+1 + (2*m+1 + (3 + m*(2*row+2)))

variable {I K : Type} (rs : List I) (ks : List K)

def pack (Q : Faces.Question I K) : Question :=
  ⟨rs.length,ks.length,Q.A.submatrix rs.get ks.get,Q.rhs ∘ rs.get⟩

theorem pack_small (Q : Faces.Question I K) {e : ℕ} (ht : Q.Height (2^e)) :
    Small (pack rs ks Q) e := by
  have lift (z : ℤ) (le : |z| ≤ ((2^e : ℕ) : ℤ)) : z.natAbs ≤ 2^e := by
    exact Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact le)
  exact ⟨fun i j => lift _ (ht.1 (rs.get i) (ks.get j)),fun i => lift _ (ht.2 (rs.get i))⟩

theorem listing [Fintype K] (all : ∀ j, j ∈ ks) (len : ks.length = Fintype.card K) :
    Function.Bijective ks.get :=
  (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨fun j => List.mem_iff_get.mp (all j),by rw [Fintype.card_fin,len]⟩

/-- Only the column list needs to be duplicate free.
The inverse equivalence occurs solely in the proof. -/
theorem pack_iff [Fintype K] (every : ∀ i, i ∈ rs)
    (bij : Function.Bijective ks.get) (Q : Faces.Question I K) :
    Feasible (pack rs ks Q) ↔ Q.RealCube := by
  let e := Equiv.ofBijective ks.get bij
  have eq (x : K → ℝ) (i : I) :
      ∑ j, (Q.A i (ks.get j):ℝ)*x (e j) = ∑ j, (Q.A i j:ℝ)*x j :=
    e.sum_comp (fun j => (Q.A i j:ℝ)*x j)
  change (∃ z : Fin ks.length → ℝ,
    (∀ i : Fin rs.length, (∑ j, (Q.A (rs.get i) (ks.get j):ℝ) * z j) ≤
      (Q.rhs (rs.get i):ℝ)) ∧ ∀ j, |z j| ≤ 1) ↔ _
  constructor
  · rintro ⟨z,h,b⟩
    refine ⟨fun j => z (e.symm j),fun i => ?_,fun j => b _⟩
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp (every i)
    rw [← eq (fun j => z (e.symm j))]
    simpa only [e.symm_apply_apply] using h k
  · rintro ⟨x,h,b⟩
    refine ⟨fun j => x (e j),fun i => ?_,fun j => b _⟩
    rw [eq x]
    exact h _

end Polylog.Exact.UnitBox

namespace Polylog.Shared.LP.Model
open Exact Exact.Faces
variable {V I : Type} [DecidableEq V] [DecidableEq I] (D : Model V I) (m : ℕ)

def queryRows : List (Index (D.Id m) (D.Col m)) :=
  (List.finRange _).map Sum.inl ++
    (([false,true] ×ˢ (D.flags m)).map fun p => Sum.inr (Sum.inl p)) ++
    [Sum.inr (Sum.inr ())]

theorem queryRows_all (i) : i ∈ D.queryRows m := by
  rcases i with r | ⟨b,j⟩ | u
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange r)))
  · apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨(b,j),List.mem_product.mpr ⟨by cases b <;> simp,D.covers m j⟩,rfl⟩
  · exact List.mem_append_right _ (by cases u; simp)

def askRows (r n : ℕ) := r + 2*(r+n) + 1

theorem queryRows_length :
    (D.queryRows m).length = askRows (D.dataRows m).length (Fintype.card (D.Col m)) := by
  simp only [queryRows,List.length_append,List.length_map,List.length_finRange,
    List.length_cons,List.length_nil,askRows]
  rw [List.length_product,D.flags_length]
  rfl

theorem key_length : (orderKeys (D.dataRows m)).length = Fintype.card (D.Col m) := by
  have eq := D.flags_length m
  rw [flags,List.length_append,List.length_map,List.length_map,List.length_finRange] at eq
  exact Nat.add_left_cancel eq

theorem key_bijective : Function.Bijective (orderKeys (D.dataRows m)).get :=
  UnitBox.listing _ (order_all _) (D.key_length m)

def asBox (q : D.Ask m) := UnitBox.pack (D.queryRows m) (orderKeys (D.dataRows m)) q

theorem asBox_iff (q : D.Ask m) : UnitBox.Feasible (D.asBox m q) ↔ q.RealCube :=
  UnitBox.pack_iff _ _ (D.queryRows_all m) (D.key_bijective m) q

end Polylog.Shared.LP.Model
