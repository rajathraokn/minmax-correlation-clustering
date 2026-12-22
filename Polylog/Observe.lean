import Polylog.SparseSolver

/-! Query an arbitrary affine form on a decoded primal solution.
Unmentioned variables have value zero. Thus it is enough to take
a dot product on the original columns, even for an inactive form. -/
namespace Polylog.Shared.LP
open Finset
variable {V : Type} [DecidableEq V] (L : Rows V)
    (x : ↥(columns L) → ℚ)

theorem read_decoded (v : Var V) : read (decode L x) v =
    if h : v ∈ columns L then x ⟨v,h⟩ else 0 := by
  cases v <;> rfl

theorem decoded_terms (l : List (ℚ × Var V)) :
    (l.map fun a => a.1 * read (decode L x) a.2).sum =
      ∑ v ∈ columns L, coefficient v l * read (decode L x) v := by
  induction l with
  | nil => simp [coefficient]
  | cons a l ih =>
    have step (v) : coefficient v (a::l) = (if a.2 = v then a.1 else 0)+coefficient v l :=
      by simp [coefficient]
    simp only [List.map_cons,List.sum_cons,step,add_mul,sum_add_distrib,ih,ite_mul,zero_mul]
    rw [sum_ite_eq]
    by_cases h : a.2 ∈ columns L <;> simp [h,read_decoded]

theorem decoded_eval (r : Aff V) :
    Aff.eval (decode L x) r =
      r.constant + ∑ v : ↥(columns L), coefficient v.val r.terms * x v := by
  rw [Aff.eval,decoded_terms,← sum_attach,attach_eq_univ]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [read_decoded,dite_eq_left v.property]

end Polylog.Shared.LP

namespace Polylog.Exact.SparseBits
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open Polylog.Exact.Dense
open RationalMatrix

theorem dot_vector {K : Type} [Fintype K] {n : ℕ} (e : Fin n ≃ K) (f g : K → ℚ) :
    RationalArray.dotListsWords (pairBits (vector e f,vector e g)) =
      BinaryRational.encode (∑ j, f j * g j) := by
  have v (h : K → ℚ) : vector e h = rowEncode (fun i => h (e i)) :=
    (rowEncode_eq _).symm
  rw [v,v,dotListsWords_ofFn,← e.sum_comp (fun j => f j * g j)]

variable (p : Instance)
theorem encoded_vector (x : p.K → ℚ) :
    RationalArray.encode ((orderKeys (p.D.dataRows p.m)).map x) = vector p.e x := by
  rw [RationalArray.encode,List.map_map,vector,Instance.series_cols]
  rfl

end Polylog.Exact.SparseBits
