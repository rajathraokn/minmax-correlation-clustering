import Polylog.BeamState
import Polylog.BirdInputs
import Polylog.Last

/-! The recovered vector has short coordinates for *every* set of
flagged equations. No rank or feasibility premise is needed. Integer
division in the decoder uses Lean's total rational division. -/
namespace Polylog.Exact
open OAI.MetricKMedianRecovery.RationalHeight

abbrev NumBits (k : ℕ) (x : ℚ) := OAI.MetricKMedianRecovery.RationalHeight.Height x k

theorem fits_int {x : ℤ} {b : ℕ} (h : |x| ≤ ((2^b:ℕ):ℤ)) : NumBits b (x:ℚ) := by
  have t : x.natAbs ≤ 2^b := Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact h)
  have a := natCast _ _ t
  rcases le_total 0 x with pos|neg
  · have eq : (x.natAbs:ℚ) = (x:ℚ) := by
      rw [← Int.cast_natCast,Int.natAbs_of_nonneg pos]
    rw [← eq]
    exact a
  · have eq : -((x.natAbs:ℕ):ℚ) = (x:ℚ) := by
      exact_mod_cast (show -((x.natAbs:ℕ):ℤ) = x by omega)
    rw [← eq]
    exact a.neg

namespace Gram
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
    (T : Matrix I K ℤ) (c : I → ℤ)

theorem fits_recover {e : ℕ} (a : ∀ i j, |T i j| ≤ ((2^e:ℕ):ℤ))
    (b : ∀ i, |c i| ≤ ((2^e:ℕ):ℤ)) (j : K) :
    let k := detBits (Fintype.card I) (Fintype.card K) e
    NumBits (k+k) (recover T c j) := by
  obtain ⟨den,num⟩ := bounds T c a b
  have lim := limit_le (Fintype.card I) (Fintype.card K) e (M := 2^e) le_rfl
  have cast := (Int.ofNat_le.mpr lim)
  exact (fits_int ((num j).trans cast)).div (fits_int (den.trans cast))

end Gram
end Polylog.Exact

namespace Polylog.Shared.LP.Model
open Exact
variable {V I : Type} [DecidableEq V] [DecidableEq I] (D : Model V I) (m : ℕ)

def resultBits (r n h : ℕ) :=
  let t := Gram.detBits (r+n) n (Clear.digits n h)
  t+t

theorem more_bits {r n h R N H : ℕ} (rle : r ≤ R) (nle : n ≤ N) (hle : h ≤ H) :
    resultBits r n h ≤ resultBits R N H := by
  unfold resultBits Gram.detBits Clear.digits
  dsimp only
  gcongr

theorem bird_bits {h : ℕ} (ht : D.DenseHeight m h)
    (s : Finset (D.Id m ⊕ D.Col m)) (v : D.Col m) :
    NumBits (resultBits (D.dataRows m).length (Fintype.card (D.Col m)) h)
      (D.recoverByBird m s v) := by
  have sz := D.integral_size m ht
  have a := Gram.fits_recover _ _ (sz.matrix s) (sz.target s) v
  rw [Fintype.card_sum,Fintype.card_fin] at a
  rw [recoverByBird_eq]
  exact a

end Polylog.Shared.LP.Model
