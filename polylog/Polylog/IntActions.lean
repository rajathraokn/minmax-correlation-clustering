import Polylog.BuildPeak

namespace Polylog.Exact
open OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)

def signed (flip : Bool) (z : ℤ) := if flip then -z else z

namespace Builds
variable {X : Type*} {s : X → Word} {K : X → Type} {n : X → ℕ}
    {e : ∀ x, Fin (n x) ≃ K x} {a : ∀ x, K x → ℤ} {b : X → ℤ} {u : X → ℕ}

theorem intVector_mul (h : Builds s (fun x => vector (e x) fun j => (a x j:ℚ)))
    (k : Builds s (fun x => (u x).bits)) :
    Builds s (fun x => vector (e x) fun j => (((u x:ℤ)*a x j:ℤ):ℚ)) := by
  refine (h.vector_mul k.ofNat).change (fun x => ?_)
  simp only [Int.cast_mul,Int.cast_natCast]

theorem rescale (h : Builds s (fun x => intLine (e x) (a x) (b x)))
    (k : Builds s (fun x => (u x).bits)) :
    Builds s (fun x => intLine (e x) (fun j => (u x:ℤ)*a x j) (b x)) :=
  (h.intCoeff.intVector_mul k).pair h.intRhs

theorem flip (h : Builds s (fun x => intLine (e x) (a x) (b x))) (t : Bool) :
    Builds s (fun x => intLine (e x) (fun j => signed t (a x j)) (signed t (b x))) := by
  cases t with
  | false => exact h
  | true =>
    refine (h.intCoeff.vector_neg.pair h.intRhs.negative).change (fun x => ?_)
    simp only [signed,ite_true,intLine,linear,Int.cast_neg]

theorem off (h : Builds s (fun x => intLine (e x) (a x) (b x))) :
    Builds s (fun x => intLine (e x) (fun _ => 0) 0) := by
  refine (h.intCoeff.vector_zeros.pair (const s (BinaryRational.encode 0))).change (fun x => ?_)
  simp only [intLine,linear,Int.cast_zero]

end Builds
end Polylog.Exact
