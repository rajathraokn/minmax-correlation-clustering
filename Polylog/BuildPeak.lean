import Polylog.BuildClear

namespace Polylog.Exact.Builds
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
variable {X : Type*} {s : X → Word} {k l : X → ℕ} {a : X → ℤ}

theorem maxPair (h : Builds s (fun x => (k x).bits)) (u : Builds s (fun x => (l x).bits)) :
    Builds s (fun x => (max (k x) (l x)).bits) :=
  ((const s []).pack u h).next Maximum.choose_machine (fun _ => Maximum.choose_eq ..)

theorem magnitude (h : Builds s (fun x => BinaryRational.encode (a x:ℚ))) :
    Builds s (fun x => (a x).natAbs.bits) :=
  h.absNum.change (fun _ => by rw [Rat.num_intCast])

variable {K : X → Type} {n : X → ℕ} {e : ∀ x, Fin (n x) ≃ K x}
    {z : ∀ x, K x → ℤ} {b : X → ℤ}

theorem magnitudes (h : Builds s (fun x => vector (e x) (fun j => (z x j:ℚ)))) :
    Builds s (fun x => series (e x) fun j => (z x j).natAbs.bits) := by
  refine Builds.visit (e := e) (f := fun x j => BinaryRational.encode (z x j:ℚ))
    (g := fun x j => (z x j).natAbs.bits) h (const s []) ?_
  exact (right _ _).magnitude

theorem intCoeff (h : Builds s (fun x => intLine (e x) (z x) (b x))) :
    Builds s (fun x => vector (e x) (fun j => (z x j:ℚ))) :=
  Builds.coeff (a := fun x j => (z x j:ℚ)) (b := fun x => (b x:ℚ)) h

theorem intRhs (h : Builds s (fun x => intLine (e x) (z x) (b x))) :
    Builds s (fun x => BinaryRational.encode (b x:ℚ)) :=
  Builds.bound (a := fun x j => (z x j:ℚ)) (b := fun x => (b x:ℚ)) h

variable [∀ x, Fintype (K x)]

theorem rowMax (h : Builds s (fun x => intLine (e x) (z x) (b x))) :
    Builds s (fun x => (max (b x).natAbs (Finset.univ.sup fun j => (z x j).natAbs)).bits) :=
  h.intRhs.magnitude.maxPair h.intCoeff.magnitudes.maximum

end Polylog.Exact.Builds
