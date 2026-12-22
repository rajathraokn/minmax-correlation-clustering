import Polylog.BitCount

/-! Entrywise arithmetic on rows with an arbitrary finite enumeration.
The reductions over dependent families are uniform over all dimensions. -/
namespace Polylog.Exact
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)

def vector {K : Type} {n : ℕ} (e : Fin n ≃ K) (f : K → ℚ) :=
  series e (fun j => BinaryRational.encode (f j))

def linear {K : Type} {n : ℕ} (e : Fin n ≃ K) (f : K → ℚ) (b : ℚ) :=
  pairBits (vector e f,BinaryRational.encode b)

namespace Builds
variable {X : Type*} {s : X → Word} {K : X → Type} {n : X → ℕ}
    {e : ∀ x, Fin (n x) ≃ K x} {a : ∀ x, K x → ℚ} {b : X → ℚ}

theorem coeff (h : Builds s (fun x => linear (e x) (a x) (b x))) :
    Builds s (fun x => vector (e x) (a x)) :=
  h.next extractPrefix_computes (fun _ => extractPrefix_pairBits ..)

theorem bound (h : Builds s (fun x => linear (e x) (a x) (b x))) :
    Builds s (fun x => BinaryRational.encode (b x)) :=
  h.next discardPrefix_computes (fun _ => discardPrefix_pairBits ..)

theorem vector_mul (h : Builds s (fun x => vector (e x) (a x)))
    (r : Builds s (fun x => BinaryRational.encode (b x))) :
    Builds s (fun x => vector (e x) fun i => b x * a x i) := by
  refine Builds.visit (e := e) (f := fun x j => BinaryRational.encode (a x j))
    (g := fun x j => BinaryRational.encode (b x * a x j)) h r ?_
  exact (left _ _).product (right _ _)

theorem vector_neg (h : Builds s (fun x => vector (e x) (a x))) :
    Builds s (fun x => vector (e x) fun i => -a x i) := by
  refine Builds.visit (e := e) (f := fun x j => BinaryRational.encode (a x j))
    (g := fun x j => BinaryRational.encode (-a x j)) h (const s []) ?_
  exact (right _ _).negative

theorem vector_zeros (h : Builds s (fun x => vector (e x) (a x))) :
    Builds s (fun x => vector (e x) fun _ => 0) := by
  refine Builds.visit (e := e) (f := fun x j => BinaryRational.encode (a x j))
    (g := fun _ _ => BinaryRational.encode 0) h (const s []) ?_
  exact const _ _

theorem get (h : Builds s (fun x => vector (e x) (a x))) {j : ∀ x, K x}
    (i : Builds s (fun x => (address (e x) (j x)).bits)) :
    Builds s (fun x => BinaryRational.encode (a x (j x))) :=
  Builds.lookup (e := e) (f := fun x k => BinaryRational.encode (a x k)) h i

theorem positions (h : Builds s (fun x => vector (e x) (a x))) :
    Builds s (fun x => series (e x) fun j => (address (e x) j).bits) :=
  Builds.indices (e := e) (f := fun x k => BinaryRational.encode (a x k)) h

end Builds
end Polylog.Exact
