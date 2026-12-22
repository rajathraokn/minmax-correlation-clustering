import Polylog.BuildVector

/-! Clear each rational row by the product of its denominators,
including the right side. This uses the rowwise arithmetic of the
earlier Astra PLensFace port of OpenAI's BinaryClearRow. The product
and multiplication machines are reused directly. -/
namespace Polylog.Exact
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)

def intLine {K : Type} {n : ℕ} (e : Fin n ≃ K) (a : K → ℤ) (b : ℤ) :=
  linear e (fun j => a j) b

namespace Builds
variable {X : Type*} {s : X → Word} {K : X → Type} {n : X → ℕ}
    {e : ∀ x, Fin (n x) ≃ K x} {a : ∀ x, K x → ℚ} {b : X → ℚ}

theorem denominatorList (h : Builds s (fun x => vector (e x) (a x))) :
    Builds s (fun x => series (e x) fun j => (a x j).den.bits) := by
  refine Builds.visit (e := e) (f := fun x j => BinaryRational.encode (a x j))
    (g := fun x j => (a x j).den.bits) h (const s []) ?_
  exact (right _ _).den

variable [∀ x, Fintype (K x)]

theorem scale (h : Builds s (fun x => linear (e x) (a x) (b x))) :
    Builds s (fun x => (Clear.scale (a x) (b x)).bits) :=
  h.bound.den.times h.coeff.denominatorList.prod

theorem clear (h : Builds s (fun x => linear (e x) (a x) (b x))) :
    Builds s (fun x => intLine (e x)
      (fun j => Clear.integer (Clear.scale (a x) (b x)) (a x j))
      (Clear.integer (Clear.scale (a x) (b x)) (b x))) := by
  have d := h.scale.ofNat
  refine ((h.coeff.vector_mul d).pair (h.bound.product d)).change (fun x => ?_)
  have rhs : (b x).den ∣ Clear.scale (a x) (b x) := dvd_mul_right _ _
  have f : (fun i => (Clear.scale (a x) (b x):ℚ) * a x i) =
      fun i => (Clear.integer (Clear.scale (a x) (b x)) (a x i):ℚ) := by
    funext j
    rw [Clear.exact_integer (Clear.divides _ _ _),mul_comm]
  rw [intLine,linear,Clear.exact_integer rhs,f]

end Builds
end Polylog.Exact
