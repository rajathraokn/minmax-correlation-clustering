import Polylog.UnitSeries

namespace Polylog.Exact
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)

namespace Builds
variable {X : Type*} {s : X → Word} {K : X → Type} {n : X → ℕ}
    {e : ∀ x, Fin (n x) ≃ K x} {f : ∀ x, K x → Word} {b : X → ℕ}

theorem attach (h : Builds s (fun x => series (e x) (f x)))
    (shift : Builds s (fun x => (b x).bits)) :
    Builds s (fun x => series (e x) (fun j => pairBits
      ((b x + address (e x) j).bits,f x j))) := by
  refine h.indices.visit (shift.pair h) ?_
  let ctx := fun p : Sigma K => pairBits ((b p.1).bits,series (e p.1) (f p.1))
  let index := fun p : Sigma K => (address (e p.1) p.2).bits
  have i := right ctx index
  have t := left ctx index
  have l := Builds.fst (a := fun p : Sigma K => (b p.1).bits) (b := fun p : Sigma K => series (e p.1) (f p.1)) t
  have r := Builds.snd (a := fun p : Sigma K => (b p.1).bits) (b := fun p : Sigma K => series (e p.1) (f p.1)) t
  exact (l.plus (k := fun p : Sigma K => b p.1) (l := fun p : Sigma K => address (e p.1) p.2) i).pair
    (r.lookup (e := fun p : Sigma K => e p.1) (f := fun p : Sigma K => f p.1) (j := fun p : Sigma K => p.2) i)

end Builds

namespace Faces
variable {I K : Type} [DecidableEq I] [DecidableEq K]

theorem position_get (l : List (I ⊕ K)) (h : Function.Bijective l.get) (cap : ℕ) (i : I ⊕ K) :
    position l cap i = cap.bits.length + address (Equiv.ofBijective _ h) i := by
  have nd := List.nodup_iff_injective_get.mpr h.1
  obtain ⟨j,rfl⟩ := h.2 i
  have addr : address (Equiv.ofBijective _ h) (l.get j) = j.val :=
    congrArg Fin.val ((Equiv.ofBijective _ h).symm_apply_apply j)
  rw [position,List.get_idxOf nd,addr,prices,discounts_size,Votes.Debit.lengths]

end Faces
end Polylog.Exact
