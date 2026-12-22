import Polylog.DenseModel

namespace Polylog.Exact
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)

theorem put_one {K : Type} [DecidableEq K] {n : ℕ} (e : Fin n ≃ K) (j : K) :
    WordList.Set.run (WordList.Set.pack (vector e (fun _ => 0))
      (address e j).bits (BinaryRational.encode 1)) =
    vector e (fun k => ((if k = j then 1 else 0 : ℤ):ℚ)) := by
  rw [vector,series,address,WordList.Set.run_ofFn,vector,series]
  apply congrArg WordList.encode
  apply congrArg List.ofFn
  funext i
  by_cases h : i = e.symm j
  · simp [h]
  · have ne : e i ≠ j := fun eq => h (e.eq_symm_apply.mpr eq)
    simp [h,ne]

namespace Builds
variable {X : Type*} {s : X → Word} {K : X → Type} [∀ x, DecidableEq (K x)]
    {n : X → ℕ} {e : ∀ x, Fin (n x) ≃ K x} {a : ∀ x, K x → ℚ}

theorem units (h : Builds s (fun x => vector (e x) (a x))) :
    Builds s (fun x => series (e x) (fun j => intLine (e x)
      (fun k => if k = j then 1 else 0) 0)) := by
  refine h.positions.visit h.vector_zeros ?_
  let z := fun p : Sigma K => vector (e p.1) (fun _ => 0)
  let i := fun p : Sigma K => (address (e p.1) p.2).bits
  let src := fun p => pairBits (z p,i p)
  have w := (left z i).pack (right z i) (const src (BinaryRational.encode 1))
  have v : Builds src (fun p => vector (e p.1)
      (fun k => ((if k = p.2 then 1 else 0 : ℤ):ℚ))) :=
    w.next WordList.Set.run_computes (fun p => put_one _ _)
  exact v.pair (const src (BinaryRational.encode ((0:ℤ):ℚ)))

end Builds
end Polylog.Exact
