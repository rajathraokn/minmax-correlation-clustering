import Polylog.Builds

namespace Polylog.Exact
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)

/-- Enumerate without an index field at each position. -/
def series {K : Type} {n : ℕ} (e : Fin n ≃ K) (f : K → Word) :=
  WordList.encode (List.ofFn fun i => f (e i))

def address {K : Type} {n : ℕ} (e : Fin n ≃ K) (i : K) := (e.symm i).val

theorem series_eq {K : Type} (l : List K) (h : Function.Bijective l.get) (f : K → Word) :
    series (Equiv.ofBijective _ h) f = WordList.encode (l.map f) := by
  change WordList.encode (List.ofFn (f ∘ l.get)) = _
  rw [← List.map_ofFn,List.ofFn_get]

theorem series_indices {K : Type} {n : ℕ} (e : Fin n ≃ K) (f : K → Word) :
    WordList.Indices.run (series e f) = series e (fun j => (address e j).bits) := by
  simp only [series,WordList.indices_ofFn,address,Equiv.symm_apply_apply]

theorem series_lookup {K : Type} {n : ℕ} (e : Fin n ≃ K) (f : K → Word) (j : K) :
    WordList.Lookup.run (pairBits ((address e j).bits,series e f)) = f j := by
  rw [series,address,WordList.lookup_ofFn,Equiv.apply_symm_apply]

namespace Builds
variable {X : Type*} {s c : X → Word} {K : X → Type} {n : X → ℕ}
    {e : ∀ x, Fin (n x) ≃ K x} {f g : ∀ x, K x → Word}

theorem indices (h : Builds s (fun x => series (e x) (f x))) :
    Builds s (fun x => series (e x) fun j => (address (e x) j).bits) :=
  h.next WordList.Indices.run_computes (fun _ => series_indices ..)

theorem lookup (h : Builds s (fun x => series (e x) (f x))) {j : ∀ x, K x}
    (a : Builds s (fun x => (address (e x) (j x)).bits)) :
    Builds s (fun x => f x (j x)) :=
  (a.pair h).next WordList.Lookup.run_computes (fun _ => series_lookup ..)

theorem visit (h : Builds s (fun x => series (e x) (f x))) (ctx : Builds s c)
    (body : Builds (fun p : Sigma K => pairBits (c p.1,f p.1 p.2)) (fun p => g p.1 p.2)) :
    Builds s (fun x => series (e x) (g x)) := by
  obtain ⟨op,⟨hop⟩,eq⟩ := body
  refine (ctx.pair h).next (WordList.mapWith_computes hop) (fun x => ?_)
  rw [series,series,WordList.mapWith_ofFn]
  exact congrArg WordList.encode (congrArg List.ofFn (funext fun i => eq ⟨x,e x i⟩))

end Builds
end Polylog.Exact
