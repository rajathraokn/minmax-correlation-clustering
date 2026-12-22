import Polylog.DenseSize

/-! Term identifiers are arbitrary words. Mark the high end to ensure
that, for instance, the empty word and one zero bit compare unequally. -/
namespace Polylog.Exact.Agree
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open BinaryArithmetic

def rank (w : Word) := value (w ++ [true])

theorem rank_inj : Function.Injective rank := by
  intro u v h
  have t := congrArg Nat.bits h
  rw [rank,rank,bits_value_append_true,bits_value_append_true] at t
  exact List.append_cancel_right t

def test (x : Word) :=
  if decide (rank (extractPrefix x) ≤ rank (discardPrefix x)) then
    decide (rank (discardPrefix x) ≤ rank (extractPrefix x)) else false

noncomputable def machine : PolyComputes (fun x => [test x]) := by
  have a := extractPrefix_computes.append (const_computes [true])
  have b := discardPrefix_computes.append (const_computes [true])
  have h := (NatOps.le a b).cond (NatOps.le b a) (const_computes [false])
  unfold test rank
  simpa only [apply_ite (fun b => [b])] using h

theorem pair (u v : Word) : test (pairBits (u,v)) = decide (u = v) := by
  rw [test,extractPrefix_pairBits,discardPrefix_pairBits]
  by_cases h : u = v
  · simp [h]
  · have ne := mt (@rank_inj u v) h
    by_cases le : rank u ≤ rank v
    · have h' : ¬ rank v ≤ rank u := fun h' => ne (le_antisymm le h')
      simp [h,le,h']
    · simp [h,le]

noncomputable def absent (x : Word) := decide (WordList.Find.run test x = [])

noncomputable def absent_machine : PolyComputes (fun x => [absent x]) :=
  (WordList.Find.run_computes machine).comp isEmpty_computes

theorem absent_eq (u : Word) (xs : List Word) :
    absent (pairBits (u,WordList.encode xs)) = decide (u ∉ xs) := by
  have none (o : Option Word) : WordList.Find.optionEncode o = [] ↔ o = none := by
    cases o <;> simp [WordList.Find.optionEncode]
  apply Bool.eq_iff_iff.mpr
  simp only [absent,WordList.Find.run_encode,none,decide_eq_true_eq,List.find?_eq_none,pair]
  constructor
  · intro h mem
    exact h u mem rfl
  · intro h v mem e
    exact h (e.symm ▸ mem)

end Polylog.Exact.Agree
