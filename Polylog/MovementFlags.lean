import Polylog.MovementPrefix

/-! The optional time list and the row list use the same order. A bit comparison with the requested prefix extracts the canonical ordered domain. -/
namespace Polylog.Exact.MarkBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Motion
open Fund.Packed (Axis axes vector arrayWord answerWord store pairs mask entryWord bufferWord)
open TrackBits (restrictVector restrictVector_eq restrictVector_machine number_range)
open WordList.Fold

open BinaryArithmetic (value value_bits)

def flag (x : Word) :=
  let o := accum x
  let out := WordList.cons (context x) []
  if o.head?.getD false then
    if decide (value o.tail ≤ value (items x)) then out else []
  else []

noncomputable def flag_machine : PolyComputes flag :=
  let o := accum_computes
  let out := WordList.cons_computes context_computes (const_computes [])
  let past := NatOps.le (after o WordOperations.tail_computes) items_computes
  (after o head_computes).cond (past.cond out (const_computes [])) (const_computes [])

theorem flag_eq (v : Word) (j : ℕ) (o : Option ℕ) :
    flag (pack j.bits v (timeWord o)) =
      if byTime j o then WordList.cons v [] else [] := by
  cases o <;> simp [flag,timeWord,WordList.Find.optionEncode,byTime,value_bits]

noncomputable def flags (j vs ts : Word) :=
  collect flag j (WordList.Zip.run (pairBits (vs,ts)))

noncomputable def flags_machine {a b d : Word → Word}
    (j : PolyComputes a) (vs : PolyComputes b) (ts : PolyComputes d) :
    PolyComputes (fun x => flags (a x) (b x) (d x)) :=
  collect_machine flag_machine j (after (vs.pair ts) WordList.Zip.run_computes)

theorem flags_eq {V : Type} (c : V → Word) (l : List V) (o : V → Option ℕ) (j : ℕ) :
    flags j.bits (listKey c l) (listKey (fun v => timeWord (o v)) l) =
      listKey c (l.filter (fun v => byTime j (o v))) := by
  rw [flags,TrackBits.zip_same]
  have e := collect_eq (f := flag) (c := j.bits) l
    (fun v => pairBits (c v,timeWord (o v))) c
    (fun v => if byTime j (o v) then [v] else []) (by
      intro v _
      change flag (pack j.bits (c v) (timeWord (o v))) = _
      rw [flag_eq]
      split <;> rfl)
  rw [flat_filter] at e
  exact e

theorem marked_eq {V A : Type} [LinearOrder V] (c : V → Word)
    (T : Finset V) (B : Finset A) (f : ℕ → V × A → ℚ) (b : ℕ) (z : ℚ)
    {n j : ℕ} (hj : j ≤ n) :
    flags j.bits (setKey c T) (setKey (fun v => timeWord (crossing B f b z n v)) T) =
      setKey c (marked T B f j b z) := by
  rw [setKey,setKey,setKey,flags_eq c (T.sort (· ≤ ·)) (crossing B f b z n) j,prefix_set T B f b z hj]

end Polylog.Exact.MarkBits
