import Polylog.RowSearch

/-! Keep a separate presence bit so that an absent crossing and a hit at time zero have distinct encodings. -/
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

open WordList.Find (optionEncode)

theorem find_eq {A : Type} (l : List A) (k : A → Word) (p : A → Bool) (test : Word → Bool)
    (h : ∀ a ∈ l, test (k a) = p a) :
    (l.map k).find? test = (l.find? p).map k := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    rw [List.map_cons,List.find?_cons,List.find?_cons,h a List.mem_cons_self]
    cases p a <;> simp [e]

def timeWord (o : Option ℕ) := optionEncode (o.map Nat.bits)

theorem timeWord_eq (o : Option ℕ) (i : ℕ) :
    timeWord o = true :: i.bits ↔ o = some i := by
  cases o <;> simp [timeWord,optionEncode,bits_injection.eq_iff]

noncomputable def earliest (x : Word) :=
  let data := accum (discardPrefix (extractPrefix x))
  WordList.Find.run probe (pairBits (x,WordList.Indices.run data))

noncomputable def earliest_machine : PolyComputes earliest :=
  let data := after (second extractPrefix_computes) accum_computes
  let times := after data WordList.Indices.run_computes
  let m := after (id_computes.pair times) (WordList.Find.run_computes probe_machine)
  m

variable {V A : Type} [DecidableEq A] {f : ℕ → V × A → ℚ} (r : Reader V A f)
    (cols : List A) (b : ℕ) (z : ℚ) (n : ℕ) (unique : cols.Nodup)
include unique

theorem earliest_eq (v : V) :
    earliest (pairBits (r.params cols b z n,r.vertex v)) =
      timeWord (crossing cols.toFinset f b z n v) := by
  have times :
      WordList.Indices.run (accum (discardPrefix (r.params cols b z n))) =
        WordList.encode ((List.range (n+1)).map Nat.bits) := by
    rw [Reader.params,discardPrefix_pairBits,accum_pack,listKey,WordList.Indices.run_encode,
      List.length_map,List.length_range]
  simp only [earliest,extractPrefix_pairBits,times,WordList.Find.run_encode]
  apply congrArg optionEncode
  refine find_eq _ Nat.bits (hit cols.toFinset f b z v) _ (fun i hi => ?_)
  exact probe_eq r cols b z n unique v (Nat.le_of_lt_succ (List.mem_range.mp hi))

theorem earliest_list [LinearOrder V] (T : Finset V) :
    walk earliest (r.params cols b z n) (setKey r.vertex T) =
      setKey (fun v => timeWord (crossing cols.toFinset f b z n v)) T :=
  walk_eq (f := earliest) (c := r.params cols b z n) (T.sort (· ≤ ·)) r.vertex
    (fun v => timeWord (crossing cols.toFinset f b z n v))
    (fun v _ => earliest_eq r cols b z n unique v)

end Polylog.Exact.MarkBits
