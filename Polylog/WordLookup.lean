import Polylog.WordArith
import Polylog.TapeLength

/-! Array access on a stack machine. The index is given in binary.
The time bound is polynomial in the joint length, with no numerical
bound on the index needed for machine termination. -/
namespace Polylog.Fund.Packed
open Turing Exact.UnitBox OAI.MetricKMedianRecovery
open OAI.MetricKMedianRecovery.BitMachine

theorem fields_eq (xs : List Word) : fields xs = WordList.encode xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [fields,ih]
    rfl

theorem lookup_eq (a : Array ℚ) (i : ℕ) :
    WordList.Lookup.run (pair i.bits (arrayWord a)) = (a[i]?.map rational).getD [] := by
  rw [arrayWord,fields_eq]
  change WordList.Lookup.run (pairBits (i.bits,WordList.encode (a.toList.map rational))) = _
  rw [WordList.Lookup.run_encode,List.getElem?_map,Array.getElem?_toList]

abbrev Query := (a : Array ℚ) × Fin a.size

def address (q : Query) := pair q.2.val.bits (arrayWord q.1)
def answer (q : Query) := q.1[q.2.val]'q.2.isLt

theorem lookup_correct (q : Query) :
    WordList.Lookup.run (address q) = rational (answer q) := by
  rw [address,lookup_eq,Array.getElem?_eq_getElem q.2.isLt]
  rfl

noncomputable def lookupMachine : TM2ComputableInPolyTime address rational answer :=
  WordList.Lookup.run_computes.reencode address rational lookup_correct

theorem polynomial_lookup : Nonempty (TM2ComputableInPolyTime address rational answer) :=
  ⟨lookupMachine⟩

theorem point_lookup {V : Type} [LinearOrder V] [Fintype V] (p : Point V) (x : V × V) :
    WordList.Lookup.run (pair ((pairs V).idxOf x).bits (arrayWord p.data)) =
      rational (p.read x) := by
  have le : (pairs V).idxOf x < p.data.size := by
    rw [p.size]
    exact List.idxOf_lt_length_iff.mpr (covers x)
  exact lookup_correct ⟨p.data,⟨_,le⟩⟩

theorem vector_lookup {I : Type} [DecidableEq I] {order : List I} (all : ∀ i, i ∈ order)
    (v : Vector order) (x : I) :
    WordList.Lookup.run (pair (order.idxOf x).bits (arrayWord v.data)) =
      rational (v.read all x) := by
  have le : order.idxOf x < v.data.size := by
    rw [v.size]
    exact List.idxOf_lt_length_iff.mpr (all x)
  exact lookup_correct ⟨v.data,⟨_,le⟩⟩

end Polylog.Fund.Packed
