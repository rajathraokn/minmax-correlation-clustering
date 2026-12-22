import Polylog.EventKey

/-! Store only the part after the variable head clause. A missing key and an empty forest both have empty suffix, so the ordinary lookup fallback is exact. -/
namespace Polylog.Exact.EventBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Work Fund
open Shared (Net)
open WordList.Fold
open FlatNet (chunk fresh resize)
open ScaleInput (node node_injective)
attribute [local irreducible] Model.run jointAnswer Samples.offset

variable {V : Type} [LinearOrder V] (c : V → Word)

def suffix (T : Net V) := WordList.tail (chunk c ∅ T)

theorem suffix_eq (T : Net V) (Y : Finset V) :
    FlatNet.fresh (setKey c Y) ++ suffix c T = chunk c Y T :=
  FlatNet.resize_eq c T ∅ Y

def record (e : Owner × Net V) := pairBits (owner e.1,suffix c e.2)
def journal (l : EventLog V) := listKey (record c) l

theorem latest_eq (l : EventLog V) (k : Owner) :
    discardPrefix (fetch (owner k) (journal c l)) = suffix c (l.latest k) := by
  rw [fetch,journal,listKey,WordList.Find.run_encode]
  induction l with
  | nil =>
    rw [EventLog.latest,suffix,chunk,Net.emit,listKey,List.map_cons,List.map_nil,
      WordList.encode,WordList.tail_cons]
    rfl
  | cons e l ih =>
    obtain ⟨j,t⟩ := e
    rw [List.map_cons,List.find?_cons,matchesKey,extractPrefix_pairBits,
      discardPrefix_pairBits,record,extractPrefix_pairBits,Agree.pair,EventLog.latest]
    by_cases h : k = j
    · subst j
      simp only [decide_true,ite_true,WordList.Find.optionEncode,List.tail_cons,discardPrefix_pairBits]
    · have ne := mt (@owner_injective k j) h
      simp only [ne,decide_false,ite_eq_right (Ne.symm h)]
      exact ih

noncomputable def readLatest (y k w : Word) := FlatNet.fresh y ++ discardPrefix (fetch k w)

noncomputable def readLatest_machine {a b d : Word → Word}
    (y : PolyComputes a) (k : PolyComputes b) (w : PolyComputes d) :
    PolyComputes (fun x => readLatest (a x) (b x) (d x)) :=
  (after y FlatNet.fresh_machine).append (second (fetch_machine k w))

theorem readLatest_eq (l : EventLog V) (k : Owner) (Y : Finset V) :
    readLatest (setKey c Y) (owner k) (journal c l) = chunk c Y (l.latest k) := by
  rw [readLatest,latest_eq,suffix_eq]

end Polylog.Exact.EventBits
