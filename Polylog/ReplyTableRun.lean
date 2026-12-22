import Polylog.RelayRun

/-! Lookup directly in the matched rows. Test the whole row for emptiness so that zero labels and an empty label vector are never confused with a missing key. -/

namespace Polylog.Exact.ReadBits
open Compile Work Fund Fund.Dialogue
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open SizeBits (pairLimit pair_size)
open ScaleInput (bagBound)
open Replay (Answer)
open Replay.Matched (lastBook)
open LabelBits (answer book vector)

section
def payloadOr (fallback row : Word) :=
  if decide (row = []) then fallback else extractPrefix (discardPrefix row)

noncomputable def payload_machine {f g : Word → Word} (a : PolyComputes f)
    (b : PolyComputes g) : PolyComputes (fun w => payloadOr (f w) (g w)) :=
  (after b isEmpty_computes).cond a (first (second b))

theorem payload_pair (fallback key labels ledger : Word) :
    payloadOr fallback (pairBits (key,pairBits (labels,ledger))) = labels := by
  have ne : pairBits (key,pairBits (labels,ledger)) ≠ [] := by
    intro eq
    have e := congrArg List.length eq
    rw [pairBits_length,List.length_nil] at e
    omega
  simp only [payloadOr,ne,decide_false,Bool.false_eq_true,ite_false,
    discardPrefix_pairBits,extractPrefix_pairBits]

noncomputable def readVector (k table : Word) :=
  let defaultRow := LabelBits.zeroes (extractPrefix (discardPrefix table))
  payloadOr defaultRow (fetch k (extractPrefix table))

noncomputable def read_machine {f g : Word → Word} (k : PolyComputes f)
    (t : PolyComputes g) : PolyComputes (fun w => readVector (f w) (g w)) :=
  payload_machine (after (first (second t)) LabelBits.zeroes_machine)
    (fetch_machine k (first t))
end

/-! A matching key at the front takes precedence even if that key occurs again later with another ledger. -/

section
variable {V I : Type} [LinearOrder V] [DecidableEq I] (G : Graph V)
    (key : I → Word) (inj : Function.Injective key)

include inj in
theorem rows_eq (i : I) (z : List (I × Replay.Answer V)) :
    payloadOr (LabelBits.vector G (fun _ => 0))
      (fetch (key i) (listKey (duo key (answer G)) z)) =
        LabelBits.vector G (Replay.Matched.lookup z i) := by
  rw [fetch,listKey,WordList.Find.run_encode]
  induction z with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨j,a⟩
    rw [List.map_cons,List.find?_cons,matchesKey,extractPrefix_pairBits,discardPrefix_pairBits,
      duo,extractPrefix_pairBits,Agree.pair,Replay.Matched.lookup,Bare.write]
    by_cases same : i = j
    · subst j
      simp only [decide_true,ite_true,WordList.Find.optionEncode,List.tail_cons]
      exact payload_pair _ _ _ _
    · have diff := mt (@inj i j) same
      simp only [diff,same,decide_false,ite_false]
      exact ih
end

/-! Recover every old and new child label vector from the same table interface. The initial ledger is only used when there were no matched replies. -/

section
variable {V I : Type} [LinearOrder V] [DecidableEq I] (G : Graph V)
    (key : I → Word) (inj : Function.Injective key)

include inj in
theorem read_eq (i : I) (s : Ledger V) (z : List (I × Replay.Answer V)) :
    readVector (key i) (tableWord G key s z) = LabelBits.vector G (Replay.Matched.lookup z i) := by
  dsimp only [readVector]
  rw [tableWord,discardPrefix_pairBits,extractPrefix_pairBits,book,extractPrefix_pairBits]
  have zero : ∀ f : V → ℕ, LabelBits.zeroes (LabelBits.vector G f) = LabelBits.vector G (fun _ => 0) := by
    intro f
    rw [LabelBits.as_set]
    exact LabelBits.zeroes_eq G _
  rw [zero]
  exact rows_eq G key inj i z

omit [DecidableEq I] in
theorem ledger_eq (s : Ledger V) (z : List (I × Replay.Answer V)) :
    discardPrefix (tableWord G key s z) = book G (lastBook s z) :=
  discardPrefix_pairBits _ _
end

end Polylog.Exact.ReadBits
