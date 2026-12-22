import Polylog.OutboxRun

/-! Represent the Boolean side by the set of all positive vertices. This includes vertices outside the current domain because the reference label buffer is updated at every vertex. -/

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
open ScaleInput (node node_injective)
open ProbeBits (sieve sieve_set sieve_machine)
open Replay (Side colored stamped)
open BinaryArithmetic (value value_bits)

section
variable {V : Type} [LinearOrder V] [Fintype V]

def hits (f : V → Bool) := Finset.univ.filter (fun v => f v = true)

def flag (f : V → Bool) := setKey node (hits f)

theorem miss_eq (f : V → Bool) (v : V) :
    Agree.absent (pairBits (node v,flag f)) = decide (f v = false) := by
  apply Bool.eq_iff_iff.mpr
  rw [flag,setKey,JointBits.absent_key node node_injective,decide_eq_true_eq]
  simp [hits]

noncomputable def outside (w : Word) :=
  Agree.absent (pairBits (discardPrefix w,extractPrefix w))

noncomputable def outside_machine : PolyComputes (fun w => [outside w]) :=
  after (discardPrefix_computes.pair extractPrefix_computes) Agree.absent_machine

noncomputable def leftover (live mask : Word) := sieve outside mask live

noncomputable def leftover_machine {f g : Word → Word} (l : PolyComputes f)
    (m : PolyComputes g) : PolyComputes (fun w => leftover (f w) (g w)) :=
  sieve_machine outside_machine m l

theorem leftover_eq (U : Finset V) (f : V → Bool) :
    leftover (setKey node U) (flag f) = setKey node (Rounds.rest U f) := by
  refine sieve_set node U (fun v => f v = false) ?_
  intro v _
  rw [outside,discardPrefix_pairBits,extractPrefix_pairBits,miss_eq]
end

/-! A label equal to the current count acts as an unassigned marker. Increment this marker only when the vertex is still outside the selected side. -/

section
def increment (i : Word) := (value i+1).bits

noncomputable def increment_machine {f : Word → Word} (m : PolyComputes f) :
    PolyComputes (fun w => increment (f w)) := by
  have eq : (fun w => increment (f w)) =
      (fun w => (value (f w) + value (Nat.bits 1)).bits) := by
    simp only [increment,value_bits]
  rw [eq]
  exact NatOps.add m (const_computes (Nat.bits 1))

noncomputable def updateLabel (w : Word) :=
  let v := extractPrefix (discardPrefix w)
  let a := discardPrefix (discardPrefix w)
  let n := extractPrefix (extractPrefix w)
  let mask := discardPrefix (extractPrefix w)
  if Agree.test (pairBits (a,n)) && Agree.absent (pairBits (v,mask)) then increment n else a

noncomputable def update_machine : PolyComputes updateLabel :=
  let v := first discardPrefix_computes
  let a := second discardPrefix_computes
  let n := first extractPrefix_computes
  let mask := second extractPrefix_computes
  let same := after (a.pair n) Agree.machine
  let missed := after (v.pair mask) Agree.absent_machine
  (ProbeBits.and_machine same missed).cond (increment_machine n) a

theorem update_eq {V : Type} [LinearOrder V] [Fintype V] (f : V → Bool) (v : V)
    (i b : ℕ) :
    updateLabel (pairBits (pairBits (i.bits,flag f),pairBits (node v,b.bits))) =
      (Replay.mark i b (f v)).bits := by
  have eq : b.bits = i.bits ↔ b = i := bits_injection.eq_iff
  simp only [updateLabel,extractPrefix_pairBits,discardPrefix_pairBits,Agree.pair,miss_eq,
    Bool.and_eq_true,decide_eq_true_eq,eq,increment,value_bits,Replay.mark]
  split <;> rfl
end

/-! Update the label vector with one map over the aligned list of vertex names and labels. No search for the position of a vertex is needed. -/

section
noncomputable def tint (names n labels mask : Word) :=
  walk updateLabel (pairBits (n,mask)) (matchRows names labels)

noncomputable def tint_machine {a b c d : Word → Word} (xs : PolyComputes a) (n : PolyComputes b)
    (l : PolyComputes c) (m : PolyComputes d) :
    PolyComputes (fun w => tint (a w) (b w) (c w) (d w)) :=
  walk_machine update_machine (n.pair m) (match_machine xs l)

theorem tint_eq {V : Type} [LinearOrder V] [Fintype V] (G : Graph V)
    {s : Bare.Colors V} (valid : stamped s) (a : Side V) :
    tint (setKey node G.verts) s.count.bits (LabelBits.vector G (Bare.output s).1) (flag a.1) =
      LabelBits.vector G (Bare.output (colored s a)).1 := by
  have e := Compile.walk_eq (f := updateLabel) (c := pairBits (s.count.bits,flag a.1)) G.verts.sort
    (fun v => pairBits (node v,((Bare.output s).1 v).bits))
    (fun v => ((Bare.output (colored s a)).1 v).bits)
    (fun v _ => (update_eq a.1 v _ _).trans (congrArg Nat.bits (Replay.mark_eq valid a v)))
  rw [tint,LabelBits.as_set,LabelBits.as_set,matchRows,setKey,setKey,setKey,TrackBits.zip_same]
  unfold listKey
  exact e
end

end Polylog.Exact.ReadBits
