import Polylog.FillRun

/-! Keep the root roster, parent task, original domain and old-child table fixed for all moves of a single job. The initial ledger for the moves comes from the last old reply. -/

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
open ScaleInput (node)
open ProbeBits (sieve sieve_eq sieve_machine)
open Fund.Sheet Anchor
open VisitBits (desc)
attribute [local irreducible] Reader.walk Shared.LP.Model.run Lookup.pick Schedule.Source.prepare
attribute [local instance] OldBits.planHard
open LabelBits (job legal packet PaidChildren)
open Tally (Below)
open Replay (RequestJob)

section
def roster (parent : Word) := vertices (items (items (discardPrefix parent)))

noncomputable def roster_machine {a : Word → Word} (p : PolyComputes a) :
    PolyComputes (fun w => roster (a w)) :=
  let env := after (second p) items_computes
  let g := after env items_computes
  let m := after g vertices_machine
  m

def shared (parent domain table : Word) :=
  pairBits (roster parent,pack parent domain table)

noncomputable def shared_machine {a b c : Word → Word} (p : PolyComputes a)
    (u : PolyComputes b) (t : PolyComputes c) :
    PolyComputes (fun w => shared (a w) (b w) (c w)) :=
  (roster_machine p).pair (pack_computes p u t)

theorem names_eq {V : Type} [LinearOrder V] [Fintype V] {G : Graph V}
    [DecidableRel G.hard] {b k : ℕ} {r : Request V}
    (u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r) (L : EventLog V)
    (n : ℕ) (domain table : Word) :
    extractPrefix (shared (pairBits (n.bits,desc L u)) domain table) = setKey node G.verts := by
  rw [shared,extractPrefix_pairBits,roster,discardPrefix_pairBits,desc,items_pack,items_pack,
    vertices_eq]

def Recorded {V : Type} [LinearOrder V] (G : Graph V) (x : Replay.Matched.Table ℕ V)
    (w : Word) : Prop :=
  discardPrefix w = book G x.2 ∧ ∀ i : ℕ, readVector i.bits w = LabelBits.vector G (x.1 i)
end

/-! Compose the two passes by adjoining a continuation only on successful return. An error encodes the next outstanding job and is returned unchanged. -/

section
variable {f : Word → Word} (m : PolyComputes (act f))

noncomputable def resume (parent domain z : Word) :=
  let table := extractPrefix z
  fill m (shared parent domain table) domain (discardPrefix table) (discardPrefix z)

noncomputable def assemble (old : Word → Word) (w : Word) :=
  let j := extractPrefix w
  continueWith (resume m (items j) (context j)) (old w)

noncomputable def assemble_machine {old : Word → Word} (a : PolyComputes old) :
    PolyComputes (assemble m old) :=
  let parent := after extractPrefix_computes items_computes
  let domain := after extractPrefix_computes context_computes
  let z := after a WordOperations.tail_computes
  let table := first z
  let tail := fill_machine m (shared_machine parent domain table) domain (second table) (second z)
  (after a head_computes).cond a tail

theorem assemble_eq (old : Word → Word) (parent domain ledger t : Word) :
    assemble m old (packet parent domain ledger t) =
      continueWith (resume m parent domain) (old (packet parent domain ledger t)) := by
  simp only [assemble,packet,extractPrefix_pairBits,items_pack,context_pack]
end

/-! The bit-level continuation depends on a single saved table word. Its lookup law supplies all old-child labels and the ledger to the movement proof. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V}
    {old f : Word → Word} (m : PolyComputes (act f))
    {P : Plan V} {D : Page V} {q : Replay.Follow (RequestJob V) V}
    {jobs : RequestJob V → Word} {ok : RequestJob V → Replay.Answer V → Prop}
    {x : Replay.Matched.Table ℕ V} {U : Finset V} {s : Ledger V} {z : Replay.Answer V}
    {parent table : Word}

theorem assemble_run
    (prior : Runs jobs (answer G) ok
      (Replay.gather (fun j => q (.old j) ((Blueprint.blank D).domain U j))
        ((Blueprint.blank D).oldList U) s) x table
      (fun t => old (packet parent (setKey node U) (book G s) t)))
    (record : Recorded G x table)
    (next : Runs jobs (answer G) ok (Replay.run (Replay.choose P D q U x.1) U x.2) z (answer G z)
      (fill m (shared parent (setKey node U) table) (setKey node U) (book G x.2))) :
    Runs jobs (answer G) ok (Replay.body P D q U s) z (answer G z)
      (fun t => assemble m old (packet parent (setKey node U) (book G s) t)) := by
  let k := fun y : Replay.Matched.Table ℕ V => Replay.run (Replay.choose P D q U y.1) U y.2
  let g := resume m parent (setKey node U)
  have tail : Runs jobs (answer G) ok (k x) z (answer G z) (fun t => g (pairBits (table,t))) := by
    refine next.congr (fun t => ?_)
    simp only [g,resume,extractPrefix_pairBits,discardPrefix_pairBits,record.1]
  exact (prior.bind (k := k) (g := g) tail).congr
    (fun t => (assemble_eq m old parent (setKey node U) (book G s) t).symm)
end

end Polylog.Exact.ReadBits
