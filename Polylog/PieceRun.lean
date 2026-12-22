import Polylog.AssemblyRun

/-! In the mathematical reference solver an old batch produces one table of labels. The remaining rounds query this table and take each new ticket at its original opponent position. -/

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
open Anchor (opponents)

section
variable {V : Type} [LinearOrder V] (P : Plan V) (D : Page V)
    (pages : Ticket V → Blueprint V) (U : Finset V)

def oldResult (s : Ledger V) :=
  let B := Blueprint.blank D
  Bare.collect (fun j => Bare.run P (pages (.old j)) (B.domain U j)) (B.oldList U) s

def nextJobs (j : ℕ) (c v : V) (w : ℕ) :=
  Bare.run P (pages (.window j c ((opponents (D.T.F j) c).idxOf v) w))

def roundsFor (labels : ℕ → V → ℕ) :=
  Bare.pick P D (nextJobs P D pages) U labels

theorem rounds_grow (labels : ℕ → V → ℕ) (Z : Finset V) (s : Ledger V) :
    Below s (roundsFor P D pages U labels Z s).2 :=
  Tally.grows_pick P D (nextJobs P D pages) (fun _ _ _ _ X => Tally.grows_run P _ X)
    U labels Z s

theorem combined (s : Ledger V) :
    Bare.run P (D.merge pages) U s =
      let x := oldResult P D pages U s
      Rounds.run (roundsFor P D pages U x.1) U.card U x.2 := by
  rw [Page.merge,Bare.run]
  rfl
end

/-! The remaining tasks have separate interfaces. The first is a batch on old domains. The second is a single move on a remaining set, with read access to that batch. -/

section
def OldReady (b : ℕ) (old : Word → Word) : Prop :=
  ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {k : ℕ} {L : EventLog V} {x : RootPoint V} {cap : Ledger V}
    {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    {D : Page V} {n : ℕ} {pages : Ticket V → Blueprint V} {U : Finset V} {s : Ledger V},
    G.verts = Finset.univ → Compute.Good G b k L → Track G b k L x a r u →
    (source u.ready).prepare = .ok D → PaidChildren G b k L x cap n a D pages →
    U ⊆ G.verts →
    let P := Machine.plan G b k
    let B := Blueprint.blank D
    let z := oldResult P D pages U s
    Below z.2 cap →
    ∃ table : Word, Recorded G z table ∧
      Runs (job G b k L x) (answer G) (legal G b k L x cap)
        (Replay.gather (fun j => Replay.send P n a D (.old j) (B.domain U j)) (B.oldList U) s)
        z table
        (fun t => old (packet (pairBits ((n+1).bits,desc L u)) (setKey node U) (book G s) t))

def MoveReady (b : ℕ) (f : Word → Word) : Prop :=
  ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {k : ℕ} {L : EventLog V} {x : RootPoint V} {cap : Ledger V}
    {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    {D : Page V} {n : ℕ} {pages : Ticket V → Blueprint V} {U : Finset V} {s : Ledger V}
    {table : Word},
    G.verts = Finset.univ → Compute.Good G b k L → k ≤ Units.hi G → LabelBits.Capped G b cap →
    Track G b k L x a r u → (source u.ready).prepare = .ok D →
    PaidChildren G b k L x cap n a D pages → U ⊆ G.verts → U.Nonempty →
    let P := Machine.plan G b k
    let z := oldResult P D pages U s
    Recorded G z table →
    Moves G (job G b k L x) (legal G b k L x cap) cap
      (Replay.choose P D (Replay.send P n a D) U z.1) (roundsFor P D pages U z.1) f
      (shared (pairBits ((n+1).bits,desc L u)) (setKey node U) table)
end

/-! The two component machines are chosen before the input. Ledger monotonicity supplies the bound on the initial batch from the bound on the entire execution. -/

section
theorem core_of_pieces {b : ℕ} {old f : Word → Word} (m : PolyComputes (act f))
    (prior : OldReady b old) (step : MoveReady b f) : LabelBits.Core b (assemble m old) := by
  intro V ord ft G rel k L x cap a r u D n pages U s full good budget bound path done children sub ne
  let P := Machine.plan G b k
  let z := oldResult P D pages U s
  let g := roundsFor P D pages U z.1
  dsimp only
  intro last
  rw [combined] at last ⊢
  have final : Below (Rounds.run g U.card U z.2).2 cap := last
  have growth := rounds_grow P D pages U z.1
  have initial : Below z.2 cap := (Tally.grows_loop g growth U.card U z.2).trans final
  obtain ⟨table,record,firstRun⟩ := prior (s := s) full good path done children sub initial
  have moves := step (s := s) full good budget bound path done children sub ne record
  have more := fill_run m moves (names_eq u L (n+1) _ table) growth full good.size good.positive
    bound sub final
  exact assemble_run m (P := P) (D := D) (q := Replay.send P n a D) firstRun record more

theorem uniform_pieces {b : ℕ} (hb : 0 < b) {old f : Word → Word}
    (a : PolyComputes old) (m : PolyComputes f)
    (prior : OldReady b old) (step : MoveReady b f) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] (G : Graph V) [DecidableRel G.hard],
      run (graph (Induced.name G) G) = LabelBits.labels G (Induced.solveOn G b hb) :=
  LabelBits.Core.uniform hb (assemble_machine (act_machine m) a) (core_of_pieces _ prior step)
end

end Polylog.Exact.ReadBits
