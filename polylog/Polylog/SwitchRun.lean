import Polylog.ScreenRun

/-! A missing selection returns all vertices with the unchanged ledger and reply tape. A successful selection adds only the chosen triple to the move input. -/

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
open Fund.Packed (bufferWord capture)
open LevelBits (finalWord finalWord_eq finalWord_machine)
open ScaleInput (node_injective)
open WordList.Find (optionEncode)

section
def retAll (w : Word) :=
  valueWord (pairBits (extractPrefix (items w),extractPrefix (accum w))) (discardPrefix (accum w))

noncomputable def retAll_machine : PolyComputes retAll :=
  value_machine ((first items_computes).pair (first accum_computes)) (second accum_computes)

noncomputable def picked (b : ℕ) (w : Word) :=
  selectAt b (items (discardPrefix (items w))) (context w)

noncomputable def picked_machine (b : ℕ) (hb : 0 < b) : PolyComputes (picked b) :=
  selectAt_machine b hb (after (second items_computes) items_computes) context_computes

def routePick (run : Word → Word) (key w : Word) :=
  if key.head?.getD false then run (pairBits (key.tail,w)) else retAll w

noncomputable def chooseMove (b : ℕ) (run : Word → Word) (w : Word) :=
  routePick run (picked b w) w

noncomputable def chooseMove_machine (b : ℕ) (hb : 0 < b) {run : Word → Word}
    (m : PolyComputes run) : PolyComputes (chooseMove b run) :=
  let key := picked_machine b hb
  let chosen := after ((after key WordOperations.tail_computes).pair id_computes) m
  (after key head_computes).cond chosen retAll_machine

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    {D : Page V}

theorem picked_eq (full : G.verts = Finset.univ) (good : Compute.Good G b k L)
    (done : (source u.ready).prepare = .ok D) (n : ℕ) (U Z : Finset V) (table ledger tape : Word) :
    picked b (moveInput (shared (pairBits (n.bits,desc L u)) (setKey node U) table)
      (setKey node Z) ledger tape) = optionEncode ((D.T.select Z).map pickCode) := by
  simp only [picked,moveInput,shared,items_pack,context_pack,discardPrefix_pairBits]
  exact selectAt_eq full good done n Z

theorem retAll_eq (full : G.verts = Finset.univ) (L : EventLog V) (n : ℕ)
    (U Z : Finset V) (table : Word) (s : Ledger V) (t : Word) :
    retAll (moveInput (shared (pairBits (n.bits,desc L u)) (setKey node U) table)
      (setKey node Z) (book G s) t) = valueWord (sideWord G (fun _ => true,s)) t := by
  rw [retAll,moveInput,items_pack,accum_pack,extractPrefix_pairBits,discardPrefix_pairBits,
    names_eq,sideWord]
  simp [flag,hits,full]
end

/-! Only the chosen turn needs a child batch. Correctness is required on that exact triple under the output ledger bound. -/

section
def TurnReady (b : ℕ) (f : Word → Word) : Prop :=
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
    ∀ (Z : Finset V), Z ⊆ G.verts → Z.Nonempty → ∀ (s' : Ledger V) (q : Anchor.Series.Pick V),
    D.T.select Z = some q →
    let out := roundsFor P D pages U z.1 Z s'
    Below out.2 cap →
    Runs (job G b k L x) (answer G) (legal G b k L x cap)
      (Replay.choose P D (Replay.send P n a D) U z.1 Z s') out (sideWord G out)
      (fun t => f (pairBits (pickCode q,
        moveInput (shared (pairBits ((n+1).bits,desc L u)) (setKey node U) table)
          (setKey node Z) (book G s') t)))
end

/-! Reduction to the selected turn. Both the semantic move and its reply protocol branch on the same option. -/

section
theorem move_of_turn {b : ℕ} {f : Word → Word} (step : TurnReady b f) :
    MoveReady b (chooseMove b f) := by
  intro V ord ft G rel k L x cap a r u D n pages U s table full good budget bound path done
    children sub ne
  dsimp only
  intro record Z subset nonempty s' last
  cases choice : D.T.select Z with
  | none =>
    simp only [Replay.choose,roundsFor,Bare.pick,choice]
    have base := pure_run (job G b k L x) (answer G) (legal G b k L x cap)
      ((fun _ => true,s') : Replay.Side V) (sideWord G (fun _ => true,s'))
    apply base.congr
    intro t
    rw [chooseMove,picked_eq full good done,choice]
    exact (retAll_eq (u := u) full L (n+1) U Z table s' t).symm
  | some q =>
    have turn := step (s := s) full good budget bound path done children sub ne record
      Z subset nonempty s' q choice last
    apply turn.congr
    intro t
    rw [chooseMove,picked_eq full good done,choice]
    rfl

theorem uniform_with_turn {b : ℕ} (hb : 0 < b) {f : Word → Word} (m : PolyComputes f)
    (step : TurnReady b f) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] (G : Graph V) [DecidableRel G.hard],
      run (graph (Induced.name G) G) = LabelBits.labels G (Induced.solveOn G b hb) :=
  uniform_with_move hb (chooseMove_machine b hb m) (move_of_turn step)
end

end Polylog.Exact.ReadBits
