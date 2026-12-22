import Polylog.CompassRun

/-! The report for a single active level supplies both the pivot and the rows. The query polynomial depends on the accuracy parameter alone. -/

namespace Polylog.Exact.ReadBits
open Compile Work Fund Fund.Dialogue
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open ScaleInput (node)
open Anchor (opponents)
open DialBits (Ready ordinal ordinal_injective)
open RadialBits (Knows)
open CounterBits (domainAt domainAt_machine domainAt_eq commonData commonData_machine)
open Windows (Pivot)
open Padded (Bank)
open Replay.Matched (lastBook)
open LabelBits (answer book)
open VisitBits (desc)
attribute [local irreducible] Reader.walk Shared.LP.Model.run Lookup.pick Schedule.Source.prepare
attribute [local instance] OldBits.planHard
open Fund.Sheet Anchor
open Fund.Packed (axes)
open LevelBits (vectorWord pathWord initial initial_eq initial_machine finalWord finalWord_eq finalWord_machine)
attribute [local irreducible] Shared.LP.jointAnswer QueryBits.prepareLevel Samples.offset

section
noncomputable def playSelected (b : ℕ) (d read : Word → Word)
    (parent xs U table j v c z ledger tape : Word) :=
  let data := discardPrefix parent
  let arg := VisitBits.query b data j
  let p := panelAt b data j
  let report := read arg
  let order := requestOrder data
  let exc := readExceptions xs arg report
  let env := compass p v exc order U j table
  let opp := opponentsAt b data j c
  let rows := selectedRows b xs arg p report c opp
  let time := ScoreBits.timer b (items (items data))
  actOn b d parent j c xs env rows time (DialBits.counters opp) z order ledger tape

noncomputable def playSelected_machine (b : ℕ) (hb : 0 < b)
    {d read a e f g h i k l m n : Word → Word} (dev : PolyComputes d) (query : PolyComputes read)
    (parent : PolyComputes a) (xs : PolyComputes e) (U : PolyComputes f) (table : PolyComputes g)
    (j : PolyComputes h) (v : PolyComputes i) (c : PolyComputes k) (z : PolyComputes l)
    (ledger : PolyComputes m) (tape : PolyComputes n) :
    PolyComputes (fun w => playSelected b d read (a w) (e w) (f w) (g w) (h w) (i w)
      (k w) (l w) (m w) (n w)) :=
  let data := second parent
  let arg := VisitBits.query_machine b hb data j
  let p := panelAt_machine b hb data j
  let report := after arg query
  let order := requestOrder_machine data
  let exc := readExceptions_machine xs arg report
  let env := compass_machine p v exc order U j table
  let opp := opponentsAt_machine b hb data j c
  let rows := selectedRows_machine b hb xs arg p report c opp
  let time := after (after (after data items_computes) items_computes) (ScoreBits.timer_machine b hb)
  actOn_machine b hb dev parent j c xs env rows time (after opp DialBits.counters_machine)
    z order ledger tape
end

/-! Decode the selected triple and the round input. The table and original domain remain fixed across rounds. Only the live set, ledger and reply tape can change. -/

section
noncomputable def executeTurn (b : ℕ) (d read : Word → Word) (w : Word) :=
  let q := extractPrefix w
  let input := discardPrefix w
  let fixed := items input
  let args := discardPrefix fixed
  let more := accum input
  playSelected b d read (items args) (extractPrefix fixed) (context args) (accum args)
    (pickLevel q) (pickCenter q) (pickAnchor q) (context input) (extractPrefix more) (discardPrefix more)

noncomputable def executeTurn_machine (b : ℕ) (hb : 0 < b) {d read : Word → Word}
    (dev : PolyComputes d) (query : PolyComputes read) : PolyComputes (executeTurn b d read) :=
  let q := extractPrefix_computes
  let input := discardPrefix_computes
  let fixed := after input items_computes
  let args := second fixed
  let more := after input accum_computes
  playSelected_machine b hb dev query (after args items_computes) (Compile.first fixed)
    (after args context_computes) (after args accum_computes)
    (after q pickLevel_machine) (after q pickCenter_machine) (after q pickAnchor_machine)
    (after input context_computes) (Compile.first more) (second more)

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    {D : Page V} {j : ℕ} {Z U : Finset V} {v c : V} {read : Word → Word}

theorem executeTurn_eq (d read : Word → Word) (L : EventLog V) (n j : ℕ) (v c : V)
    (U Z : Finset V) (table ledger tape : Word) :
    let parent := pairBits ((n+1).bits,desc L u)
    executeTurn b d read (pairBits (pickCode (j,v,c),
      moveInput (shared parent (setKey node U) table) (setKey node Z) ledger tape)) =
    playSelected b d read parent (setKey node G.verts) (setKey node U) table
      j.bits (node v) (node c) (setKey node Z) ledger tape := by
  obtain ⟨level,center,anchor⟩ := read_pick j v c
  dsimp only [executeTurn,moveInput]
  simp only [extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,accum_pack,
    names_eq,level,center,anchor]
  simp only [shared,discardPrefix_pairBits,items_pack,context_pack,accum_pack]
end

/-! Both ingredients for a selected move are supplied by polynomial computations. No hypotheses on intermediate costs or the relation between the two input sets are needed. -/

section
theorem turn_ready {b : ℕ} {d read : Word → Word} (issue : Issues b d)
    (query : ReadsQueries b read) : TurnReady b (executeTurn b d read) := by
  intro V ord ft G rel k L x cap a r u D n pages U s table full good _ bound path done
    paid _ _
  dsimp only
  intro record Z sub _ start q
  obtain ⟨j,v,c⟩ := q
  intro choice last
  have pivot := selectedPivot_ok query full good path done (chosen_eligible choice).live
    record U v c
  have bank := selectedRows_ok query full good path done choice
  have run := selected_run issue full good path done paid bound choice sub _ start pivot bank last
  apply run.congr
  intro tape
  have clock : ScoreBits.timer b (items (items (desc L u))) =
      ScoreBits.timing (chooseScale G.verts.card b) := by
    rw [desc,items_pack,items_pack,ScoreBits.timer_eq]
  have keys := congrArg DialBits.counters (opponentsAt_eq full good done choice)
  rw [DialBits.counters_eq] at keys
  rw [executeTurn_eq]
  dsimp only [playSelected]
  rw [discardPrefix_pairBits,clock,keys,requestOrder_eq full L done]

theorem uniform_turn (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧ TurnReady b run := by
  obtain ⟨d,⟨dev⟩,issue⟩ := uniform_issue b hb
  obtain ⟨read,⟨m⟩,query⟩ := uniform_reads b hb
  exact ⟨executeTurn b d read,⟨executeTurn_machine b hb dev m⟩,turn_ready issue query⟩
end

end Polylog.Exact.ReadBits
