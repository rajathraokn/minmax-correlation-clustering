import Polylog.ChargeRun

/-! The selector returns a level, a center and an anchor. The center is the origin for the radius test. The anchor chooses the bank and the opponent list. -/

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

section
def pickLevel (q : Word) := extractPrefix q
def pickCenter (q : Word) := extractPrefix (discardPrefix q)
def pickAnchor (q : Word) := discardPrefix (discardPrefix q)

noncomputable def pickLevel_machine : PolyComputes pickLevel := Compile.first id_computes
noncomputable def pickCenter_machine : PolyComputes pickCenter := Compile.first (second id_computes)
noncomputable def pickAnchor_machine : PolyComputes pickAnchor := second (second id_computes)

theorem read_pick {V : Type} [LinearOrder V] [Fintype V] (j : ℕ) (v c : V) :
    let q := pickCode (j,v,c)
    pickLevel q = j.bits ∧ pickCenter q = node v ∧ pickAnchor q = node c := by
  dsimp only [pickLevel,pickCenter,pickAnchor,pickCode,duo]
  rw [extractPrefix_pairBits,discardPrefix_pairBits,extractPrefix_pairBits,discardPrefix_pairBits]
  exact ⟨rfl,rfl,rfl⟩

def actualPivot {V : Type} [LinearOrder V] (D : Page V) (U : Finset V)
    (label : ℕ → V → ℕ) (j : ℕ) (v c : V) : Pivot V :=
  let F := D.T.F j
  let old := rep D.T.order ((Blueprint.blank D).domain U j) (label j)
  ((D.A j).family F v c old).pivot F
end

/-! Only the successful branch needs to interpret a turn. Rewriting the opponent index eliminates the extra retrieval in the bare job. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    {D : Page V} {d : Word → Word} {s cap : Ledger V} {m : ℕ}
    {B : Bank V (Fin m)} {y : Fin m → V → ℚ} {rows env : Word} {P : Pivot V}
    {out : Replay.Matched.Table (Fin m × ℕ) V} {cost : ℕ}
    {pages : Ticket V → Blueprint V} {n j : ℕ} {U Z : Finset V} {v c : V}

theorem selected_run (issue : Issues b d) (full : G.verts = Finset.univ)
    (good : Compute.Good G b k L) (path : Track G b k L x a r u)
    (done : (source u.ready).prepare = .ok D)
    (paid : LabelBits.PaidChildren G b k L x cap n a D pages)
    (bound : LabelBits.Capped G b cap)
    (choice : D.T.select Z = some (j,v,c)) (sub : Z ⊆ G.verts)
    (label : ℕ → V → ℕ) (s : Ledger V)
    (ok : Knows (actualPivot D U label j v c) env)
    (ready : Ready ((D.A j).bank (D.T.F j) c) ((D.A j).values (D.T.F j) c) ordinal
      (List.finRange (opponents (D.T.F j) c).length) rows) :
    let plan := Machine.plan G b k
    let final := roundsFor plan D pages U label Z s
    Tally.Below final.2 cap →
    Runs (LabelBits.job G b k L x) (answer G) (LabelBits.legal G b k L x cap)
      (Replay.choose plan D (Replay.send plan n a D) U label Z s)
      final (sideWord G final)
      (actOn b d (pairBits ((n+1).bits,desc L u)) j.bits (node c) (setKey node G.verts)
        env rows (ScoreBits.timing (chooseScale G.verts.card b))
        (listKey ordinal (List.finRange (opponents (D.T.F j) c).length))
        (setKey node Z) (listKey node D.T.order) (book G s)) := by
  simp only [roundsFor,Bare.pick,Replay.choose,choice,fresh_ordinal]
  exact actOn_run issue full good path done paid bound ok ready j c Z sub D.T.order s
end

end Polylog.Exact.ReadBits
