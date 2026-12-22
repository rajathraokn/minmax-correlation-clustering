import Polylog.ReturnRun

/-! Choose the schedule before charging it. The table of labels is read against exactly the charged schedule. -/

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
noncomputable def actOn (b : ℕ) (d : Word → Word)
    (parent j c names env rows time keys z order ledger tape : Word) :=
  let ks := DialBits.selectWindows time ledger env rows z keys
  let t := CounterBits.charge env rows ks z ledger names
  splitBatch b d parent j c names env rows ks z order t tape

noncomputable def actOn_machine (b : ℕ) (hb : 0 < b)
    {d p i u v e f a k z o l t : Word → Word} (dev : PolyComputes d)
    (parent : PolyComputes p) (j : PolyComputes i) (c : PolyComputes u)
    (names : PolyComputes v) (env : PolyComputes e) (rows : PolyComputes f)
    (time : PolyComputes a) (keys : PolyComputes k) (Z : PolyComputes z)
    (order : PolyComputes o) (ledger : PolyComputes l) (tape : PolyComputes t) :
    PolyComputes (fun w => actOn b d (p w) (i w) (u w) (v w) (e w) (f w) (a w) (k w)
      (z w) (o w) (l w) (t w)) :=
  let ks := DialBits.selectWindows_machine time ledger env rows Z keys
  let next := CounterBits.charge_machine env rows ks Z ledger names
  splitBatch_machine b hb dev parent j c names env rows ks Z order next tape
end

/-! The initial ledger bound follows from monotonicity and the final bound. No intermediate ledger or schedule needs to be supplied as advice. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    {D : Page V} {d : Word → Word} {s cap : Ledger V} {m : ℕ}
    {B : Bank V (Fin m)} {y : Fin m → V → ℚ} {rows env : Word} {P : Pivot V}
    {out : Replay.Matched.Table (Fin m × ℕ) V} {cost : ℕ}
    {pages : Ticket V → Blueprint V} {n : ℕ}

theorem actOn_run (issue : Issues b d) (full : G.verts = Finset.univ)
    (good : Compute.Good G b k L) (path : Track G b k L x a r u)
    (done : (source u.ready).prepare = .ok D)
    (paid : LabelBits.PaidChildren G b k L x cap n a D pages)
    (bound : LabelBits.Capped G b cap)
    (ok : Knows P env) (ready : Ready B y ordinal (List.finRange m) rows)
    (j : ℕ) (c : V) (Z : Finset V) (sub : Z ⊆ G.verts) (order : List V) (s : Ledger V) :
    let plan := Machine.plan G b k
    let W := B.windows y
    let keys := List.finRange m
    let gs := fun i : Fin m × ℕ => Bare.run plan (pages (newTicket j c i))
    let final := Bare.turn plan order P W Z keys gs s
    Tally.Below final.2 cap →
    Runs (LabelBits.job G b k L x) (answer G) (LabelBits.legal G b k L x cap)
      (Replay.turn plan order P W Z keys (fun i => Replay.send plan n a D (newTicket j c i)) s)
      final (sideWord G final)
      (actOn b d (pairBits ((n+1).bits,desc L u)) j.bits (node c) (setKey node G.verts)
        env rows (ScoreBits.timing (chooseScale G.verts.card b)) (listKey ordinal keys)
        (setKey node Z) (listKey node order) (book G s)) := by
  intro plan W keys gs final last
  have le : Tally.Below s cap :=
    (Tally.grows_turn plan order P W Z keys gs (fun _ _ => Tally.grows_run plan _ _) s).trans last
  have start := posted_run issue full good path done paid ok ready j c Z sub order s last
  apply start.congr
  intro tape
  dsimp only [actOn,keys]
  rw [DialBits.selectWindows_eq full (choose_valid good.size good.positive) bound le ok ready,
    CounterBits.charge_eq full ok ready]
  rfl
end

/-! A fresh job uses the ordinal of its opponent. The abstract cost model first retrieves that opponent and looks it up again, which agrees because the opponent list is deduplicated. -/

section
theorem fresh_ordinal {V : Type} [LinearOrder V] (plan : Plan V) (D : Page V)
    (pages : Ticket V → Blueprint V) (j : ℕ) (c : V) :
    (fun i : Anchor.Table.Index (D.T.F j) c × ℕ =>
      nextJobs plan D pages j c ((opponents (D.T.F j) c).get i.1) i.2) =
    (fun i => Bare.run plan (pages (newTicket j c i))) := by
  funext i
  have nd : (opponents (D.T.F j) c).Nodup := List.nodup_dedup _
  rw [nextJobs,List.get_idxOf nd]
  rfl
end

end Polylog.Exact.ReadBits
