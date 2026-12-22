import Polylog.ChosenRun

/-! A suspended child request is left untouched. For a completed table, project the peeled side and leave the unread suffix in place. -/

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
noncomputable def returnSide (names env rows ks z order w : Word) :=
  replaceValue (answerSide names env rows ks z order) w

noncomputable def returnSide_machine {a b c d e f g : Word → Word}
    (names : PolyComputes a) (env : PolyComputes b) (rows : PolyComputes c)
    (ks : PolyComputes d) (z : PolyComputes e) (order : PolyComputes f)
    (w : PolyComputes g) :
    PolyComputes (fun x => returnSide (a x) (b x) (c x) (d x) (e x) (f x) (g x)) :=
  let t := after w WordOperations.tail_computes
  let side := answerSide_machine names env rows ks z order (first t)
  (after w head_computes).cond w (value_machine side (second t))

noncomputable def splitBatch (b : ℕ) (d : Word → Word)
    (parent j c names env rows ks z order ledger tape : Word) :=
  returnSide names env rows ks z order
    (newBatch b d parent j c env rows ks z ledger tape)

noncomputable def splitBatch_machine (b : ℕ) (hb : 0 < b)
    {d p i u v e f k z o l t : Word → Word} (dev : PolyComputes d)
    (parent : PolyComputes p) (j : PolyComputes i) (c : PolyComputes u)
    (names : PolyComputes v) (env : PolyComputes e) (rows : PolyComputes f)
    (ks : PolyComputes k) (Z : PolyComputes z) (order : PolyComputes o) (ledger : PolyComputes l)
    (tape : PolyComputes t) :
    PolyComputes (fun w => splitBatch b d (p w) (i w) (u w) (v w) (e w) (f w) (k w)
      (z w) (o w) (l w) (t w)) :=
  let ans := newBatch_machine b hb dev parent j c env rows ks Z ledger tape
  returnSide_machine names env rows ks Z order ans
end

/-! Compose the child dispatcher and the final side filter on a legal history. The caller only owes the usual bound on child queries. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    {D : Page V} {d : Word → Word} {s cap : Ledger V} {m : ℕ}
    {B : Bank V (Fin m)} {y : Fin m → V → ℚ} {rows env : Word} {P : Pivot V}
    {out : Replay.Matched.Table (Fin m × ℕ) V} {cost : ℕ}

def sideFrom {V I : Type} [DecidableEq V] (P : Pivot V) (W : Windows V I)
    (w : List (I × ℕ)) (Z : Finset V) (order : List V) (z : Replay.Matched.Table (I × ℕ) V) :=
  (P.side W w Z (fun i => rep order (P.child W w Z i) (z.1 i)),z.2)

theorem splitBatch_run (issue : Issues b d) (full : G.verts = Finset.univ)
    (good : Compute.Good G b k L) (path : Track G b k L x a r u)
    (done : (source u.ready).prepare = .ok D)
    (ok : Knows P env) (ready : Ready B y ordinal (List.finRange m) rows)
    (n j : ℕ) (c : V) (w : List (Fin m × ℕ)) (Z : Finset V) (order : List V)
    (cover : Dialogue.Covers (LabelBits.localSolver G b k L x) (LabelBits.legal G b k L x cap)
      (Replay.gather (fun i => Replay.send (Machine.plan G b k) n a D (newTicket j c i)
        (P.child (B.windows y) w Z i)) w s) out cost) :
    let side := sideFrom P (B.windows y) w Z order
    Runs (LabelBits.job G b k L x) (answer G) (LabelBits.legal G b k L x cap)
      (Dialogue.convert side (Replay.gather (fun i => Replay.send (Machine.plan G b k) n a D
        (newTicket j c i) (P.child (B.windows y) w Z i)) w s))
      (side out) (sideWord G (side out))
      (splitBatch b d (pairBits ((n+1).bits,desc L u)) j.bits (node c) (setKey node G.verts)
        env rows (listKey (duo ordinal Nat.bits) w) (setKey node Z) (listKey node order) (book G s)) := by
  obtain ⟨t,record,read⟩ := run_windows issue full good path done ok ready n j c w Z cover
  have move := read.map (sideFrom P (B.windows y) w Z order)
    (answerSide (setKey node G.verts) env rows (listKey (duo ordinal Nat.bits) w)
      (setKey node Z) (listKey node order))
  rw [answerSide_eq full ok ready record] at move
  exact move
end

/-! Apply the existing volume certificate to the actual domains and charged ledger. The child calls remain in the original order. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    {D : Page V} {d : Word → Word} {s cap : Ledger V} {m : ℕ}
    {B : Bank V (Fin m)} {y : Fin m → V → ℚ} {rows env : Word} {P : Pivot V}
    {out : Replay.Matched.Table (Fin m × ℕ) V} {cost : ℕ}
    {pages : Ticket V → Blueprint V} {n : ℕ}

theorem posted_run (issue : Issues b d) (full : G.verts = Finset.univ)
    (good : Compute.Good G b k L) (path : Track G b k L x a r u)
    (done : (source u.ready).prepare = .ok D)
    (paid : LabelBits.PaidChildren G b k L x cap n a D pages)
    (ok : Knows P env) (ready : Ready B y ordinal (List.finRange m) rows)
    (j : ℕ) (c : V) (Z : Finset V) (sub : Z ⊆ G.verts) (order : List V) (s : Ledger V) :
    let plan := Machine.plan G b k
    let W := B.windows y
    let keys := List.finRange m
    let w := P.scheduled W Z keys s plan.L plan.R
    let t := s.post (P.pool Z) (P.book W) w
    let gs := fun i : Fin m × ℕ => Bare.run plan (pages (newTicket j c i))
    let final := Bare.turn plan order P W Z keys gs s
    Tally.Below final.2 cap →
    Runs (LabelBits.job G b k L x) (answer G) (LabelBits.legal G b k L x cap)
      (Replay.turn plan order P W Z keys
        (fun i => Replay.send plan n a D (newTicket j c i)) s)
      final (sideWord G final)
      (splitBatch b d (pairBits ((n+1).bits,desc L u)) j.bits (node c) (setKey node G.verts)
        env rows (listKey (duo ordinal Nat.bits) w) (setKey node Z) (listKey node order) (book G t)) := by
  intro plan W keys w t gs final last
  let M := Replay.context plan (Lookup.read (Lookup.pick G b k) L x) (Store.root G b k x) cap
  let domain := P.child W w Z
  let qs := fun i => Replay.send plan n a D (newTicket j c i) (domain i)
  let g := fun i => gs i (domain i)
  let counts := fun i => Tally.count plan (pages (newTicket j c i)) (domain i)
  have cover := Replay.gather_ok (M := M) (q := qs) (g := g) (c := counts)
    (fun i => Tally.grows_run plan _ _)
    (fun i => paid (newTicket j c i) _ ((Finset.filter_subset _ Z).trans sub)) w t last
  exact splitBatch_run (s := t) (cap := cap) (out := Bare.collect g w t)
    issue full good path done ok ready n j c w Z order cover
end

end Polylog.Exact.ReadBits
