import Polylog.ParcelRun

/-! A completed window batch has a lookup rule for every local key. Missing responses have the standard zero labels. -/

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
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    {D : Page V} {d : Word → Word} {s cap : Ledger V} {m : ℕ}
    {B : Bank V (Fin m)} {y : Fin m → V → ℚ} {rows env : Word} {P : Pivot V}
    {out : Replay.Matched.Table (Fin m × ℕ) V} {cost : ℕ}

theorem run_windows (issue : Issues b d) (full : G.verts = Finset.univ)
    (good : Compute.Good G b k L) (path : Track G b k L x a r u)
    (done : (source u.ready).prepare = .ok D)
    (ok : Knows P env) (ready : Ready B y ordinal (List.finRange m) rows)
    (n j : ℕ) (c : V) (w : List (Fin m × ℕ)) (Z : Finset V)
    (cover : Dialogue.Covers (LabelBits.localSolver G b k L x) (LabelBits.legal G b k L x cap)
      (Replay.gather (fun i => Replay.send (Machine.plan G b k) n a D (newTicket j c i)
        (P.child (B.windows y) w Z i)) w s) out cost) :
    ∃ t, WindowRecorded G out t ∧
      Runs (LabelBits.job G b k L x) (answer G) (LabelBits.legal G b k L x cap)
        (Replay.gather (fun i => Replay.send (Machine.plan G b k) n a D (newTicket j c i)
          (P.child (B.windows y) w Z i)) w s) out t
        (newBatch b d (pairBits ((n+1).bits,desc L u)) j.bits (node c) env rows
          (listKey (duo ordinal Nat.bits) w) (setKey node Z) (book G s)) := by
  obtain ⟨z,eq,read⟩ := dispatch_run issue full good path done
    (supplies_window ok ready j c w Z) n cover
  exact ⟨_,eq ▸ tableRecorded G s z,read⟩
end

/-! The representative uses the original vertex order and the child domain computed from the same common data that produced the request. -/

section
noncomputable def target (data order table k v : Word) :=
  RadialBits.witness order (domainAt data k) (readVector k table) v

noncomputable def target_machine {a b c d e : Word → Word}
    (data : PolyComputes a) (order : PolyComputes b) (table : PolyComputes c)
    (k : PolyComputes d) (v : PolyComputes e) :
    PolyComputes (fun w => target (a w) (b w) (c w) (d w) (e w)) :=
  RadialBits.witness_machine order (domainAt_machine data k) (read_machine k table) v

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} {m : ℕ}
    {B : Bank V (Fin m)} {y : Fin m → V → ℚ} {rows env table : Word} {P : Pivot V}
    {out : Replay.Matched.Table (Fin m × ℕ) V}

theorem target_eq (full : G.verts = Finset.univ) (ok : Knows P env)
    (ready : Ready B y ordinal (List.finRange m) rows) (labels : WindowRecorded G out table)
    (w : List (Fin m × ℕ)) (Z : Finset V) (order : List V) (i : Fin m × ℕ) (v : V) :
    target (commonData env rows (listKey (duo ordinal Nat.bits) w) (setKey node Z))
      (listKey node order) table (duo ordinal Nat.bits i) (node v) =
      node (rep order (P.child (B.windows y) w Z i) (out.1 i) v) := by
  rw [target,domainAt_eq ok ready,labels.2 i,RadialBits.witness_eq full]
end

/-! Evaluate the midpoint predicate at the representative. Only an in-domain representative can affect the decision. -/

section
noncomputable def cachedAt (data order table k v : Word) :=
  let u := target data order table k v
  CounterBits.below 1 (CounterBits.fields (items data) (context data) u k)

noncomputable def cachedAt_machine {a b c d e : Word → Word}
    (data : PolyComputes a) (order : PolyComputes b) (table : PolyComputes c)
    (k : PolyComputes d) (v : PolyComputes e) :
    PolyComputes (fun w => [cachedAt (a w) (b w) (c w) (d w) (e w)]) :=
  let u := target_machine data order table k v
  let q := CounterBits.fields_machine (after data items_computes) (after data context_computes) u k
  let test := after q (CounterBits.below_machine 1)
  test

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} {m : ℕ}
    {B : Bank V (Fin m)} {y : Fin m → V → ℚ} {rows env table : Word} {P : Pivot V}
    {out : Replay.Matched.Table (Fin m × ℕ) V}

theorem cachedAt_eq (full : G.verts = Finset.univ) (ok : Knows P env)
    (ready : Ready B y ordinal (List.finRange m) rows) (labels : WindowRecorded G out table)
    (w : List (Fin m × ℕ)) (Z : Finset V) (order : List V) (i : Fin m × ℕ) (v : V) :
    cachedAt (commonData env rows (listKey (duo ordinal Nat.bits) w) (setKey node Z))
      (listKey node order) table (duo ordinal Nat.bits i) (node v) =
      WindowLogic.middle (P.book (B.windows y)) i
        (rep order (P.child (P.book (B.windows y)) w Z i) (out.1 i) v) := by
  dsimp only [cachedAt]
  rw [target_eq full ok ready labels,WindowLogic.child_book,commonData,items_pack,context_pack,
    CounterBits.middle_ok ok ready]
end

end Polylog.Exact.ReadBits
