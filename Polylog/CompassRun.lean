import Polylog.CabinetRun

/-! The old child only receives the intersection with its input. The pivot itself needs the full exception set on every vertex. Recover it from the terminal old tape before taking that intersection. -/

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
noncomputable def readExceptions (xs arg data : Word) :=
  lastSet xs (OldBits.materialize arg data)

noncomputable def readExceptions_machine {a b c : Word → Word}
    (xs : PolyComputes a) (arg : PolyComputes b) (data : PolyComputes c) :
    PolyComputes (fun w => readExceptions (a w) (b w) (c w)) :=
  lastSet_machine xs (OldBits.materialize_machine arg data)

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    {D : Page V} {j : ℕ} {Z U : Finset V} {v c : V} {read : Word → Word}

theorem readExceptions_eq (ok : ReadsQueries b read) (full : G.verts = Finset.univ)
    (good : Compute.Good G b k L) (path : Track G b k L x a r u)
    (done : (source u.ready).prepare = .ok D)
    (live : D.T.active j) :
    let arg := VisitBits.query b (desc L u) j.bits
    readExceptions (setKey node G.verts) arg (read arg) =
      setKey node ((D.A j).exceptions (D.T.F j)) := by
  have act : u.data.active (chooseScale G.verts.card b) r j := by
    obtain ⟨f,rfl,_⟩ := Sheet.prepared u.ready done
    exact live
  have xs := congrArg (setKey node) full
  dsimp only
  rw [readExceptions,xs,VisitBits.query_eq good.positive L j act,ok full good path j act,
    OldBits.materialize_eq full,lastSet_eq,prior_set u.ready done act]
end

/-! The state uses the final distance matrix, the initial radius, and the previous labels for the chosen level. The selected center supplies the origin for the distance test. -/

section
noncomputable def compass (p v exc order U j table : Word) :=
  RadialBits.state (items (context p)) v (JointBits.scale (2^24) (accum (items p)))
    exc order (commonSet U exc) (readVector j table)

noncomputable def compass_machine {a b c d e f g : Word → Word}
    (p : PolyComputes a) (v : PolyComputes b) (exc : PolyComputes c) (order : PolyComputes d)
    (U : PolyComputes e) (j : PolyComputes f) (table : PolyComputes g) :
    PolyComputes (fun w => compass (a w) (b w) (c w) (d w) (e w) (f w) (g w)) :=
  let dist := after (after p context_computes) items_computes
  let rad := JointBits.scale_machine (2^24) (after (after p items_computes) accum_computes)
  RadialBits.state_machine dist v rad exc order (commonSet_machine U exc) (read_machine j table)

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} {D : Page V}
    {z : Replay.Matched.Table ℕ V} {table : Word}

theorem compass_ok (full : G.verts = Finset.univ) (record : Recorded G z table)
    (U : Finset V) (j : ℕ) (v c : V) :
    Knows (actualPivot D U z.1 j v c)
      (compass (snapshot (D.T.F j) (D.T.s j)) (node v)
        (setKey node ((D.A j).exceptions (D.T.F j))) (listKey node D.T.order)
        (setKey node U) j.bits table) := by
  rw [compass,commonSet_eq,record.2 j]
  simp only [snapshot,items_pack,context_pack,accum_pack,JointBits.scale_eq]
  exact RadialBits.state_ok full (actualPivot D U z.1 j v c)
    ((D.A j).exceptions (D.T.F j)) ((Blueprint.blank D).domain U j)
    (z.1 j) D.T.order (fun _ => rfl) rfl
end

/-! All radial tests now use the same report as the opponent directory. There is no assumption that the current set is contained in the original child domain. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    {D : Page V} {j : ℕ} {Z U : Finset V} {v c : V} {read : Word → Word}
    {z : Replay.Matched.Table ℕ V} {table : Word}

theorem selectedPivot_ok (ok : ReadsQueries b read) (full : G.verts = Finset.univ)
    (good : Compute.Good G b k L) (path : Track G b k L x a r u)
    (done : (source u.ready).prepare = .ok D)
    (live : D.T.active j) (record : Recorded G z table) (U : Finset V) (v c : V) :
    let arg := VisitBits.query b (desc L u) j.bits
    Knows (actualPivot D U z.1 j v c)
      (compass (panelAt b (desc L u) j.bits) (node v)
        (readExceptions (setKey node G.verts) arg (read arg)) (requestOrder (desc L u))
        (setKey node U) j.bits table) := by
  dsimp only
  rw [panelAt_eq full good done j live,readExceptions_eq ok full good path done live,
    requestOrder_eq full L done]
  exact compass_ok full record U j v c
end

end Polylog.Exact.ReadBits
