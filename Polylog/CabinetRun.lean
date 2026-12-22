import Polylog.PortalRun

/-! The radius and anchor set in the scene use the original metric. Only the capacity and the two strip parameters come from the query header. -/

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
noncomputable def localSetAt (p c : Word) :=
  let old := items p
  StripBits.subset (items old) (context old) (accum old) (anchorBall p c)

noncomputable def localSetAt_machine {a b : Word → Word} (p : PolyComputes a) (c : PolyComputes b) :
    PolyComputes (fun w => localSetAt (a w) (b w)) :=
  let old := after p items_computes
  StripBits.subset_machine (after old items_computes) (after old context_computes)
    (after old accum_computes) (anchorBall_machine p c)

theorem localSetAt_eq {V : Type} [LinearOrder V] [Fintype V] (F : Scene V) (s : ℕ) (c : V) :
    localSetAt (snapshot F s) (node c) = setKey node (F.localSet c) := by
  rw [localSetAt,anchorBall_eq]
  simp only [snapshot,items_pack,context_pack,accum_pack,StripBits.subset_eq]

noncomputable def cabinet (b : ℕ) (xs arg p data c opp : Word) :=
  let s := discardPrefix (accum arg)
  let cfg := SlotBits.fromGraph b (items (items arg))
  let ends := readEnds data
  DialBits.folder xs cfg s (localSetAt p c) (anchorBall p c) c opp
    (extractPrefix ends) (discardPrefix ends)

noncomputable def cabinet_machine (b : ℕ) (hb : 0 < b) {i j k l m n : Word → Word}
    (xs : PolyComputes i) (arg : PolyComputes j) (p : PolyComputes k) (data : PolyComputes l)
    (c : PolyComputes m) (opp : PolyComputes n) :
    PolyComputes (fun w => cabinet b (i w) (j w) (k w) (l w) (m w) (n w)) :=
  let s := second (after arg accum_computes)
  let cfg := after (after (after arg items_computes) items_computes) (SlotBits.fromGraph_machine b hb)
  let ends := after data readEnds_machine
  DialBits.folder_machine xs cfg s (localSetAt_machine p c) (anchorBall_machine p c) c opp
    (Compile.first ends) (second ends)
end

/-! Recover the complete record for one chosen anchor. Its capacity can differ from the size of the original set of vertices. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    {D : Page V} {j : ℕ} {Z U : Finset V} {v c : V} {read : Word → Word}

theorem cabinet_eq (ok : ReadsQueries b read) (full : G.verts = Finset.univ)
    (good : Compute.Good G b k L) (path : Track G b k L x a r u)
    (done : (source u.ready).prepare = .ok D)
    (live : D.T.active j) (c : V) :
    let arg := VisitBits.query b (desc L u) j.bits
    cabinet b (setKey node G.verts) arg (panelAt b (desc L u) j.bits)
      (read arg) (node c) (listKey node (opponents (D.T.F j) c)) =
      DialBits.directory (D.A j) (D.T.F j) c := by
  obtain ⟨ends,capacity,slots⟩ := read_selected ok full good path done live
  have xs := congrArg (setKey node) full
  dsimp only [cabinet]
  rw [xs,slots,capacity,ends,panelAt_eq full good done j live,localSetAt_eq,anchorBall_eq]
  rw [edgesOf,extractPrefix_pairBits,discardPrefix_pairBits]
  rfl
end

/-! The opponent list has a dual use. The directory uses its entries, while the ticket numbers use only its length. -/

section
noncomputable def selectedRows (b : ℕ) (xs arg p data c opp : Word) :=
  DialBits.fillRows (cabinet b xs arg p data c opp) opp

noncomputable def selectedRows_machine (b : ℕ) (hb : 0 < b) {i j k l m n : Word → Word}
    (xs : PolyComputes i) (arg : PolyComputes j) (p : PolyComputes k) (data : PolyComputes l)
    (c : PolyComputes m) (opp : PolyComputes n) :
    PolyComputes (fun w => selectedRows b (i w) (j w) (k w) (l w) (m w) (n w)) :=
  DialBits.fillRows_machine (cabinet_machine b hb xs arg p data c opp) opp

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    {D : Page V} {j : ℕ} {Z U : Finset V} {v c : V} {read : Word → Word}

theorem selectedRows_ok (ok : ReadsQueries b read) (full : G.verts = Finset.univ)
    (good : Compute.Good G b k L) (path : Track G b k L x a r u)
    (done : (source u.ready).prepare = .ok D)
    (choice : D.T.select Z = some (j,v,c)) :
    let arg := VisitBits.query b (desc L u) j.bits
    let opp := opponentsAt b (desc L u) j.bits (node c)
    Ready ((D.A j).bank (D.T.F j) c) ((D.A j).values (D.T.F j) c) ordinal
      (List.finRange (opponents (D.T.F j) c).length)
      (selectedRows b (setKey node G.verts) arg (panelAt b (desc L u) j.bits)
        (read arg) (node c) opp) := by
  dsimp only
  rw [opponentsAt_eq full good done choice,selectedRows,
    cabinet_eq ok full good path done (chosen_eligible choice).live]
  exact DialBits.fillRows_ok _ _ _
end

end Polylog.Exact.ReadBits
