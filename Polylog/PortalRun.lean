import Polylog.PickedRun

/-! The report contains the uncompressed path. Read just its endpoints, including the case of a path with one entry. -/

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
def ReadsQueries (b : ℕ) (read : Word → Word) : Prop :=
  ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r},
    G.verts = Finset.univ → Compute.Good G b k L → Track G b k L x a r u →
    ∀ j (live : u.data.active (chooseScale G.verts.card b) r j),
      read (QueryBits.input L u j) = FeeBits.report u.ready live

theorem uniform_reads (b : ℕ) (hb : 0 < b) :
    ∃ read : Word → Word, Nonempty (PolyComputes read) ∧ ReadsQueries b read :=
  QueryBits.uniform_queries b hb

def endpoints (seq : Word) := pairBits (initial seq,finalWord seq)

noncomputable def endpoints_machine : PolyComputes endpoints :=
  initial_machine.pair finalWord_machine

def readEnds (data : Word) := endpoints (accum (discardPrefix data))

noncomputable def readEnds_machine : PolyComputes readEnds :=
  let m := after (after discardPrefix_computes accum_computes) endpoints_machine
  m

def edgesOf {V : Type} [LinearOrder V] [Fintype V] (T : Anchor.Table V) :=
  pairBits (vectorWord (axes V) (T.path 0),vectorWord (axes V) (T.path T.N))
end

/-! Compaction preserves the endpoint vectors even when the last index of the compressed path exceeds the original length. -/

section
variable {V : Type} [LinearOrder V] [Fintype V]

theorem endpoints_compact (T : Anchor.Table V) (F : Scene V) :
    endpoints (pathWord T) = edgesOf (T.compact F) := by
  rw [endpoints,pathWord,initial_eq,finalWord_eq]
  simp [edgesOf,Anchor.Table.compact,Motion.tick]

theorem readEnds_eq {S : Sheet V} {A : Scale} {r : Request V} {P : Plan V}
    [DecidableRel P.G.hard] (h : S.Ready A r P) {j : ℕ} (a : S.active A r j) :
    readEnds (FeeBits.report h a) = edgesOf (Sheet.full h a) := by
  rw [readEnds,FeeBits.path_eq]
  exact endpoints_compact (interval h a).table ((S.schedule A r).scene r j)
end

/-! One reconstructed level report supplies both joint vectors and the original binary capacity. The scale is read from the same query. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    {D : Page V} {j : ℕ} {Z U : Finset V} {v c : V} {read : Word → Word}

theorem read_selected (ok : ReadsQueries b read) (full : G.verts = Finset.univ)
    (good : Compute.Good G b k L) (path : Track G b k L x a r u)
    (done : (source u.ready).prepare = .ok D)
    (live : D.T.active j) :
    let arg := VisitBits.query b (desc L u) j.bits
    readEnds (read arg) = edgesOf (D.A j) ∧
    discardPrefix (accum arg) = (D.A j).s.bits ∧
    SlotBits.fromGraph b (items (items arg)) = DialBits.ranges (D.A j).slots (D.A j).H := by
  obtain ⟨f,rfl,tables⟩ := Sheet.prepared u.ready done
  have act : u.data.active (chooseScale G.verts.card b) r j := live
  dsimp only
  rw [VisitBits.query_eq good.positive L j act,ok full good path j act,readEnds_eq]
  change edgesOf (Sheet.full u.ready act) = edgesOf (f j) ∧
    discardPrefix (accum (QueryBits.input L u j)) = (f j).s.bits ∧
    SlotBits.fromGraph b (items (items (QueryBits.input L u j))) = DialBits.ranges (f j).slots (f j).H
  rw [(tables j act).2]
  refine ⟨rfl,?_,?_⟩
  · rw [QueryBits.input,accum_pack,discardPrefix_pairBits]
    rfl
  · rw [QueryBits.input,items_pack,items_pack,SlotBits.fromGraph_eq]
    rfl
end

end Polylog.Exact.ReadBits
