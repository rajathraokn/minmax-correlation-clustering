import Polylog.AdmitRun

/-! A successful search certifies the local count and anchor tests. In the corresponding grouped list the retained fiber is exactly the original opponent order. -/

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
attribute [local irreducible] Shared.LP.jointAnswer QueryBits.prepareLevel Samples.offset

section
theorem chosen_eligible {V : Type} [LinearOrder V] {T : Anchor.Series V}
    {Z : Finset V} {j : ℕ} {x c : V} (choice : T.select Z = some (j,x,c)) :
    T.Eligible Z j x c :=
  (T.check_iff Z j x c).mp (List.find?_some choice)

theorem read_chosen {V : Type} [LinearOrder V] [Fintype V] {F : Scene V}
    {G : Graph V} {q : ℚ} (p : F.Valid G q) (nd : F.order.Nodup)
    (T : Anchor.Table V) (c : V) (hc : c ∈ F.anchors) (small : (F.localSet c).card ≤ T.s) :
    OppBits.read (EmitBits.names F T) (node c) = listKey node (opponents F c) := by
  have mem : c ∈ (F.order.filter (IssueBits.keep F T)).dedup := by
    refine List.mem_dedup.mpr (List.mem_filter.mpr ⟨(p.ord c).mpr (p.info hc).1,?_⟩)
    exact decide_eq_true ⟨hc,small⟩
  rw [EmitBits.names,OppBits.read_eq,OppBits.matching_eq F T nd c mem]
end

/-! Reuse the names from the stored query templates. No extra matrix or enumeration of all vertex pairs is needed. -/

section
noncomputable def opponentsIn (arg c : Word) :=
  let ts := discardPrefix (accum (QueryBits.prepareLevel arg))
  OppBits.read (walk SparseBits.name [] ts) c

noncomputable def opponentsIn_machine {a b : Word → Word}
    (arg : PolyComputes a) (c : PolyComputes b) :
    PolyComputes (fun w => opponentsIn (a w) (b w)) :=
  let ts := second (after (after arg QueryBits.prepareLevel_machine) accum_computes)
  OppBits.read_machine (walk_machine SparseBits.name_machine (const_computes []) ts) c

noncomputable def opponentsAt (b : ℕ) (data j c : Word) :=
  opponentsIn (VisitBits.query b data j) c

noncomputable def opponentsAt_machine (b : ℕ) (hb : 0 < b) {a d e : Word → Word}
    (data : PolyComputes a) (j : PolyComputes d) (c : PolyComputes e) :
    PolyComputes (fun w => opponentsAt b (a w) (d w) (e w)) :=
  opponentsIn_machine (VisitBits.query_machine b hb data j) c
end

/-! The chosen center gives the exact opponent list. A selection proof suffices even for an arbitrary current domain. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    {D : Page V} {j : ℕ} {Z : Finset V} {x c : V}

theorem opponentsAt_eq (full : G.verts = Finset.univ) (good : Compute.Good G b k L)
    (done : (source u.ready).prepare = .ok D)
    (choice : D.T.select Z = some (j,x,c)) :
    opponentsAt b (desc L u) j.bits (node c) = listKey node (opponents (D.T.F j) c) := by
  obtain ⟨f,rfl,_⟩ := Sheet.prepared u.ready done
  have pick := chosen_eligible choice
  let A := chooseScale G.verts.card b
  let F := (u.data.schedule A r).scene r j
  have live : u.data.active A r j := pick.live
  have valid : F.Valid G (k / Units.den G) := u.ready.scene j live
  have nd : F.order.Nodup := Finset.sort_nodup ..
  rw [opponentsAt,VisitBits.query_eq good.positive L j live,opponentsIn,
    QueryBits.prepareLevel_eq (u := u) full L j live]
  simp only [SupplyBits.input,accum_pack,discardPrefix_pairBits]
  rw [EmitBits.extract_names (Sheet.base u.ready j) valid]
  exact read_chosen valid nd (Sheet.base u.ready j) c pick.anchor pick.count
end

end Polylog.Exact.ReadBits
