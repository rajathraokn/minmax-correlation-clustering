import Polylog.ElectRun

/-! Reuse the threshold program on twice the capacity. It returns the full density threshold, including when the supplied capacity is zero. -/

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
open ProbeBits (data leQ leQ_eq leQ_machine and_machine)
open JointBits (scale scale_machine scale_eq)

section
def needed (k : Word) :=
  BinaryRational.natWords (TrackBits.threshold (ScaleInput.add k k))

noncomputable def needed_machine : PolyComputes needed :=
  let t := after (NatOps.add id_computes id_computes) TrackBits.threshold_machine
  let m := after t BinaryRational.natWords_computes
  m

theorem needed_eq (k : ℕ) :
    needed k.bits = BinaryRational.encode (Quota.density k) := by
  have eq : Quota.threshold (k+k) = Quota.density k := by
    unfold Quota.threshold Quota.density
    omega
  rw [needed,ScaleInput.add_eq,TrackBits.threshold_eq,eq,BinaryRational.natWords_bits]

noncomputable def snapshot {V : Type} [LinearOrder V] [Fintype V] (F : Scene V) (s : ℕ) :=
  pack (pack (data node F.d₀) (setKey node F.Y₀) (BinaryRational.encode F.ρ))
    (pack (data node F.d) (setKey node F.Y) (BinaryRational.encode F.h))
    (pairBits (setKey node F.anchors,BinaryRational.encode s))

noncomputable def finalData (prior : Word) :=
  discardPrefix (discardPrefix (finalWord (accum prior)))

noncomputable def finalData_machine : PolyComputes finalData :=
  second (second (after accum_computes finalWord_machine))

noncomputable def finalDomain (xs prior : Word) :=
  SupplyBits.domainAt (pairBits (xs,finalWord (accum prior)))

noncomputable def finalDomain_machine {a b : Word → Word} (xs : PolyComputes a) (p : PolyComputes b) :
    PolyComputes (fun w => finalDomain (a w) (b w)) :=
  after (xs.pair (after (after p accum_computes) finalWord_machine)) SupplyBits.domainAt_machine

section
variable {V : Type} [LinearOrder V] [Fintype V] (D : Sheet V) (A : Scale)
    (r : Request V) (j : ℕ)

theorem finalData_eq :
    finalData (SupplyBits.view D A r j) = JointBits.metric ((D.schedule A r).scene r j).d := by
  rw [finalData,SupplyBits.view,accum_pack,SupplyBits.rowsOf,finalWord_eq,SupplyBits.row_eq,
    discardPrefix_pairBits,discardPrefix_pairBits]
  rfl

theorem finalDomain_eq :
    finalDomain (setKey node (Finset.univ : Finset V)) (SupplyBits.view D A r j) =
      setKey node ((D.schedule A r).scene r j).Y := by
  rw [finalDomain,SupplyBits.view,accum_pack,SupplyBits.rowsOf,finalWord_eq,
    SupplyBits.domainAt_eq]
  rfl
end
end

/-! Use both endpoints of the same epoch for every candidate. Their matrices include all vertices of the input. -/

section
noncomputable def panel (xs raw prior cap : Word) :=
  let base := pack (ProbeBits.matrix xs (SupplyBits.firstData prior))
    (LevelBits.initial (context prior)) (context raw)
  let current := pack (ProbeBits.matrix xs (finalData prior))
    (finalDomain xs prior) (needed (items raw))
  pack base current (pairBits (ProbeBits.locate xs raw prior,BinaryRational.natWords cap))

noncomputable def panel_machine {a b c d : Word → Word} (xs : PolyComputes a)
    (raw : PolyComputes b) (p : PolyComputes c) (cap : PolyComputes d) :
    PolyComputes (fun w => panel (a w) (b w) (c w) (d w)) :=
  let m := ProbeBits.matrix_machine xs (after p SupplyBits.firstData_machine)
  let y := after (after p context_computes) LevelBits.initial_machine
  let base := pack_computes m y (after raw context_computes)
  let m' := ProbeBits.matrix_machine xs (after p finalData_machine)
  let now := pack_computes m' (finalDomain_machine xs p) (after (after raw items_computes) needed_machine)
  let cs := ProbeBits.locate_machine xs raw p
  pack_computes base now (cs.pair (after cap BinaryRational.natWords_computes))

theorem panel_eq {V : Type} [LinearOrder V] [Fintype V] (D : Sheet V) (A : Scale)
    (r : Request V) (j s : ℕ) :
    panel (setKey node (Finset.univ : Finset V)) (SupplyBits.config D A r j)
      (SupplyBits.view D A r j) s.bits = snapshot ((D.schedule A r).scene r j) s := by
  simp only [panel,SupplyBits.firstData_eq,SupplyBits.firstDomain_eq,finalData_eq,
    finalDomain_eq,ProbeBits.locate_eq,BinaryRational.natWords_bits]
  simp only [SupplyBits.config,TrackBits.rawParams,items_pack,context_pack,needed_eq]
  rfl

noncomputable def readPanel (arg : Word) :=
  let xs := vertices (items (items arg))
  let raw := items (context arg)
  let prior := SupplyBits.scan xs raw (accum (context arg))
  panel xs raw prior (discardPrefix (accum arg))

noncomputable def readPanel_machine : PolyComputes readPanel :=
  let xs := after (after items_computes items_computes) vertices_machine
  let raw := after context_computes items_computes
  let prior := SupplyBits.scan_machine xs raw (after context_computes accum_computes)
  panel_machine xs raw prior (second accum_computes)
end

/-! A successful page supplies exactly the current scene and level capacity to the tests. No ticket extraction is needed to reconstruct them. -/

section
noncomputable def panelAt (b : ℕ) (data j : Word) :=
  readPanel (VisitBits.query b data j)

noncomputable def panelAt_machine (b : ℕ) (hb : 0 < b) {a c : Word → Word}
    (m : PolyComputes a) (j : PolyComputes c) :
    PolyComputes (fun w => panelAt b (a w) (c w)) :=
  after (VisitBits.query_machine b hb m j) readPanel_machine

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    {D : Page V}

theorem readPanel_eq (full : G.verts = Finset.univ) (L : EventLog V) (j : ℕ) :
    readPanel (QueryBits.input L u j) =
      let C := u.data.schedule (chooseScale G.verts.card b) r
      snapshot (C.scene r j) (C.s j) := by
  have xs := (vertices_eq node G).trans (congrArg (setKey node) full)
  simp only [readPanel,QueryBits.input,items_pack,context_pack,accum_pack,
    discardPrefix_pairBits,xs,SupplyBits.scan_eq,panel_eq]
  rfl

theorem panelAt_eq (full : G.verts = Finset.univ) (good : Compute.Good G b k L)
    (done : (source u.ready).prepare = .ok D) (j : ℕ) (live : D.T.active j) :
    panelAt b (desc L u) j.bits = snapshot (D.T.F j) (D.T.s j) := by
  obtain ⟨f,rfl,_⟩ := Sheet.prepared u.ready done
  have act : u.data.active (chooseScale G.verts.card b) r j := live
  rw [panelAt,VisitBits.query_eq good.positive L j act,readPanel_eq full]
  rfl
end

end Polylog.Exact.ReadBits
