import Polylog.OwnerRun

/-! Project the final untrimmed solver input. Repair at the empty header and remove that header again. The saved suffix is exact for every supplier domain. -/

namespace Polylog.Exact.PatchBits
open Compile Work Fund Shared.LP Anchor Fund.Sheet
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open EventBits (owner digit route triple journal readLatest readLatest_eq)
open ScaleInput (node)
open LevelBits (finalWord finalWord_eq finalWord_machine)
open VisitBits (desc)
open JointBits (expandInput expandInput_machine expandInput_eq source)
attribute [local instance] FlatNet.formHard
attribute [local irreducible] Lookup.pick Reader.walk Model.run jointAnswer Samples.offset

section
def lastInput (w : Word) :=
  let seq := discardPrefix w
  expandInput (pairBits (extractPrefix seq,finalWord (discardPrefix seq)))

noncomputable def lastInput_machine : PolyComputes lastInput :=
  let seq := discardPrefix_computes
  let m := after ((first seq).pair (after (second seq) finalWord_machine)) expandInput_machine
  m

variable {V : Type} [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V}
    [DecidableRel G.hard] {B : ℚ} (S : Samples V) (t : Table V) (p : F.Valid G B)

theorem lastInput_eq (l : ℕ) :
    lastInput (TrackBits.input S t p l) =
      JointBits.source node (duo node node) (t.form p) (S.Y S.N) (t.pairOrder F)
        (S.nets t F S.N) := by
  dsimp only [lastInput]
  rw [TrackBits.input,discardPrefix_pairBits,JointBits.sequenceInput,
    extractPrefix_pairBits,discardPrefix_pairBits,finalWord_eq,expandInput_eq]

theorem replace_eq (full : G.verts = Finset.univ) (P : Shared.Net V) (l : ℕ) :
    WordList.tail (FlatNet.commit (lastInput (TrackBits.input S t p l))
      (FlatNet.chunk node ∅ P)) =
        EventBits.suffix node (t.repair p (S.Y S.N) (S.nets t F S.N) P) := by
  rw [lastInput_eq,FlatNet.repair_eq t p full]
  rfl
end

/-! Reuse the query pipeline only up to the expansion of its inputs. No solver call is needed to reconstruct the failed row. -/

section
noncomputable def material (b : ℕ) (w j : Word) :=
  EventBits.expand (SupplyBits.prepare (QueryBits.prepareLevel (VisitBits.query b w j)))

noncomputable def material_machine (b : ℕ) (hb : 0 < b) {a c : Word → Word}
    (w : PolyComputes a) (j : PolyComputes c) :
    PolyComputes (fun x => material b (a x) (c x)) :=
  let raw := after (VisitBits.query_machine b hb w j) QueryBits.prepareLevel_machine
  after (after raw SupplyBits.prepare_machine) EventBits.expand_machine

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

theorem material_eq (hb : 0 < b) (full : G.verts = Finset.univ) (path : Track G b k L x a r u)
    (j : ℕ) (live : u.data.active (chooseScale G.verts.card b) r j) :
    material b (desc L u) j.bits =
      TrackBits.input (G := G) (u.data.raw (chooseScale G.verts.card b) r j)
        (base u.ready j) (u.ready.scene j live) (chooseScale G.verts.card b).L := by
  rw [material,VisitBits.query_eq hb L j live,QueryBits.prepareLevel_eq (u := u) full L j live,
    SupplyBits.prepare_eq (u := u) full L j live,EventBits.reached_eq path j live]

noncomputable def supplier (b : ℕ) (w : Word) :=
  OwnerBits.supplier b (items (items w)) (accum (items w))

noncomputable def supplier_machine (b : ℕ) (hb : 0 < b) : PolyComputes (supplier b) :=
  OwnerBits.supplier_machine b hb (after items_computes items_computes)
    (after items_computes accum_computes)

theorem supplier_eq (L : EventLog V) : supplier b (desc L u) = owner u.owner := by
  simp only [supplier,desc,items_pack,accum_pack,OwnerBits.supplier_eq,Visit.owner]
end

/-! The supplier can serve a domain strictly larger than the request. Only its header-free suffix is stored, so a descriptor alone determines the update. -/

section
noncomputable def save (b : ℕ) (w j : Word) :=
  let log := accum w
  let key := supplier b w
  let prev := readLatest [] key log
  let new := FlatNet.commit (lastInput (material b w j)) prev
  WordList.cons (pairBits (key,WordList.tail new)) log

noncomputable def save_machine (b : ℕ) (hb : 0 < b) {a c : Word → Word}
    (w : PolyComputes a) (j : PolyComputes c) :
    PolyComputes (fun x => save b (a x) (c x)) :=
  let log := after w accum_computes
  let key := after w (supplier_machine b hb)
  let prev := EventBits.readLatest_machine (const_computes []) key log
  let last := after (material_machine b hb w j) lastInput_machine
  let new := FlatNet.commit_machine last prev
  WordList.cons_computes (key.pair (after new WordList.tail_computes)) log

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

theorem save_eq (hb : 0 < b) (full : G.verts = Finset.univ) (path : Track G b k L x a r u)
    (j : ℕ) (live : u.data.active (chooseScale G.verts.card b) r j) :
    save b (desc L u) j.bits = journal node (L.save u.owner (u.patch j)) := by
  have log : accum (desc L u) = journal node L := accum_pack _ _ _
  have prev : readLatest [] (owner u.owner) (journal node L) = FlatNet.chunk node ∅ u.tree := by
    rw [path.supported.loc.latest]
    have no : setKey node (∅ : Finset V) = [] := by simp [setKey,listKey]; rfl
    rw [← no,readLatest_eq]
  dsimp only [save]
  rw [log,supplier_eq,prev,material_eq hb full path j live]
  have patch := replace_eq (G := G) (u.data.raw (chooseScale G.verts.card b) r j)
    (base u.ready j) (u.ready.scene j live) full u.tree (chooseScale G.verts.card b).L
  rw [patch]
  rw [Visit.patch,dite_eq_left live]
  rfl
end

end Polylog.Exact.PatchBits
