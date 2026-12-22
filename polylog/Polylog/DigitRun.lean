import Polylog.TinyRun

/-! The joint history starts at clock zero. The final row of the trimmed observation list still has the full current domain. -/

namespace Polylog.Exact.DigitBits
open Compile Shared.LP Work Fund Fund.Sheet Anchor
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open ScaleInput (node)
open WordList.Fold
open Fund.Packed (axes bufferWord capture)
open LevelBits (initial initial_eq initial_machine vectorWord)
open LevelBits (finalWord finalWord_eq finalWord_machine roster roster_eq roster_machine)
open TrackBits (observations observations_eq observations_machine)
open SupplyBits (config view)
open ScaleInput (node_injective add add_eq prod prod_eq)
open BinaryArithmetic (value value_bits)
attribute [local irreducible] Model.run jointAnswer Samples.offset
attribute [local instance] OldBits.planHard

section
theorem difference {V : Type} [LinearOrder V] [Fintype V] (b : ℕ) (z : ℚ) (L : ℕ)
    (now : ℚ) (s : Finset V) :
    let d := Motion.allowance b z L
    SupplyBits.indexOf (TrackBits.settings b z L) (BinaryRational.encode 0)
      (pairBits (BinaryRational.encode now,setKey node s)) =
      (Motion.stamp d b now s.card - Motion.stamp d b 0 0).bits := by
  simp only [SupplyBits.indexOf,TrackBits.settings,items_pack,context_pack,accum_pack,
    extractPrefix_pairBits,discardPrefix_pairBits,EpochBits.delta_eq,card_eq]
  have zero := EpochBits.mark_eq (Motion.allowance b z L) b 0 0
  rw [Nat.cast_zero] at zero
  rw [zero,EpochBits.mark_eq,EventBits.elapsed,value_bits,value_bits]

noncomputable def lastObs (data : Word) :=
  let src := extractPrefix data
  finalWord (observations (context src) (accum src))

noncomputable def lastObs_machine : PolyComputes lastObs :=
  let src := extractPrefix_computes
  let m := after (observations_machine (after src context_computes) (after src accum_computes))
    finalWord_machine
  m

variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} [DecidableRel P.G.hard] {h : D.Ready A r P}
    {j : ℕ} (a : D.active A r j)

theorem lastObs_eq (all : P.G.verts = Finset.univ) :
    lastObs (FeeBits.report h a) =
      pairBits (BinaryRational.encode ((solved h a).stream.clock (solved h a).N),
        setKey node r.Y) := by
  have last : (D.raw A r j).Y (D.raw A r j).N = r.Y := (h.current j a).last
  simp only [lastObs,FeeBits.report,LevelBits.saved,extractPrefix_pairBits,
    context_pack,accum_pack,observations_eq _ (base h j) (h.scene j a) all,
    finalWord_eq,EpochBits.observation,Samples.last_set,last,solved,selected,dite_eq_left a]
  rfl
end

/-! The joint index uses the tuned width. The outer index is already present in the supplier view. -/

section
noncomputable def jointIndex (src data : Word) :=
  let raw := SupplyBits.tune (items src) (context src)
  SupplyBits.indexOf (TrackBits.makeParams raw) (BinaryRational.encode 0) (lastObs data)

noncomputable def jointIndex_machine {f g : Word → Word}
    (src : PolyComputes f) (data : PolyComputes g) :
    PolyComputes (fun x => jointIndex (f x) (g x)) :=
  let raw := SupplyBits.tune_machine (after src items_computes) (after src context_computes)
  SupplyBits.indexOf_machine (after raw TrackBits.makeParams_machine)
    (const_computes (BinaryRational.encode 0)) (after data lastObs_machine)

noncomputable def outerIndex (arg : Word) :=
  let xs := vertices (items (items arg))
  let src := context arg
  items (SupplyBits.scan xs (items src) (accum src))

noncomputable def outerIndex_machine : PolyComputes outerIndex :=
  let xs := after (after items_computes items_computes) vertices_machine
  let src := context_computes
  let m := after (SupplyBits.scan_machine xs (after src items_computes) (after src accum_computes))
    items_computes
  m

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {r : Request V} {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

theorem jointIndex_eq (all : G.verts = Finset.univ) (L : EventLog V) (j : ℕ)
    (a : u.data.active (chooseScale G.verts.card b) r j) :
    jointIndex (context (QueryBits.input L u j)) (FeeBits.report u.ready a) =
      ((u.data.frame (chooseScale G.verts.card b)).index (chooseScale G.verts.card b) j
        (inner u.ready a)).bits := by
  dsimp only [jointIndex]
  rw [QueryBits.input,context_pack,items_pack,context_pack,config,
    SupplyBits.tune_eq,TrackBits.makeParams_eq,lastObs_eq a all,difference]
  rfl

theorem outerIndex_eq (all : G.verts = Finset.univ) (L : EventLog V) (j : ℕ) :
    outerIndex (QueryBits.input L u j) =
      ((u.data.frame (chooseScale G.verts.card b)).index (chooseScale G.verts.card b) j
        (u.data.reading r j)).bits := by
  have verts := (vertices_eq node G).trans (congrArg (setKey node) all)
  simp only [outerIndex,QueryBits.input,items_pack,context_pack,accum_pack,verts,
    SupplyBits.scan_eq,SupplyBits.view]
end

/-! The roster uses the original global pair order. Look up the recovered pair using an injective code on the pair subtype. The slot is already present in the ticket. -/

section
noncomputable def rank (data key : Word) :=
  let ids := context (roster (context (extractPrefix data)))
  JointBits.index key ids

noncomputable def rank_machine {f g : Word → Word}
    (data : PolyComputes f) (key : PolyComputes g) :
    PolyComputes (fun x => rank (f x) (g x)) :=
  let seq := after (first data) context_computes
  JointBits.index_machine key (after (after seq roster_machine) context_computes)

variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} [DecidableRel P.G.hard] {h : D.Ready A r P}
    {j : ℕ} (a : D.active A r j)

theorem rank_eq (all : P.G.verts = Finset.univ) (q : Pair h (j := j)) :
    rank (FeeBits.report h a) (duo node node q.val) =
      (((base h j).pairOrder ((D.schedule A r).scene r j)).idxOf q).bits := by
  let c : Pair h (j := j) → Word := fun i => duo node node i.val
  have inj : Function.Injective c := by
    intro i k eq
    exact Subtype.ext (duo_injection node_injective node_injective eq)
  simp only [rank,FeeBits.report,LevelBits.saved,extractPrefix_pairBits,
    context_pack,roster_eq _ (base h j) (h.scene j a) all,LevelBits.info,listKey,List.map_map]
  exact JointBits.index_eq c inj ((base h j).covers (h.scene j a) q)

def slot (t : Word) := discardPrefix (discardPrefix (BindBits.fields t))

noncomputable def slot_machine : PolyComputes slot :=
  second (second BindBits.fields_machine)

omit [DecidableRel P.G.hard] in
theorem slot_eq (w : Window h j) : slot (BindBits.ticket w) = w.index.bits := by
  simp only [slot,BindBits.fields,BindBits.ticket,EmitBits.code,EmitBits.wrap,
    List.tail_cons,discardPrefix_pairBits]
end

/-! Branch zero is reserved for old tickets. A window uses one plus its pair rank times the slot count plus its actual slot. -/

section
def number (p q w : Word) := add (Nat.bits 1) (add (prod q p) w)

noncomputable def number_machine {a b d : Word → Word} (p : PolyComputes a)
    (q : PolyComputes b) (w : PolyComputes d) :
    PolyComputes (fun x => number (a x) (b x) (d x)) :=
  NatOps.add (const_computes (Nat.bits 1)) (NatOps.add (NatOps.mul q p) w)

theorem number_eq (p q w : ℕ) :
    number p.bits q.bits w.bits = (1 + (q*p+w)).bits := by
  rw [number,prod_eq,add_eq,add_eq]

noncomputable def branch (b : ℕ) (arg data t : Word) :=
  if t.head?.getD false then
    let key := discardPrefix (BindBits.tag b arg data t)
    number (context (context arg)) (rank data key) (slot t)
  else Nat.bits 0

noncomputable def branch_machine (b : ℕ) (hb : 0 < b) {f g i : Word → Word}
    (arg : PolyComputes f) (data : PolyComputes g) (t : PolyComputes i) :
    PolyComputes (fun x => branch b (f x) (g x) (i x)) :=
  let key := second (BindBits.tag_machine b hb arg data t)
  let p := after (after arg context_computes) context_computes
  (after t head_computes).cond
    (number_machine p (rank_machine data key) (after t slot_machine))
    (const_computes (Nat.bits 0))

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {r : Request V} {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

attribute [local irreducible] number rank slot BindBits.tag in
theorem branch_eq (all : G.verts = Finset.univ) (L : EventLog V) (j : ℕ)
    (a : u.data.active (chooseScale G.verts.card b) r j) (w : Window u.ready j) :
    branch b (QueryBits.input L u j) (FeeBits.report u.ready a) (BindBits.ticket w) =
      (w.digit a).branch.bits := by
  let arg := QueryBits.input L u j
  let data := FeeBits.report u.ready a
  change number (context (context arg))
    (rank data (discardPrefix (BindBits.tag b arg data (BindBits.ticket w))))
    (slot (BindBits.ticket w)) = _
  dsimp only [arg,data]
  rw [BindBits.tag_eq all L j a w,WindowBits.windowTag,WindowBits.tag,discardPrefix_pairBits,
    rank_eq a all,slot_eq]
  rw [QueryBits.input,context_pack,context_pack,number_eq]
  rfl
end

/-! Combine the two actual clock readings with the level and branch. No route digit is supplied by the caller. -/

section
noncomputable def digit (b : ℕ) (arg data t : Word) :=
  pairBits (VisitBits.level t,pairBits (outerIndex arg,
    pairBits (jointIndex (context arg) data,branch b arg data t)))

noncomputable def digit_machine (b : ℕ) (hb : 0 < b) {f g i : Word → Word}
    (arg : PolyComputes f) (data : PolyComputes g) (t : PolyComputes i) :
    PolyComputes (fun x => digit b (f x) (g x) (i x)) :=
  let clock := jointIndex_machine (after arg context_computes) data
  (after t VisitBits.level_machine).pair ((after arg outerIndex_machine).pair
    (clock.pair (branch_machine b hb arg data t)))

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {r : Request V} {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

theorem digit_old (all : G.verts = Finset.univ) (L : EventLog V) (j : ℕ)
    (a : u.data.active (chooseScale G.verts.card b) r j) :
    digit b (QueryBits.input L u j) (FeeBits.report u.ready a)
      (EmitBits.code (Ticket.old (V := V) j)) = EventBits.digit (oldDigit u.ready a) := by
  rw [digit,outerIndex_eq all,jointIndex_eq all L j a]
  rfl

theorem digit_window (all : G.verts = Finset.univ) (L : EventLog V) (j : ℕ)
    (a : u.data.active (chooseScale G.verts.card b) r j) (w : Window u.ready j) :
    digit b (QueryBits.input L u j) (FeeBits.report u.ready a) (BindBits.ticket w) =
      EventBits.digit (w.digit a) := by
  rw [digit,outerIndex_eq all,jointIndex_eq all L j a,branch_eq all L j a w,
    BindBits.ticket,VisitBits.level_eq]
  rfl
end

end Polylog.Exact.DigitBits
