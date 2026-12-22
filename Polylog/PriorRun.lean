import Polylog.PieceRun

/-! Read the last domain before asking whether the level has a ticket. Growth removes the intersection with the ambient request. No inclusion of the input subset in the request is needed. -/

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

section
noncomputable def lastSet (xs buf : Word) :=
  SupplyBits.domainAt (pairBits (xs,finalWord (discardPrefix buf)))

noncomputable def lastSet_machine {a b : Word → Word} (xs : PolyComputes a) (buf : PolyComputes b) :
    PolyComputes (fun w => lastSet (a w) (b w)) :=
  after (xs.pair (after (second buf) finalWord_machine)) SupplyBits.domainAt_machine

section
variable {V : Type} [LinearOrder V] [Fintype V]

theorem lastSet_eq (t : Tape V) :
    lastSet (setKey node (Finset.univ : Finset V)) (bufferWord (capture t)) =
      setKey node (t.Y t.N) := by
  rw [lastSet,TrackBits.buffer_entries,finalWord_eq,SupplyBits.domainAt_eq]

theorem prior_set {S : Sheet V} {A : Scale} {P : Plan V} {r : Request V} {D : Page V}
    (h : S.Ready A r P) (done : (source h).prepare = .ok D)
    {j : ℕ} (a : S.active A r j) :
    (oldTape h a).Y (oldTape h a).N = (D.A j).exceptions (D.T.F j) := by
  obtain ⟨f,rfl,tables⟩ := Sheet.prepared h done
  let C := S.schedule A r
  let F := C.scene r j
  have cur := h.current j a
  have grow : F.Y₀ ⊆ F.Y := cur.feed.grows 0 (C.old j).N (Nat.zero_le _) le_rfl
  have sub : (Sheet.full h a).exceptions F ⊆ r.Y := by
    have e : F.Y = r.Y := cur.last
    rw [← e]
    exact (Sheet.full h a).inside F grow cur.inside
  rw [oldTape_last]
  change (Sheet.full h a).exceptions F ∩ r.Y = (f j).exceptions F
  rw [(tables j a).2,Finset.inter_eq_left.mpr sub]
end

noncomputable def inRow (w : Word) :=
  !(Agree.absent (pairBits (discardPrefix w,extractPrefix w)))

noncomputable def commonSet (xs ys : Word) := sieve inRow ys xs

noncomputable def commonSet_machine {a b : Word → Word} (m : PolyComputes a) (n : PolyComputes b) :
    PolyComputes (fun w => commonSet (a w) (b w)) :=
  sieve_machine (f := inRow) OldBits.bit_machine n m

theorem commonSet_eq {V : Type} [LinearOrder V] [Fintype V] (U E : Finset V) :
    commonSet (setKey node U) (setKey node E) = setKey node (U ∩ E) := by
  rw [commonSet,← Finset.filter_mem_eq_inter]
  apply ProbeBits.sieve_set
  intro v _
  simp [inRow,extractPrefix_pairBits,discardPrefix_pairBits,setKey,
    FeeBits.absent_set node node_injective,Finset.mem_sort]
end

/-! For every live level the entry consists of the ticket tag and the ordered intersection. This specification includes levels that produce no recursive call. -/

section
noncomputable def oldEntry (b : ℕ) (read : Word → Word) (w : Word) :=
  let env := extractPrefix w
  let data := extractPrefix env
  let j := discardPrefix w
  let xs := vertices (items (items data))
  let buf := read (VisitBits.query b data j)
  pairBits (false :: j,commonSet (discardPrefix env) (lastSet xs buf))

noncomputable def oldEntry_machine (b : ℕ) (hb : 0 < b) {read : Word → Word}
    (m : PolyComputes read) : PolyComputes (oldEntry b read) :=
  let data := first extractPrefix_computes
  let xs := after (after (after data items_computes) items_computes) vertices_machine
  let buf := after (VisitBits.query_machine b hb data discardPrefix_computes) m
  (Compile.prepend false discardPrefix_computes).pair
    (commonSet_machine (second extractPrefix_computes) (lastSet_machine xs buf))

def OldEntries (b : ℕ) (make : Word → Word) : Prop :=
  ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r} {D : Page V},
    G.verts = Finset.univ → Compute.Good G b k L → Track G b k L x a r u →
    (source u.ready).prepare = .ok D → ∀ (U : Finset V) (j : ℕ), D.T.active j →
    make (pairBits (pairBits (desc L u,setKey node U),j.bits)) =
      pairBits (EmitBits.code (Ticket.old (V := V) j),setKey node ((Blueprint.blank D).domain U j))

theorem uniform_entries (b : ℕ) (hb : 0 < b) :
    ∃ make : Word → Word, Nonempty (PolyComputes make) ∧ OldEntries b make := by
  obtain ⟨read,⟨m⟩,ok⟩ := OldBits.uniform_old b hb
  refine ⟨oldEntry b read,⟨oldEntry_machine b hb m⟩,?_⟩
  intro V ord ft G rel k L x a r u D full good path done U j live
  have act : u.data.active (chooseScale G.verts.card b) r j := by
    obtain ⟨f,rfl,_⟩ := Sheet.prepared u.ready done
    exact live
  have xs : vertices (items (items (desc L u))) = setKey node (Finset.univ : Finset V) := by
    simp only [desc,items_pack,vertices_eq]
    exact congrArg (setKey node) full
  dsimp only [oldEntry]
  simp only [extractPrefix_pairBits,discardPrefix_pairBits,
    xs,VisitBits.query_eq good.positive L j act,ok full good path j act,lastSet_eq,
    prior_set u.ready done act,commonSet_eq]
  rfl
end

/-! Filter the live levels by nonempty domain before dispatch. The order and multiplicities are those of the original extraction list. -/

section
def priorLevels {V : Type} [LinearOrder V] (D : Page V) :=
  (List.range (D.T.m+1)).filter fun j => decide (D.T.active j)

noncomputable def liveKeys (b : ℕ) (data : Word) :=
  ActiveBits.schedule b (items (items data)) (accum (items data))

noncomputable def liveKeys_machine (b : ℕ) {a : Word → Word} (m : PolyComputes a) :
    PolyComputes (fun w => liveKeys b (a w)) :=
  let env := after m items_computes
  ActiveBits.schedule_machine b (after env items_computes) (after env accum_computes)

def hasDomain (make : Word → Word) (w : Word) := !(decide (discardPrefix (make w) = []))

noncomputable def hasDomain_machine {make : Word → Word} (m : PolyComputes make) :
    PolyComputes (fun w => [hasDomain make w]) :=
  FeeBits.not_machine (after (second m) isEmpty_computes)

noncomputable def oldKeys (b : ℕ) (make : Word → Word) (env : Word) :=
  sieve (hasDomain make) env (liveKeys b (extractPrefix env))

noncomputable def oldKeys_machine (b : ℕ) {make a : Word → Word} (m : PolyComputes make)
    (env : PolyComputes a) : PolyComputes (fun w => oldKeys b make (a w)) :=
  sieve_machine (hasDomain_machine m) env (liveKeys_machine b (first env))

section
variable {V : Type} [LinearOrder V] (D : Page V) (U : Finset V)

theorem prior_filter :
    (priorLevels D).filter (fun j => decide (0 < ((Blueprint.blank D).domain U j).card)) =
      (Blueprint.blank D).oldList U := by
  rw [priorLevels,List.filter_filter,Machine.oldList]
  change List.filter _ (List.range (D.T.m+1)) = List.filter _ (List.range (D.T.m+1))
  congr 1
  funext j
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true_iff]
  constructor
  · intro h
    exact decide_eq_true ⟨of_decide_eq_true h.2,of_decide_eq_true h.1⟩
  · intro h
    have e := of_decide_eq_true h
    exact ⟨decide_eq_true e.2,decide_eq_true e.1⟩
end

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    {D : Page V}

theorem liveKeys_eq (good : Compute.Good G b k L) (done : (source u.ready).prepare = .ok D) :
    liveKeys b (desc L u) = listKey Nat.bits (priorLevels D) := by
  obtain ⟨f,rfl,_⟩ := Sheet.prepared u.ready done
  simp only [liveKeys,desc,items_pack,accum_pack]
  exact ActiveBits.schedule_eq (u := u) good.positive

variable {make : Word → Word} (ok : OldEntries b make) (full : G.verts = Finset.univ)
    (good : Compute.Good G b k L) (path : Track G b k L x a r u)
    (done : (source u.ready).prepare = .ok D) (U : Finset V)
include ok full good path done

theorem oldKeys_eq :
    oldKeys b make (pairBits (desc L u,setKey node U)) =
      listKey Nat.bits ((Blueprint.blank D).oldList U) := by
  rw [oldKeys,extractPrefix_pairBits,liveKeys_eq good done,← prior_filter]
  apply sieve_eq
  intro j hj
  have act : D.T.active j := of_decide_eq_true (List.mem_filter.mp hj).2
  rw [hasDomain,ok full good path done U j act,discardPrefix_pairBits]
  apply Bool.eq_iff_iff.mpr
  simp [set_empty,Finset.card_pos,Finset.ne_empty_iff_nonempty]

theorem oldSupplies :
    Supplies Nat.bits Ticket.old ((Blueprint.blank D).domain U) make
      (pairBits (desc L u,setKey node U)) ((Blueprint.blank D).oldList U) := by
  intro j hj
  have live : D.T.active j ∧ 0 < ((Blueprint.blank D).domain U j).card :=
    of_decide_eq_true (List.mem_filter.mp hj).2
  exact ok full good path done U j live.1
end

/-! The batch consumes exactly the old child replies. The default row comes from the ledger order, so missing levels read as zero vectors. -/

section
noncomputable def oldBatch (b : ℕ) (d make : Word → Word) (w : Word) :=
  let env := extractPrefix w
  let parent := items env
  let param := pairBits (discardPrefix parent,context env)
  dispatch d make (prepare b parent param) (oldKeys b make param) (accum env) (discardPrefix w)

noncomputable def oldBatch_machine (b : ℕ) (hb : 0 < b) {d make : Word → Word}
    (m : PolyComputes d) (f : PolyComputes make) : PolyComputes (oldBatch b d make) :=
  let parent := after extractPrefix_computes items_computes
  let param := (second parent).pair (after extractPrefix_computes context_computes)
  dispatch_machine m f (prepare_machine b hb parent param) (oldKeys_machine b f param)
    (after extractPrefix_computes accum_computes) discardPrefix_computes

theorem uniform_prior (b : ℕ) (hb : 0 < b) :
    ∃ old : Word → Word, Nonempty (PolyComputes old) ∧ OldReady b old := by
  obtain ⟨make,⟨f⟩,ok⟩ := uniform_entries b hb
  obtain ⟨d,⟨m⟩,issue⟩ := uniform_issue b hb
  refine ⟨oldBatch b d make,⟨oldBatch_machine b hb m f⟩,?_⟩
  intro V ord ft G rel k L x cap a r u D n pages U s full good path done children sub
  dsimp only
  intro bound
  let P := Machine.plan G b k
  let M := Replay.context P (Lookup.read (Lookup.pick G b k) L x) (Store.root G b k x) cap
  let B := Blueprint.blank D
  let q := fun j => Replay.send P n a D (.old j) (B.domain U j)
  let g := fun j => Bare.run P (pages (.old j)) (B.domain U j)
  let c := fun j => Tally.count P (pages (.old j)) (B.domain U j)
  have cover := Replay.gather_ok (M := M) (q := q) (g := g) (c := c)
    (fun j => Tally.grows_run P _ _)
    (fun j => children (.old j) _ (Finset.inter_subset_left.trans sub)) (B.oldList U) s bound
  have supply := oldSupplies ok full good path done U
  obtain ⟨rows,eq,read⟩ := dispatch_run (cap := cap) (s := s)
    (out := oldResult P D pages U s) issue full good path done supply n cover
  refine ⟨tableWord G Nat.bits s rows,?_,?_⟩
  · change Recorded G (oldResult P D pages U s) _
    rw [← eq]
    exact ⟨ledger_eq G Nat.bits s rows,fun i => read_eq G Nat.bits bits_injection i s rows⟩
  · apply read.congr
    intro t
    simp only [oldBatch,packet,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,
      context_pack,accum_pack,oldKeys_eq ok full good path done]

theorem uniform_with_move {b : ℕ} (hb : 0 < b) {f : Word → Word} (m : PolyComputes f)
    (step : MoveReady b f) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] (G : Graph V) [DecidableRel G.hard],
      run (graph (Induced.name G) G) = LabelBits.labels G (Induced.solveOn G b hb) := by
  obtain ⟨old,⟨a⟩,prior⟩ := uniform_prior b hb
  exact uniform_pieces hb a m prior step
end

end Polylog.Exact.ReadBits
