import Polylog.VisitRun

/-! A request is small precisely when the ordered pair scan finds no violation. Equality fails the strict test. Include the diagonal and permit an empty domain. -/

namespace Polylog.Exact.TinyBits
open Compile Shared.LP Work Fund Fund.Sheet Anchor
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open ScaleInput (node)
open WordList.Fold
open Fund.Packed (axes bufferWord capture)
open LevelBits (initial initial_eq initial_machine vectorWord)
open ScaleInput (node_injective)
open ProbeBits (data distance distance_machine distance_eq leQ leQ_machine leQ_eq)
open LevelBits (finalWord finalWord_eq finalWord_machine)
open Fund.Packed (entryWord)
open TrackBits (frame)
attribute [local irreducible] Model.run jointAnswer Samples.offset
attribute [local instance] OldBits.planHard

section
noncomputable def violation (x : Word) :=
  let env := extractPrefix x
  let pair := discardPrefix x
  leQ (discardPrefix env)
    (distance (extractPrefix env) (extractPrefix pair) (discardPrefix pair))

noncomputable def violation_machine : PolyComputes (fun x => [violation x]) :=
  let env := extractPrefix_computes
  let p := discardPrefix_computes
  leQ_machine (second env) (distance_machine (first env) (first p) (second p))

noncomputable def test (m y radius : Word) :=
  decide (WordList.Find.run violation (pairBits (pairBits (m,radius),cross y y)) = [])

noncomputable def test_machine {a b d : Word → Word}
    (m : PolyComputes a) (y : PolyComputes b) (radius : PolyComputes d) :
    PolyComputes (fun x => [test (a x) (b x) (d x)]) :=
  let args := (m.pair radius).pair (cross_machine y y)
  after (after args (WordList.Find.run_computes violation_machine)) isEmpty_computes

variable {V : Type} [LinearOrder V] [Fintype V] (r : Request V)

theorem violation_eq (u v : V) :
    violation (pairBits (pairBits (data node r.d,BinaryRational.encode r.τ),duo node node (u,v))) =
      decide (r.τ ≤ r.d u v) := by
  simp only [violation,duo,extractPrefix_pairBits,discardPrefix_pairBits,data,
    distance_eq node node_injective,leQ_eq]

theorem test_eq :
    test (data node r.d) (setKey node r.Y) (BinaryRational.encode r.τ) = decide r.small := by
  have none (o : Option Word) : WordList.Find.optionEncode o = [] ↔ o = none := by
    cases o <;> simp [WordList.Find.optionEncode]
  apply Bool.eq_iff_iff.mpr
  rw [test,decide_eq_true_eq,setKey,cross_eq,listKey,WordList.Find.run_encode,
    none,List.find?_eq_none,decide_eq_true_eq]
  constructor
  · intro test u hu v hv
    have mem : (u,v) ∈ r.Y.sort.product r.Y.sort :=
      List.mem_product.mpr ⟨(Finset.mem_sort ..).mpr hu,(Finset.mem_sort ..).mpr hv⟩
    have e := test _ (List.mem_map.mpr ⟨(u,v),mem,rfl⟩)
    rw [violation_eq] at e
    simpa using e
  · intro small x hx
    obtain ⟨⟨u,v⟩,mem,rfl⟩ := List.mem_map.mp hx
    have both := List.mem_product.mp mem
    simp only [Finset.mem_sort] at both
    rw [violation_eq]
    simpa using small u both.1 v both.2
end

/-! Recover the last row directly from the projected tape. Deciding whether to skip a child requires no witness that the child will be visited. -/

section
noncomputable def inspect (xs buf radius : Word) :=
  let row := finalWord (discardPrefix buf)
  let y := SupplyBits.domainAt (pairBits (xs,row))
  let m := ProbeBits.matrix xs (discardPrefix (discardPrefix row))
  test m y radius

noncomputable def inspect_machine {a b d : Word → Word}
    (xs : PolyComputes a) (buf : PolyComputes b) (radius : PolyComputes d) :
    PolyComputes (fun x => [inspect (a x) (b x) (d x)]) :=
  let row := after (second buf) finalWord_machine
  let y := after (xs.pair row) SupplyBits.domainAt_machine
  test_machine (ProbeBits.matrix_machine xs (second (second row))) y radius

variable {V : Type} [LinearOrder V] [Fintype V] (r : Request V) (t : Tape V)

theorem inspect_eq (last : t.Y t.N = r.Y) (point : (fun u v => t.f t.N (u,v)) = r.d) :
    inspect (setKey node (Finset.univ : Finset V)) (bufferWord (capture t)) (BinaryRational.encode r.τ) =
      decide r.small := by
  dsimp only [inspect]
  rw [TrackBits.buffer_entries,finalWord_eq,SupplyBits.domainAt_eq,SupplyBits.row_eq,
    discardPrefix_pairBits,discardPrefix_pairBits,last,point]
  exact test_eq r

variable {D : Sheet V} {A : Scale} {P : Plan V} {h : D.Ready A r P} {j : ℕ}
    (live : D.active A r j) (w : Window h j)

theorem inspect_old :
    inspect (setKey node (Finset.univ : Finset V)) (bufferWord (capture (oldTape h live)))
      (BinaryRational.encode (oldNeed h live).τ) = decide (oldNeed h live).small :=
  inspect_eq _ _ (oldTape_last h live) (oldTape_point h live)

theorem inspect_window :
    inspect (setKey node (Finset.univ : Finset V)) (bufferWord (capture (w.tape live)))
      (BinaryRational.encode (w.need live).τ) = decide (w.need live).small :=
  inspect_eq _ _ (w.last live) (w.point live)
end

/-! An old step shrinks the radius of the current level. A window step starts afresh at a quarter of the grid width, independently of the old radius. -/

section
open EpochBits (ratio ratio_machine ratio_eq)
open JointBits (scale scale_machine scale_eq)

def radius (arg ticket : Word) :=
  let src := context arg
  if ticket.head?.getD false then
    let grid := scale 12 (BinaryRational.natWords (context src))
    ratio (ratio (BinaryRational.encode 1) grid) (BinaryRational.encode 4)
  else
    ratio (scale (2^24) (context (items src))) (BinaryRational.encode 65536)

noncomputable def radius_machine {a b : Word → Word} (arg : PolyComputes a) (t : PolyComputes b) :
    PolyComputes (fun x => radius (a x) (b x)) :=
  let src := after arg context_computes
  let grid := scale_machine 12 (after (after src context_computes) BinaryRational.natWords_computes)
  let inv := ratio_machine (const_computes (BinaryRational.encode 1)) grid
  let z := after (after src items_computes) context_computes
  (after t head_computes).cond
    (ratio_machine inv (const_computes (BinaryRational.encode 4)))
    (ratio_machine (scale_machine (2^24) z) (const_computes (BinaryRational.encode 65536)))

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {r : Request V} {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

attribute [local irreducible] EpochBits.ratio scale BinaryRational.encode in
theorem radius_old (L : EventLog V) (j : ℕ)
    (live : u.data.active (chooseScale G.verts.card b) r j) :
    radius (QueryBits.input L u j) (EmitBits.code (Ticket.old (V := V) j)) =
      BinaryRational.encode (oldNeed u.ready live).τ := by
  let src := context (QueryBits.input L u j)
  change EpochBits.ratio (JointBits.scale (2^24) (context (items src))) (BinaryRational.encode 65536) = _
  dsimp only [src]
  rw [QueryBits.input,context_pack,items_pack,SupplyBits.config,TrackBits.rawParams,
    context_pack,scale_eq,EpochBits.ratio_eq]
  rfl

theorem radius_window (L : EventLog V) (j : ℕ)
    (live : u.data.active (chooseScale G.verts.card b) r j) (w : Window u.ready j) :
    radius (QueryBits.input L u j) (BindBits.ticket w) =
      BinaryRational.encode (w.need live).τ := by
  let src := context (QueryBits.input L u j)
  change ratio (ratio (BinaryRational.encode 1) (scale 12 (BinaryRational.natWords (context src))))
    (BinaryRational.encode 4) = _
  dsimp only [src]
  rw [QueryBits.input,context_pack,context_pack,BinaryRational.natWords_bits,
    scale_eq,EpochBits.ratio_eq,EpochBits.ratio_eq]
  rfl
end

/-! Generalize the decomposition in Visit.descend to properties of every issued request. In particular there is no non-smallness premise. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] {A : Scale} {P : Plan V}
    {r : Request V} (u : Visit A P r)

theorem issued {M : Page V} (done : (source u.ready).prepare = .ok M)
    (Q : Ticket V → Request V → Prop)
    (old : ∀ j (a : u.data.active A r j), Q (.old j) (oldNeed u.ready a))
    (window : ∀ j (a : u.data.active A r j) (w : Window u.ready j),
      Q (.window j w.center w.opponent.val w.index) (w.need a))
    {t : Ticket V} (m : t ∈ M.tickets) : Q t (M.request P t) := by
  obtain ⟨f,rfl,tables⟩ := prepared u.ready done
  let M := (u.data.schedule A r).page r f
  obtain ⟨j,a,mem⟩ := (M.at_iff t).mp m
  have act : u.data.active A r j := a
  unfold Page.ticketsAt at mem
  rcases List.mem_append.mp mem with prior|fresh
  · split at prior
    · obtain rfl := List.mem_singleton.mp prior
      rw [(old_request u.ready done act).2]
      exact old j act
    · simp at prior
  · obtain ⟨c,mc,mt⟩ := List.mem_flatMap.mp fresh
    obtain ⟨enrolled,size⟩ := of_decide_eq_true (List.mem_filter.mp (List.mem_dedup.mp mc)).2
    obtain ⟨i,slot,_,rfl⟩ := (M.windows_iff j c t).mp mt
    change ((M.T.F j).localSet c).card ≤ (f j).s at size
    change i.2 < ((f j).bank (M.T.F j) c).count at slot
    rw [(tables j act).2] at size slot
    let w : Window u.ready j := ⟨c,i.1,i.2,enrolled,size,slot⟩
    change Q (.window j w.center w.opponent.val w.index)
      (M.request P (.window j w.center w.opponent.val w.index))
    rw [(window_request u.ready done act w).2]
    exact window j act w
end

/-! A fixed polynomial machine decides whether to skip any ticket from a successful page. Its inputs are the parent descriptor and ticket. The proof covers requests that never generate a visit. -/

section
noncomputable def check (b : ℕ) (run : Word → Word) (x : Word) :=
  let w := VisitBits.select b x
  let arg := extractPrefix w
  let t := discardPrefix w
  let xs := vertices (items (items arg))
  inspect xs (BindBits.dispatch b arg (run arg) t) (radius arg t)

noncomputable def check_machine (b : ℕ) (hb : 0 < b) {run : Word → Word} (m : PolyComputes run) :
    PolyComputes (fun x => [check b run x]) :=
  let w := VisitBits.select_machine b hb
  let arg := first w
  let t := second w
  let xs := after (after (after arg items_computes) items_computes) vertices_machine
  inspect_machine xs (BindBits.dispatch_machine b hb arg (after arg m) t) (radius_machine arg t)

theorem uniform_small (b : ℕ) (hb : 0 < b) :
    ∃ skip : Word → Bool, Nonempty (PolyComputes (fun x => [skip x])) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
      {k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
      {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r},
      G.verts = Finset.univ → Compute.Good G b k L → Track G b k L x a r u →
      ∀ {M : Page V}, (source u.ready).prepare = .ok M → ∀ t ∈ M.tickets,
        skip (pairBits (VisitBits.desc L u,EmitBits.code t)) =
          decide (M.request (Machine.plan G b k) t).small := by
  obtain ⟨run,⟨m⟩,ok⟩ := QueryBits.uniform_queries b hb
  refine ⟨check b run,⟨check_machine b hb m⟩,?_⟩
  intro V ord ft G rel k L x a r u full valid path M done t mem
  have report (j : ℕ) (live : u.data.active (chooseScale G.verts.card b) r j) :
      run (QueryBits.input L u j) = FeeBits.report u.ready live := ok full valid path j live
  have verts (j : ℕ) : vertices (items (items (QueryBits.input L u j))) =
      setKey node (Finset.univ : Finset V) := by
    rw [QueryBits.input,items_pack,items_pack,vertices_eq,full]
  refine issued u done (fun t s =>
    check b run (pairBits (VisitBits.desc L u,EmitBits.code t)) = decide s.small) ?_ ?_ mem
  · intro j live
    dsimp only [check]
    rw [VisitBits.select_eq (u := u) (t := .old j) hb L live,Page.level,
      extractPrefix_pairBits,discardPrefix_pairBits,verts,report j live,
      BindBits.dispatch_old full L j live,radius_old L j live]
    exact inspect_eq _ _ (oldTape_last u.ready live) (oldTape_point u.ready live)
  · intro j live w
    dsimp only [check]
    rw [VisitBits.select_eq (u := u) (t := .window j w.center w.opponent.val w.index) hb L live,Page.level,
      extractPrefix_pairBits,discardPrefix_pairBits,verts,report j live]
    let arg := QueryBits.input L u j
    change inspect _ (BindBits.dispatch b arg (FeeBits.report u.ready live) (BindBits.ticket w))
      (radius arg (BindBits.ticket w)) = _
    rw [BindBits.dispatch_window hb full L j live w,radius_window L j live w]
    exact inspect_eq _ _ (w.last live) (w.point live)
end

end Polylog.Exact.TinyBits
