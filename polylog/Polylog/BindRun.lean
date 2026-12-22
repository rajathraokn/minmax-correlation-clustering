import Polylog.EmitRun
import Polylog.StripRun
import Polylog.TicketCount

/-! A window ticket contains no opponent name. Recover its row from the ordered templates already used by the joint solver. -/

namespace Polylog.Exact.BindBits
open Compile Shared.LP Work Fund Fund.Sheet Anchor
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open ScaleInput (node)
open WordList.Fold
open Fund.Packed (axes bufferWord capture)
open LevelBits (initial initial_eq initial_machine vectorWord)
open SupplyBits (config view)
attribute [local irreducible] Model.run jointAnswer Samples.offset
attribute [local instance] OldBits.planHard

section
def fields (ticket : Word) := discardPrefix ticket.tail

noncomputable def fields_machine : PolyComputes fields :=
  second WordOperations.tail_computes

noncomputable def resolve (ts t : Word) :=
  let f := fields t
  let c := extractPrefix f
  let ls := OppBits.read (walk SparseBits.name [] ts) c
  pack c ls (discardPrefix f)

noncomputable def resolve_machine {a b : Word → Word} (ts : PolyComputes a) (t : PolyComputes b) :
    PolyComputes (fun x => resolve (a x) (b x)) :=
  let f := after t fields_machine
  let c := first f
  let ls := OppBits.read_machine (walk_machine SparseBits.name_machine (const_computes []) ts) c
  pack_computes c ls (second f)

variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} {h : D.Ready A r P} {j : ℕ}
    (a : D.active A r j) (w : Window h j)

def ticket (w : Window h j) := EmitBits.code (.window j w.center w.opponent.val w.index)

def row (w : Window h j) :=
  let F := (D.schedule A r).scene r j
  pack (node w.center) (listKey node (opponents F w.center))
    (pairBits (w.opponent.val.bits,w.index.bits))

theorem resolve_eq :
    resolve (EventBits.templates (base h j) (h.scene j a)) (ticket w) = row w := by
  let F := (D.schedule A r).scene r j
  let T := base h j
  have p : F.Valid P.G P.B := h.scene j a
  have nd : F.order.Nodup := Finset.sort_nodup ..
  have mem : w.center ∈ (F.order.filter (IssueBits.keep F T)).dedup := by
    refine List.mem_dedup.mpr (List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩)
    · exact (p.ord w.center).mpr (p.info w.enrolled).1
    · exact ⟨w.enrolled,w.size⟩
  have matchRow := OppBits.matching_eq F T nd w.center mem
  simp only [resolve,EmitBits.extract_names,fields,ticket,EmitBits.code,EmitBits.wrap,
    List.tail_cons,discardPrefix_pairBits,extractPrefix_pairBits,EmitBits.names,OppBits.read_eq]
  rw [matchRow]
  rfl
end

/-! Use the recovered pair both to project the baseline and to select the joint vector in each later row. -/

section
def key (v : Word) :=
  pairBits (items v,WordList.Lookup.run (pairBits (extractPrefix (accum v),context v)))

noncomputable def key_machine : PolyComputes key :=
  items_computes.pair (after ((first accum_computes).pair context_computes)
    WordList.Lookup.run_computes)

def attach (v light : Word) :=
  PadBits.assemble (items v) (context v) light (extractPrefix (accum v)) (discardPrefix (accum v))

noncomputable def attach_machine {a b : Word → Word}
    (v : PolyComputes a) (light : PolyComputes b) :
    PolyComputes (fun x => attach (a x) (b x)) :=
  let ranks := after v accum_computes
  PadBits.assemble_machine (after v items_computes) (after v context_computes) light
    (first ranks) (second ranks)

variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} {h : D.Ready A r P} {j : ℕ}
    (a : D.active A r j) (w : Window h j)

theorem key_eq : key (row w) = duo node node (w.pair a).val := by
  simp only [key,row,items_pack,context_pack,accum_pack,extractPrefix_pairBits,PadBits.read_at]
  rfl

theorem attach_eq :
    attach (row w) (PadBits.forPair (interval h a).table ((D.schedule A r).scene r j)
      (w.pair a).val) = WindowBits.windowTag a w := by
  simp only [attach,row,items_pack,context_pack,accum_pack,extractPrefix_pairBits,
    discardPrefix_pairBits]
  exact PadBits.assemble_eq a w
end

/-! The first raw joint vector is stored in the level report. Use it for padding even though the compact table used for extraction may have fewer intermediate observations. -/

section
noncomputable def light (xs raw src cap settings data q : Word) :=
  let m := ProbeBits.matrix xs (SupplyBits.firstData src)
  let y := initial (context src)
  let vec := initial (accum (discardPrefix data))
  StripBits.produce xs m y (context raw) q vec (items settings) (context settings) cap

noncomputable def light_machine {b c d e f g i : Word → Word}
    (xs : PolyComputes b) (raw : PolyComputes c) (src : PolyComputes d) (cap : PolyComputes e)
    (settings : PolyComputes f) (data : PolyComputes g) (q : PolyComputes i) :
    PolyComputes (fun x => light (b x) (c x) (d x) (e x) (f x) (g x) (i x)) :=
  let m := ProbeBits.matrix_machine xs (after src SupplyBits.firstData_machine)
  let y := after (after src context_computes) initial_machine
  let vec := after (after (second data) accum_computes) initial_machine
  StripBits.produce_machine xs m y (after raw context_computes) q vec
    (after settings items_computes) (after settings context_computes) cap

variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} [DecidableRel P.G.hard] {h : D.Ready A r P} {j : ℕ}
    (a : D.active A r j) (w : Window h j)

theorem light_eq (q : V × V) :
    light (setKey node (Finset.univ : Finset V)) (config D A r j) (view D A r j)
      (base h j).s.bits (SlotBits.bundle A) (FeeBits.report h a) (duo node node q) =
      PadBits.forPair (interval h a).table ((D.schedule A r).scene r j) q := by
  let F := (D.schedule A r).scene r j
  have rad : context (config D A r j) = BinaryRational.encode F.ρ := by
    rw [SupplyBits.config,TrackBits.rawParams,context_pack]
    rfl
  simp only [light,SupplyBits.firstData_eq,SupplyBits.firstDomain_eq,rad,
    FeeBits.path_eq,LevelBits.pathWord,initial_eq,SlotBits.bundle,items_pack,context_pack]
  exact StripBits.produce_eq F (interval h a).table q
end

/-! The template and the joint output use the same fixed scene. Resolve the two local ranks before reading a vector. -/

section
noncomputable def fromView (xs raw src cap settings data t : Word) :=
  let v := resolve (QueryBits.templates xs raw src cap) t
  attach v (light xs raw src cap settings data (key v))

noncomputable def fromView_machine {b c d e f g i : Word → Word}
    (xs : PolyComputes b) (raw : PolyComputes c) (src : PolyComputes d) (cap : PolyComputes e)
    (settings : PolyComputes f) (data : PolyComputes g) (t : PolyComputes i) :
    PolyComputes (fun x => fromView (b x) (c x) (d x) (e x) (f x) (g x) (i x)) :=
  let v := resolve_machine (QueryBits.templates_machine xs raw src cap) t
  attach_machine v (light_machine xs raw src cap settings data (after v key_machine))

variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} [DecidableRel P.G.hard] {h : D.Ready A r P} {j : ℕ}
    (a : D.active A r j) (w : Window h j)

theorem fromView_eq :
    fromView (setKey node (Finset.univ : Finset V)) (config D A r j) (view D A r j)
      (base h j).s.bits (SlotBits.bundle A) (FeeBits.report h a) (ticket w) =
        WindowBits.windowTag a w := by
  rw [fromView,QueryBits.templates_eq D A r j (base h j) (h.scene j a),resolve_eq a w]
  dsimp only
  rw [key_eq a w,light_eq a,attach_eq a w]
end

/-! No opponent list, strip set or window tag is supplied as extra input. The graph fixes both scale words. -/

section
noncomputable def tag (b : ℕ) (arg data t : Word) :=
  let g := items (items arg)
  let xs := vertices g
  let raw := items (context arg)
  let buf := accum (context arg)
  fromView xs raw (SupplyBits.scan xs raw buf) (discardPrefix (accum arg))
    (SlotBits.fromGraph b g) data t

noncomputable def tag_machine (b : ℕ) (hb : 0 < b) {f g i : Word → Word}
    (arg : PolyComputes f) (data : PolyComputes g) (t : PolyComputes i) :
    PolyComputes (fun x => tag b (f x) (g x) (i x)) :=
  let graphWord := after (after arg items_computes) items_computes
  let xs := after graphWord vertices_machine
  let src := after arg context_computes
  let raw := after src items_computes
  let prior := SupplyBits.scan_machine xs raw (after src accum_computes)
  fromView_machine xs raw prior (second (after arg accum_computes))
    (after graphWord (SlotBits.fromGraph_machine b hb)) data t

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {r : Request V} {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

theorem tag_eq (full : G.verts = Finset.univ) (L : EventLog V) (j : ℕ)
    (live : u.data.active (chooseScale G.verts.card b) r j) (w : Window u.ready j) :
    tag b (QueryBits.input L u j) (FeeBits.report u.ready live) (ticket w) =
      WindowBits.windowTag live w := by
  have verts := (vertices_eq node G).trans (congrArg (setKey node) full)
  simp only [tag,QueryBits.input,items_pack,context_pack,accum_pack,verts,
    discardPrefix_pairBits,SupplyBits.scan_eq,SlotBits.fromGraph_eq]
  exact fromView_eq live w
end

/-! One machine fixed before the graph computes the complete child tape for either kind of legal transition. The input is the parent level word and the ticket. The machine uses the same level report throughout. -/

section
noncomputable def dispatch (b : ℕ) (arg data t : Word) :=
  if t.head?.getD false then WindowBits.materialize b arg data (tag b arg data t)
  else OldBits.materialize arg data

noncomputable def dispatch_machine (b : ℕ) (hb : 0 < b) {f g i : Word → Word}
    (arg : PolyComputes f) (data : PolyComputes g) (t : PolyComputes i) :
    PolyComputes (fun x => dispatch b (f x) (g x) (i x)) :=
  (after t head_computes).cond
    (WindowBits.materialize_machine b hb arg data (tag_machine b hb arg data t))
    (OldBits.materialize_machine arg data)

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {r : Request V} {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

theorem dispatch_old (full : G.verts = Finset.univ) (L : EventLog V) (j : ℕ)
    (live : u.data.active (chooseScale G.verts.card b) r j) :
    dispatch b (QueryBits.input L u j) (FeeBits.report u.ready live)
      (EmitBits.code (Ticket.old (V := V) j)) = bufferWord (capture (oldTape u.ready live)) := by
  change OldBits.materialize (QueryBits.input L u j) (FeeBits.report u.ready live) = _
  exact OldBits.materialize_eq full L j live

theorem dispatch_window (hb : 0 < b) (full : G.verts = Finset.univ) (L : EventLog V) (j : ℕ)
    (live : u.data.active (chooseScale G.verts.card b) r j) (w : Window u.ready j) :
    dispatch b (QueryBits.input L u j) (FeeBits.report u.ready live) (ticket w) =
      bufferWord (capture (w.tape live)) := by
  let arg := QueryBits.input L u j
  let data := FeeBits.report u.ready live
  change WindowBits.materialize b arg data (tag b arg data (ticket w)) = _
  rw [tag_eq full L j live w]
  exact WindowBits.materialize_eq hb full L j live w

theorem uniform_child (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
      {k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
      {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r},
      G.verts = Finset.univ → Compute.Good G b k L → Track G b k L x a r u →
      ∀ {t : Ticket V} {s : Request V}
        {v : Visit (chooseScale G.verts.card b) (Machine.plan G b k) s}, u.Child L t s v →
        run (pairBits (QueryBits.input L u (Page.level t),EmitBits.code t)) =
          bufferWord (capture v.data.tape) := by
  obtain ⟨run,⟨M⟩,ok⟩ := QueryBits.uniform_queries b hb
  refine ⟨fun x => dispatch b (extractPrefix x) (run (extractPrefix x)) (discardPrefix x),
    ⟨dispatch_machine b hb extractPrefix_computes (after extractPrefix_computes M)
      discardPrefix_computes⟩,?_⟩
  intro V ord ft G rel k L x a r u full valid path t s v edge
  simp only [extractPrefix_pairBits,discardPrefix_pairBits]
  cases edge with
  | @old j live paths yes ns =>
    rw [Page.level,ok full valid path j live]
    exact dispatch_old full L j live
  | @window j live w paths yes ns =>
    rw [Page.level,ok full valid path j live]
    exact dispatch_window hb full L j live w
end

end Polylog.Exact.BindBits
