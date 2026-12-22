import Polylog.ProbeScene

/-! The same routine computes both averages in a mean of two balls. Rational division agrees with the semantic function even for an empty domain. -/

namespace Polylog.Exact.QueryBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
attribute [local irreducible] WordList.mapWith
open WordList.Fold
open Work Fund
open ScaleInput (node node_injective)
open JointBits (metric readPair readPair_machine metric_eq scale scale_eq scale_machine)
open BinaryRational (leWords leWords_computes leWords_pair)
open ProbeBits (data distance distance_eq distance_machine leQ leQ_eq leQ_machine
  ball ball_eq ball_machine sieve sieve_machine sieve_set sieve_eq)
open Fund.Packed.Numeric (sumWords sum_machine sum_correct scalars)
open EpochBits (ratio ratio_machine)
open Anchor (Scene Table)

section
noncomputable def average (f : Word → Word) (env s : Word) :=
  ratio (sumWords (walk f env s)) (card s)

noncomputable def average_machine {f a b : Word → Word} (m : PolyComputes f)
    (env : PolyComputes a) (s : PolyComputes b) :
    PolyComputes (fun x => average f (a x) (b x)) :=
  ratio_machine (after (walk_machine m env s) sum_machine) (after s card_machine)

theorem sum_walk {V : Type} [LinearOrder V] {f : Word → Word} {env : Word}
    (c : V → Word) (s : Finset V) (x : V → ℚ)
    (ok : ∀ v ∈ s, f (pairBits (env,c v)) = BinaryRational.encode (x v)) :
    sumWords (walk f env (setKey c s)) = BinaryRational.encode (∑ v ∈ s, x v) := by
  have e : walk f env (setKey c s) = scalars (s.sort.map x) := by
    rw [scalars,List.map_map]
    refine walk_eq (s.sort (· ≤ ·)) c (Fund.Packed.rational ∘ x) ?_
    intro v hv
    rw [ok v ((Finset.mem_sort ..).mp hv),Function.comp_apply,Fund.Packed.rational_eq]
  rw [e,sum_correct,Fund.Packed.rational_eq,← List.sum_toFinset x (s.sort_nodup (· ≤ ·)),
    Finset.sort_toFinset]

theorem average_eq {V : Type} [LinearOrder V] {f : Word → Word} {env : Word}
    (c : V → Word) (s : Finset V) (x : V → ℚ)
    (ok : ∀ v ∈ s, f (pairBits (env,c v)) = BinaryRational.encode (x v)) :
    average f env (setKey c s) = BinaryRational.encode (Shared.avg s x) := by
  rw [average,sum_walk c s x ok,card_eq,EpochBits.ratio_eq,Shared.avg]
end

/-! Compute one row average at a time, then average the rows. No explicit product list or nonzero denominator hypothesis is required. -/

section
noncomputable def cell (w : Word) :=
  let env := extractPrefix w
  distance (extractPrefix env) (discardPrefix env) (discardPrefix w)

noncomputable def cell_machine : PolyComputes cell :=
  distance_machine (first extractPrefix_computes) (second extractPrefix_computes)
    discardPrefix_computes

noncomputable def rowAvg (m s u : Word) := average cell (pairBits (m,u)) s

noncomputable def rowAvg_machine {a b d : Word → Word}
    (m : PolyComputes a) (s : PolyComputes b) (u : PolyComputes d) :
    PolyComputes (fun x => rowAvg (a x) (b x) (d x)) :=
  average_machine cell_machine (m.pair u) s

noncomputable def overRow (w : Word) :=
  let env := extractPrefix w
  rowAvg (extractPrefix env) (discardPrefix env) (discardPrefix w)

noncomputable def overRow_machine : PolyComputes overRow :=
  rowAvg_machine (first extractPrefix_computes) (second extractPrefix_computes)
    discardPrefix_computes

noncomputable def mean (m s t : Word) := average overRow (pairBits (m,t)) s

noncomputable def mean_machine {a b d : Word → Word}
    (m : PolyComputes a) (s : PolyComputes b) (t : PolyComputes d) :
    PolyComputes (fun x => mean (a x) (b x) (d x)) :=
  average_machine overRow_machine (m.pair t) s

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word)
    (hc : Function.Injective c) (d : V → V → ℚ)
include hc

theorem rowAvg_eq (s : Finset V) (u : V) :
    rowAvg (data c d) (setKey c s) (c u) = BinaryRational.encode (Shared.avg s (d u)) := by
  refine average_eq c s (d u) (fun v _ => ?_)
  simp only [cell,extractPrefix_pairBits,discardPrefix_pairBits,data,distance_eq c hc]

theorem mean_eq (s t : Finset V) :
    mean (data c d) (setKey c s) (setKey c t) = BinaryRational.encode (Shared.mean s t d) := by
  rw [Shared.mean_eq]
  refine average_eq c s (fun v => Shared.avg t (d v)) (fun v _ => ?_)
  simp only [overRow,extractPrefix_pairBits,discardPrefix_pairBits,rowAvg_eq c hc]
end

/-! Only the first center of a pair needs a bound on local population. The predicate includes equality at half the radius. -/

section
noncomputable def close (x : Word) :=
  let e := extractPrefix x
  leQ (rowAvg (items e) (context e) (discardPrefix x)) (accum e)

noncomputable def close_machine : PolyComputes (fun x => [close x]) :=
  let e := extractPrefix_computes
  leQ_machine (rowAvg_machine (after e items_computes) (after e context_computes)
    discardPrefix_computes) (after e accum_computes)

noncomputable def small (m y r s a : Word) :=
  let half := ratio r (BinaryRational.encode 2)
  leQ (card (sieve close (pack m a half) y)) s

noncomputable def small_machine {f g h i k : Word → Word}
    (m : PolyComputes f) (y : PolyComputes g) (r : PolyComputes h)
    (s : PolyComputes i) (a : PolyComputes k) :
    PolyComputes (fun x => [small (f x) (g x) (h x) (i x) (k x)]) :=
  let half := ratio_machine r (const_computes (BinaryRational.encode 2))
  let zs := sieve_machine close_machine (pack_computes m a half) y
  leQ_machine (after zs card_machine) s

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word)
    (hc : Function.Injective c) (F : Scene V)
include hc

theorem small_eq (s : ℕ) (u : V) :
    small (data c F.d₀) (setKey c F.Y₀) (BinaryRational.encode F.radius)
      (BinaryRational.encode s) (setKey c (F.A u)) =
        decide ((F.localSet u).card ≤ s) := by
  have e : sieve close (pack (data c F.d₀) (setKey c (F.A u))
      (BinaryRational.encode (F.radius/2))) (setKey c F.Y₀) = setKey c (F.localSet u) := by
    refine sieve_set c F.Y₀ (fun v => Shared.avg (F.A u) (F.d₀ v) ≤ F.radius/2)
      (fun v _ => ?_)
    simp only [close,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,
      accum_pack,rowAvg_eq c hc,leQ_eq]
  simp only [small,EpochBits.ratio_eq,e,card_eq,leQ_eq]
  simp
end

/-! The scheduled order is already canonical. Enumerate the ordered square of the centers once. No dependent filtering or deduplication pass is required on the machine. -/

section
theorem val_filter {V : Type} [DecidableEq V] (S : Finset V) (l : List V) :
    (l.filterMap (fun x => if h : x ∈ S then some (⟨x,h⟩ : ↥S) else none)).map Subtype.val =
      l.filter fun x => decide (x ∈ S) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : x ∈ S <;> simp [h,ih]

theorem cross_filter {V : Type} (l r : List V) (p : V → Bool) :
    (l.filter p).product (r.filter p) =
      (l.product r).filter (fun x => p x.1 && p x.2) := by
  have e (x : V) (a b : List V) :
      (x::a).product b = b.map (Prod.mk x) ++ a.product b := rfl
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases h : p x <;> simp [h,e,ih,List.filter_map,Function.comp_def]

variable {V : Type} [LinearOrder V] (F : Scene V) (t : Table V)

def accepts (p : V × V) :=
  decide ((F.localSet p.1).card ≤ t.s ∧ F.radius/10 ≤ Shared.mean (F.A p.1) (F.A p.2) F.d₀)

theorem ordered (seq : F.order = F.Y₀.sort) :
    (t.pairOrder F).map Subtype.val =
      (F.anchors.sort.product F.anchors.sort).filter (accepts F t) := by
  have subset : F.anchors ⊆ F.Y₀ := by
    intro u hu
    have ord : ∀ v, v ∈ F.order ↔ v ∈ F.Y₀ := by rw [seq]; simp
    exact (Anchor.centered ord hu).1
  have restricted : F.anchors.sort =
      F.order.filter (fun v => decide (v ∈ F.anchors)) := by
    rw [seq,ProbeBits.sort_filter]
    have eq : F.Y₀.filter (fun v => v ∈ F.anchors) = F.anchors := by
      ext v
      exact (Finset.mem_filter).trans ⟨And.right,fun hv => ⟨subset hv,hv⟩⟩
    rw [eq]
  let l := F.order.product F.order
  let xs := l.filterMap fun x => if h : x ∈ t.pairs F then some (⟨x,h⟩ : t.PairId F) else none
  have proj : xs.map Subtype.val = l.filter (fun x => decide (x ∈ t.pairs F)) :=
    val_filter (t.pairs F) l
  have nd : F.order.Nodup := by rw [seq]; exact Finset.sort_nodup ..
  have unique : xs.Nodup := by
    apply List.Nodup.of_map Subtype.val
    rw [proj]
    exact (nd.product nd).filter _
  change xs.dedup.map Subtype.val = _
  rw [unique.dedup,proj,restricted,cross_filter,List.filter_filter]
  refine List.filter_congr fun p _ => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [accepts,Table.pairs,Finset.mem_filter,Finset.mem_product,Scene.tests,
    decide_eq_true_eq,Bool.and_eq_true]
  tauto
end

/-! Attach each ball to its center once before taking products. Candidate pairs retain both names and both vertex lists. -/

section
noncomputable def prepare (x : Word) :=
  let env := extractPrefix x
  let u := discardPrefix x
  let a := ball (items env) (context env) (scale 3 (accum env)) u
  pairBits (u,a)

noncomputable def prepare_machine : PolyComputes prepare :=
  let e := extractPrefix_computes
  let u := discardPrefix_computes
  u.pair (ball_machine (after e items_computes) (after e context_computes)
    (scale_machine 3 (after e accum_computes)) u)

noncomputable def rowsOf (m y z centers : Word) :=
  walk prepare (pack m y z) centers

noncomputable def rowsOf_machine {a b d e : Word → Word}
    (m : PolyComputes a) (y : PolyComputes b) (z : PolyComputes d) (centers : PolyComputes e) :
    PolyComputes (fun x => rowsOf (a x) (b x) (d x) (e x)) :=
  walk_machine prepare_machine (pack_computes m y z) centers

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word)
    (hc : Function.Injective c) (F : Scene V)

def tagged (u : V) := pairBits (c u,setKey c (F.A u))

include hc

theorem rowsOf_eq :
    rowsOf (data c F.d₀) (setKey c F.Y₀) (BinaryRational.encode F.ρ) (setKey c F.anchors) =
      setKey (tagged c F) F.anchors := by
  refine walk_eq (F.anchors.sort (· ≤ ·)) c (tagged c F) ?_
  intro u _
  simp only [prepare,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,
    accum_pack,scale_eq,ball_eq c hc,tagged,Scene.A]
end

/-! The two tests are asymmetric. Only the first center needs the population cutoff. Equality at the mean separation threshold passes. -/

section
noncomputable def eligible (w : Word) :=
  let env := extractPrefix w
  let m := items env
  let r := extractPrefix (accum env)
  let row := discardPrefix w
  let a := discardPrefix (extractPrefix row)
  let b := discardPrefix (discardPrefix row)
  let near := small m (context env) r (discardPrefix (accum env)) a
  let far := leQ (ratio r (BinaryRational.encode 10)) (mean m a b)
  near && far

attribute [local irreducible] small mean ProbeBits.leQ

noncomputable def eligible_machine : PolyComputes (fun w => [eligible w]) := by
  let env := extractPrefix_computes
  let m := after env items_computes
  let r := first (after env accum_computes)
  let row := discardPrefix_computes
  let a := second (first row)
  let b := second (second row)
  let near := small_machine m (after env context_computes) r (second (after env accum_computes)) a
  let far := leQ_machine (ratio_machine r (const_computes (BinaryRational.encode 10)))
    (mean_machine m a b)
  let result := ProbeBits.and_machine near far
  exact result

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word)
    (hc : Function.Injective c) (F : Scene V) (t : Table V)
include hc

theorem eligible_eq (u v : V) :
    eligible (pairBits (pack (data c F.d₀) (setKey c F.Y₀)
      (pairBits (BinaryRational.encode F.radius,BinaryRational.encode t.s)),
      duo (tagged c F) (tagged c F) (u,v))) = accepts F t (u,v) := by
  simp only [eligible,duo,tagged,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,
    context_pack,accum_pack,small_eq c hc,EpochBits.ratio_eq,mean_eq c hc,leQ_eq,accepts]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
end

/-! Convert the accepted ordered pairs into the fixed inputs of the journal reader. The proof uses the sorted scene order supplied by the actual schedule. -/

section
def emit (x : Word) :=
  let row := discardPrefix x
  let a := extractPrefix row
  let b := discardPrefix row
  pairBits (pairBits (extractPrefix a,extractPrefix b),pairBits (discardPrefix a,discardPrefix b))

noncomputable def emit_machine : PolyComputes emit :=
  let a := first discardPrefix_computes
  let b := second discardPrefix_computes
  ((first a).pair (first b)).pair ((second a).pair (second b))

noncomputable def publish (m y r s xs : Word) :=
  let env := pack m y (pairBits (r,s))
  walk emit [] (sieve eligible env (cross xs xs))

noncomputable def publish_machine {a b d e f : Word → Word}
    (m : PolyComputes a) (y : PolyComputes b) (r : PolyComputes d)
    (s : PolyComputes e) (xs : PolyComputes f) :
    PolyComputes (fun x => publish (a x) (b x) (d x) (e x) (f x)) :=
  walk_machine emit_machine (const_computes [])
    (sieve_machine eligible_machine (pack_computes m y (r.pair s)) (cross_machine xs xs))

attribute [local instance] FlatNet.formHard
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} {B : ℚ}
    {F : Scene V} (t : Table V) (p : F.Valid G B)

def question (F : Scene V) (z : V × V) :=
  pairBits (duo node node z,pairBits (setKey node (F.A z.1),setKey node (F.A z.2)))

theorem publish_eq (seq : F.order = F.Y₀.sort) :
    publish (data node F.d₀) (setKey node F.Y₀) (BinaryRational.encode F.radius)
      (BinaryRational.encode t.s) (setKey (tagged node F) F.anchors) = EventBits.templates t p := by
  let k := tagged node F
  let l := F.anchors.sort (· ≤ ·)
  let e := pack (data node F.d₀) (setKey node F.Y₀)
      (pairBits (BinaryRational.encode F.radius,BinaryRational.encode t.s))
  have keep := sieve_eq (f := eligible) (env := e) (duo k k) (l.product l)
    (accepts F t) (fun z _ => eligible_eq node node_injective F t z.1 z.2)
  have spec : EventBits.templates t p = listKey (question F) ((t.pairOrder F).map Subtype.val) := by
    rw [listKey,List.map_map]
    rfl
  change walk emit [] (sieve eligible e (cross (listKey k l) (listKey k l))) = _
  rw [spec,ordered F t seq,cross_eq,keep]
  refine walk_eq ((l.product l).filter (accepts F t)) (duo k k) (question F) ?_
  rintro ⟨u,v⟩ _
  simp only [emit,duo,k,tagged,question,extractPrefix_pairBits,discardPrefix_pairBits]
end

/-! On a scheduled scene the radius, metric and sorted baseline determine every fixed query. The machine uses no certificates of validity. -/

section
noncomputable def templates (xs raw prior cap : Word) :=
  let m := ProbeBits.matrix xs (SupplyBits.firstData prior)
  let y := LevelBits.initial (context prior)
  let z := context raw
  let cs := ProbeBits.locate xs raw prior
  publish m y (scale (2^24) z) (BinaryRational.natWords cap) (rowsOf m y z cs)

noncomputable def templates_machine {a b d e : Word → Word}
    (xs : PolyComputes a) (raw : PolyComputes b)
    (prior : PolyComputes d) (cap : PolyComputes e) :
    PolyComputes (fun w => templates (a w) (b w) (d w) (e w)) :=
  let m := ProbeBits.matrix_machine xs (after prior SupplyBits.firstData_machine)
  let y := after (after prior context_computes) LevelBits.initial_machine
  let z := after raw context_computes
  let cs := ProbeBits.locate_machine xs raw prior
  publish_machine m y (scale_machine (2^24) z) (after cap BinaryRational.natWords_computes)
    (rowsOf_machine m y z cs)

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} {B : ℚ}
    (D : Sheet V) (A : Scale) (r : Request V) (j : ℕ)
    (t : Table V) (p : ((D.schedule A r).scene r j).Valid G B)

theorem templates_eq :
    templates (setKey node (Finset.univ : Finset V)) (SupplyBits.config D A r j)
      (SupplyBits.view D A r j) t.s.bits = EventBits.templates t p := by
  let F := (D.schedule A r).scene r j
  have rad : context (SupplyBits.config D A r j) = BinaryRational.encode F.ρ := by
    rw [SupplyBits.config,TrackBits.rawParams,context_pack]
    rfl
  simp only [templates,SupplyBits.firstData_eq,SupplyBits.firstDomain_eq,ProbeBits.locate_eq,
    BinaryRational.natWords_bits,rad,scale_eq]
  have balls := rowsOf_eq node node_injective F
  exact (congrArg (publish (data node F.d₀) (setKey node F.Y₀) (BinaryRational.encode F.radius)
    (BinaryRational.encode t.s)) balls).trans (publish_eq t p rfl)
end

/-! The extra scalar is just the current capacity. The following capacity already occurs in the solver configuration. -/

section
noncomputable def prepareLevel (w : Word) :=
  let xs := vertices (items (items w))
  let src := context w
  let raw := items src
  let prior := SupplyBits.scan xs raw (accum src)
  let ts := templates xs raw prior (discardPrefix (accum w))
  pack (items w) src (pairBits (extractPrefix (accum w),ts))

noncomputable def prepareLevel_machine : PolyComputes prepareLevel :=
  let xs := after (after items_computes items_computes) vertices_machine
  let src := context_computes
  let raw := after src items_computes
  let prior := SupplyBits.scan_machine xs raw (after src accum_computes)
  let ts := templates_machine xs raw prior (second accum_computes)
  pack_computes items_computes src ((first accum_computes).pair ts)

open Fund.Packed (bufferWord capture)
open Fund.Sheet
attribute [local irreducible] Model.run jointAnswer Samples.offset

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {r : Request V} {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

def input (L : EventLog V) (u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r)
    (j : ℕ) :=
  let A := chooseScale G.verts.card b
  let env := pack (graph node G) (BinaryRational.encode (k / Units.den G))
    (pairBits (EventBits.route u.data.route,j.bits))
  let src := pack (SupplyBits.config u.data A r j) A.P.bits (bufferWord (capture u.data.tape))
  pack env src (pairBits (EventBits.journal node L,((u.data.frame A).s A j).bits))

theorem prepareLevel_eq (full : G.verts = Finset.univ)
    (L : EventLog V) (j : ℕ) (live : u.data.active (chooseScale G.verts.card b) r j) :
    prepareLevel (input L u j) = SupplyBits.input (u := u) L j live := by
  let A := chooseScale G.verts.card b
  let p : ((u.data.schedule A r).scene r j).Valid G (k / Units.den G) := u.ready.scene j live
  have verts := (vertices_eq node G).trans (congrArg (setKey node) full)
  have size : (u.data.frame A).s A j = (base u.ready j).s := rfl
  simp only [prepareLevel,input,items_pack,context_pack,accum_pack,extractPrefix_pairBits,
    discardPrefix_pairBits,verts,SupplyBits.scan_eq]
  rw [size,templates_eq u.data A r j (base u.ready j) p]
  rfl
end

/-! The machine is fixed before the graph and its history. No query table is part of the input. -/

section
attribute [local irreducible] Model.run jointAnswer Samples.offset

open Fund.Sheet

theorem uniform_queries (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
      {k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
      {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r},
      G.verts = Finset.univ → Compute.Good G b k L → Track G b k L x a r u →
      ∀ j (live : u.data.active (chooseScale G.verts.card b) r j),
      run (input L u j) =
        LevelBits.saved (G := G) (u.data.raw (chooseScale G.verts.card b) r j)
          (base u.ready j) (u.ready.scene j live) (chooseScale G.verts.card b).L := by
  obtain ⟨run,⟨M⟩,ok⟩ := SupplyBits.uniform_supplied b hb
  refine ⟨run ∘ prepareLevel,⟨prepareLevel_machine.comp M⟩,?_⟩
  intro V ord ft G rel k L x a r u full valid path j live
  rw [Function.comp_apply,prepareLevel_eq (u := u) full L j live]
  exact ok full valid path j live
end

end Polylog.Exact.QueryBits
