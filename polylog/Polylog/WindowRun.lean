import Polylog.OldRun

/-! A fixed query selects an ordered sublist of the joint coordinates. Projection cannot increase the stored length of a vector. -/

namespace Polylog.Exact.WindowBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
attribute [local irreducible] WordList.mapWith
open WordList.Fold
open Work Fund
open ScaleInput (node node_injective)
open Fund.Packed (mask entryWord bufferWord capture)
open TrackBits (frame zip_same slice slice_machine slice_eq)
open SupplyBits (rowsOf row_eq)
open JointBits (metric)
open Fund.Packed (Axis axes pairs arrayWord)
open LevelBits (vectorWord pathWord)
open TrackBits (restrictVector restrictVector_eq restrictVector_machine)
open Anchor (Scene Table)

section
theorem product_head {α β : Type} (x : α) (l : List α) (ys : List β) :
    (x::l).product ys = ys.map (Prod.mk x) ++ l.product ys := rfl

theorem one_block {U K : Type} (vs : List U) (l : List K) (q : K) (mem : q ∈ l) :
    (vs.map (Prod.mk q)).Sublist (l.product vs) := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons k ks ih =>
    rw [product_head]
    rcases List.mem_cons.mp mem with rfl|h
    · exact List.sublist_append_left _ _
    · exact (ih h).trans (List.sublist_append_right _ _)

theorem slice_sublist {U K : Type} (xs ys : List U) (l : List K) (q : K) (mem : q ∈ l) :
    ((xs.product ys).map (fun p => (p.1,q,p.2))).Sublist (xs.product (l.product ys)) := by
  induction xs with
  | nil => exact List.Sublist.slnil
  | cons x xs ih =>
    rw [product_head,product_head,List.map_append,List.map_map]
    refine List.Sublist.append ?_ ih
    have h := (one_block ys l q mem).map (Prod.mk x)
    rw [List.map_map] at h
    exact h

variable {V : Type} [LinearOrder V] [Fintype V] (q : V × V)

def sliceAxes := (pairs V).map (fun p => (p.1,q,p.2))

theorem axes_sublist : (sliceAxes q).Sublist (axes V) :=
  slice_sublist (Finset.univ.sort (· ≤ ·)) (Finset.univ.sort (· ≤ ·))
    (pairs V) q (Fund.Packed.covers q)

theorem slice_size (f : Axis V → ℚ) :
    (metric (fun u v => f (u,q,v))).length ≤ (vectorWord (axes V) f).length := by
  have h := LevelBits.sublist_length ((axes_sublist q).map (Fund.Packed.rational ∘ f))
  simp only [metric,Fund.Packed.point,vectorWord,Fund.Packed.vector,arrayWord,
    List.toList_toArray,Fund.Packed.fields_eq,List.map_map]
  simpa only [sliceAxes,List.map_map,Function.comp_def] using h
end

/-! Use the existing joint coordinate reader with the fixed pair inserted into every vertex pair. There is no separate transpose or global query numbering pass. -/

section
def liftKey (w : Word) :=
  let p := discardPrefix w
  pairBits (extractPrefix p,pairBits (extractPrefix w,discardPrefix p))

noncomputable def liftKey_machine : PolyComputes liftKey :=
  (first discardPrefix_computes).pair (extractPrefix_computes.pair (second discardPrefix_computes))

noncomputable def targets (xs q : Word) := walk liftKey q (cross xs xs)

noncomputable def targets_machine {a b : Word → Word} (xs : PolyComputes a) (q : PolyComputes b) :
    PolyComputes (fun x => targets (a x) (b x)) :=
  walk_machine liftKey_machine q (cross_machine xs xs)

noncomputable def project (xs q f : Word) := restrictVector xs f (targets xs q)

noncomputable def project_machine {a b d : Word → Word}
    (xs : PolyComputes a) (q : PolyComputes b) (f : PolyComputes d) :
    PolyComputes (fun x => project (a x) (b x) (d x)) :=
  restrictVector_machine xs f (targets_machine xs q)

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word)
    (hc : Function.Injective c) (q : V × V)

theorem targets_eq :
    targets (setKey c Finset.univ) (duo c c q) =
      listKey (duo c (duo (duo c c) c)) (sliceAxes q) := by
  rw [targets,setKey,cross_eq,sliceAxes]
  conv_rhs => rw [listKey,List.map_map]
  refine walk_eq (pairs V) (duo c c) (fun p => duo c (duo (duo c c) c) (p.1,q,p.2)) ?_
  intro p _
  simp only [liftKey,discardPrefix_pairBits,extractPrefix_pairBits,duo]

include hc in
theorem project_eq (f : Axis V → ℚ) :
    project (setKey c Finset.univ) (duo c c q) (vectorWord (axes V) f) =
      metric (fun u v => f (u,q,v)) := by
  rw [project,targets_eq,vectorWord,restrictVector_eq c hc]
  simp only [metric,Fund.Packed.point,Fund.Packed.vector,sliceAxes,List.map_map,Function.comp_def]
end

/-! Each projected row combines a fixed padding with the corresponding old child domain. Reuse the joint clock from the pair of saved observations. -/

section
noncomputable def emit (w : Word) :=
  let env := extractPrefix w
  let row := discardPrefix w
  let mask := OldBits.toMask (items env) (context env ++ extractPrefix row)
  let info := discardPrefix row
  let price := extractPrefix (extractPrefix info)
  let m := project (items env) (accum env) (discardPrefix info)
  pairBits (mask,pairBits (price,m))

noncomputable def emit_machine : PolyComputes emit :=
  let env := extractPrefix_computes
  let row := discardPrefix_computes
  let all := after env items_computes
  let mark := OldBits.toMask_machine all ((after env context_computes).append (first row))
  let info := second row
  let price := first (first info)
  let m := project_machine all (after env accum_computes) (second info)
  mark.pair (price.pair m)

variable {V : Type} [LinearOrder V] [Fintype V] (q : V × V) (pad old : Finset V)
    (price : ℚ) (y : Word) (f : Axis V → ℚ)

theorem emit_eq :
    emit (pairBits (pack (setKey node (Finset.univ : Finset V)) (setKey node pad) (duo node node q),
      pairBits (setKey node old,pairBits (pairBits (BinaryRational.encode price,y),
        vectorWord (axes V) f)))) =
      pairBits (mask (pad ∪ old),pairBits (BinaryRational.encode price,
        metric (fun u v => f (u,q,v)))) := by
  simp only [emit,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,
    accum_pack,OldBits.toMask_union node node_injective,project_eq node node_injective]
end

/-! Both compressed streams keep the original index order. The domain equality is needed only up to the last stored index. -/

section
noncomputable def rows (env old obs data : Word) :=
  let info := WordList.Zip.run (pairBits (obs,data))
  walk emit env (WordList.Zip.run (pairBits (old,info)))

noncomputable def rows_machine {a b d e : Word → Word}
    (env : PolyComputes a) (old : PolyComputes b) (obs : PolyComputes d) (data : PolyComputes e) :
    PolyComputes (fun x => rows (a x) (b x) (d x) (e x)) :=
  let info := after (obs.pair data) WordList.Zip.run_computes
  walk_machine emit_machine env (after (old.pair info) WordList.Zip.run_computes)

variable {V : Type} [LinearOrder V] [Fintype V] (t : Tape V) (q : V × V) (pad : Finset V)
    (old y : ℕ → Finset V) (f : ℕ → Axis V → ℚ)

theorem rows_eq (domain : ∀ i ≤ t.N, t.Y i = pad ∪ old i)
    (projected : ∀ i, ∀ u v, t.f i (u,v) = f i (u,q,v)) :
    rows (pack (setKey node (Finset.univ : Finset V)) (setKey node pad) (duo node node q))
      (listKey (fun i => setKey node (old i)) (List.range (t.N+1)))
      (listKey (EpochBits.observation node t.clock y) (List.range (t.N+1)))
      (listKey (fun i => vectorWord (axes V) (f i)) (List.range (t.N+1))) =
      rowsOf t := by
  simp only [rows,zip_same]
  refine walk_eq (List.range (t.N+1))
    (fun i => pairBits (setKey node (old i),pairBits (EpochBits.observation node t.clock y i,
      vectorWord (axes V) (f i)))) (fun i => entryWord (frame t i)) ?_
  intro i hi
  rw [EpochBits.observation,emit_eq,row_eq,domain i (Nat.le_of_lt_succ (List.mem_range.mp hi))]
  simp only [projected]
end

/-! The inherited error uses the final joint dimension, including all queries even though the child retains only one. The reciprocal grid convention includes a zero grid. -/

section
open JointBits (mul mul_machine mul_eq scale scale_machine scale_eq)
open EpochBits (ratio ratio_machine ratio_eq)

def errorWord (count ids grid : Word) :=
  let inv := ratio (BinaryRational.encode 1) grid
  let dim := mul count (mul ids count)
  scale 4 (mul dim (mul inv inv))

noncomputable def errorWord_machine {a b d : Word → Word}
    (count : PolyComputes a) (ids : PolyComputes b) (grid : PolyComputes d) :
    PolyComputes (fun x => errorWord (a x) (b x) (d x)) :=
  let inv := ratio_machine (const_computes (BinaryRational.encode 1)) grid
  let dim := mul_machine count (mul_machine ids count)
  scale_machine 4 (mul_machine dim (mul_machine inv inv))

theorem errorWord_eq (n p m : ℕ) :
    errorWord (BinaryRational.encode n) (BinaryRational.encode p) (BinaryRational.encode m) =
      BinaryRational.encode (4 * (((n*(p*n) : ℕ) : ℚ)*Grid.mesh m)) := by
  have mesh : Grid.mesh m = (1/(m:ℚ))^2 := rfl
  simp only [errorWord,EpochBits.ratio_eq,mul_eq,scale_eq,Nat.cast_mul,mesh,sq]

theorem card_list {I : Type} (c : I → Word) (l : List I) :
    card (listKey c l) = BinaryRational.encode l.length := by
  rw [card,listKey,Unary.count_eq,UnaryResources.lengthBits_eq,BinaryRational.natWords_bits,
    List.length_replicate,List.length_map]

variable {V : Type} [LinearOrder V] {F : Scene V} {G : Graph V} {B : ℚ}
    (t : Table V) (p : F.Valid G B)

include p in
theorem pair_count : (t.pairOrder F).length = (t.pairs F).card := by
  have eq : (t.pairOrder F).toFinset = (t.pairs F).attach := by
    ext x
    exact iff_of_true (List.mem_toFinset.mpr (t.covers p x)) (Finset.mem_attach ..)
  rw [← List.toFinset_card_of_nodup (show (t.pairOrder F).Nodup from List.nodup_dedup _),
    eq,Finset.card_attach]
end

/-! Read the joint dimension from the last observed domain and the fixed query roster, both already available in a saved level. -/

section
open JointBits (sequenceInput)
open Fund.Packed (batchWord)
open LevelBits (roster roster_machine roster_eq finalWord finalWord_machine finalWord_eq)
open TrackBits (observations observations_machine observations_eq)
attribute [local instance] FlatNet.formHard
attribute [local irreducible] Model.run jointAnswer Samples.offset

noncomputable def err (r obs grid : Word) :=
  errorWord (card (discardPrefix (finalWord obs))) (card (context r)) grid

noncomputable def err_machine {a b d : Word → Word}
    (r : PolyComputes a) (obs : PolyComputes b) (grid : PolyComputes d) :
    PolyComputes (fun x => err (a x) (b x) (d x)) :=
  errorWord_machine (after (second (after obs finalWord_machine)) card_machine)
    (after (after r context_computes) card_machine) grid

variable {V : Type} [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V}
    {B : ℚ} (S : Samples V) (t : Table V) (p : F.Valid G B)

theorem err_eq :
    err (LevelBits.info t p)
      (listKey (EpochBits.observation node (S.run t p).stream.clock S.Y) (List.range (S.N+1)))
      (BinaryRational.encode S.grid) =
      BinaryRational.encode (S.run t p).stream.error := by
  rw [err,finalWord_eq,EpochBits.observation,discardPrefix_pairBits,card_eq,
    LevelBits.info,context_pack,card_list,List.length_map,pair_count t p,errorWord_eq]
  rfl
end

/-! Keep the entire joint clock and its error even when projecting to a single pair. No compatibility hypothesis on the selected pair is needed here. -/

section
open JointBits (sequenceInput)
open Fund.Packed (batchWord)
open LevelBits (roster roster_machine roster_eq finalWord finalWord_machine finalWord_eq)
open TrackBits (observations observations_machine observations_eq)
attribute [local instance] FlatNet.formHard
attribute [local irreducible] Model.run jointAnswer Samples.offset

noncomputable def publish (r obs grid old data tag : Word) :=
  let env := pack (items r) (extractPrefix tag) (discardPrefix tag)
  pairBits (err r obs grid,rows env old obs data)

noncomputable def publish_machine {a b d e f g : Word → Word}
    (r : PolyComputes a) (obs : PolyComputes b) (grid : PolyComputes d)
    (old : PolyComputes e) (data : PolyComputes f) (tag : PolyComputes g) :
    PolyComputes (fun x => publish (a x) (b x) (d x) (e x) (f x) (g x)) :=
  let env := pack_computes (after r items_computes) (first tag) (second tag)
  (err_machine r obs grid).pair (rows_machine env old obs data)

variable {V : Type} [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V}
    {B : ℚ} (S : Samples V) (t : Table V) (p : F.Valid G B)
    (q : V × V) (pad : Finset V) (old Z : ℕ → Finset V)

def tag := pairBits (setKey node pad,duo node node q)

theorem publish_eq (domains : ∀ i ≤ S.N, Z i = pad ∪ old i) :
    publish (LevelBits.info t p)
      (listKey (EpochBits.observation node (S.run t p).stream.clock S.Y) (List.range (S.N+1)))
      (BinaryRational.encode S.grid)
      (listKey (fun i => setKey node (old i)) (List.range (S.N+1)))
      (pathWord (S.freeze t p)) (tag q pad) =
      bufferWord (capture (Tape.projected (S.run t p) q Z id S.N)) := by
  rw [publish,err_eq,tag,extractPrefix_pairBits,discardPrefix_pairBits,OldBits.buffer_eq]
  apply congrArg (fun z => pairBits (BinaryRational.encode (S.run t p).stream.error,z))
  rw [LevelBits.info,items_pack]
  exact rows_eq (Tape.projected (S.run t p) q Z id S.N) q pad old S.Y (S.run t p).x
    domains (fun _ _ _ => rfl)
end

/-! All observation and projection inputs are the ones retained by the saved level. The child does not require another LP solve. -/

section
open JointBits (sequenceInput)
open Fund.Packed (batchWord)
open LevelBits (roster roster_machine roster_eq finalWord finalWord_machine finalWord_eq)
open TrackBits (observations observations_machine observations_eq)
attribute [local instance] FlatNet.formHard
attribute [local irreducible] Model.run jointAnswer Samples.offset

noncomputable def unpack (grid old data tag : Word) :=
  let src := extractPrefix data
  let seq := context src
  publish (roster seq) (observations seq (accum src)) grid old (accum (discardPrefix data)) tag

noncomputable def unpack_machine {a b d e : Word → Word} (grid : PolyComputes a)
    (old : PolyComputes b) (data : PolyComputes d) (tag : PolyComputes e) :
    PolyComputes (fun x => unpack (a x) (b x) (d x) (e x)) :=
  let src := first data
  let seq := after src context_computes
  publish_machine (after seq roster_machine) (observations_machine seq (after src accum_computes))
    grid old (after (second data) accum_computes) tag

variable {V : Type} [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V}
    [DecidableRel G.hard] {B : ℚ} (S : Samples V) (t : Table V) (p : F.Valid G B)
    (q : V × V) (pad : Finset V) (old Z : ℕ → Finset V)

theorem unpack_eq (full : G.verts = Finset.univ) (L : ℕ)
    (domains : ∀ i ≤ (S.trim t p L).N, Z i = pad ∪ old i) :
    let u := S.trim t p L
    unpack (BinaryRational.encode u.grid)
      (listKey (fun i => setKey node (old i)) (List.range (u.N+1)))
      (LevelBits.saved S t p L) (tag q pad) =
      bufferWord (capture (Tape.projected (u.run t p) q Z id u.N)) := by
  simp only [unpack,LevelBits.saved,extractPrefix_pairBits,discardPrefix_pairBits,
    context_pack,accum_pack,roster_eq _ t p full,observations_eq _ t p full]
  exact publish_eq _ t p q pad old Z domains
end

/-! Padding stays fixed for a chosen window. The containment for that window already proves that its exceptions lie in the current supplier domain. -/

section
open JointBits (sequenceInput)
open Fund.Packed (batchWord)
open LevelBits (roster roster_machine roster_eq finalWord finalWord_machine finalWord_eq)
open TrackBits (observations observations_machine observations_eq)
attribute [local instance] FlatNet.formHard
attribute [local irreducible] Model.run jointAnswer Samples.offset

open Fund.Sheet

variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} {h : D.Ready A r P} {j : ℕ} (a : D.active A r j)
    (w : Window h j)

def padding :=
  let I := interval h a
  (I.table.bank (I.frame 0) w.center).pad w.coord

theorem window_domain (i : ℕ) (hi : i ≤ finish h (j := j)) :
    w.sets a i = padding a w ∪ oldSets h a i := by
  let I := interval h a
  let k := Sheet.shift h a i
  have inside : I.bad k i ⊆ I.Y k := by
    intro v hv
    exact I.window_sub (shift_inside h a hi) i w.center w.coord
      (Finset.mem_union_right _ hv)
  have old : oldSets h a i = I.bad k i := Finset.inter_eq_left.mpr inside
  rw [old]
  rfl

def windowTag := tag (w.pair a).val (padding a w)
end

/-! Reuse exactly the old child domains. The fixed pair and padding are the only window-specific arguments. -/

section
open JointBits (sequenceInput)
open Fund.Packed (batchWord)
open LevelBits (roster roster_machine roster_eq finalWord finalWord_machine finalWord_eq)
open TrackBits (observations observations_machine observations_eq)
attribute [local instance] FlatNet.formHard
attribute [local irreducible] Model.run jointAnswer Samples.offset

open Fund.Sheet
open SupplyBits (view config)

noncomputable def fromView (xs raw src data grid key : Word) :=
  let old := FeeBits.child (FeeBits.prepare xs raw src data) data
  unpack grid old data key

noncomputable def fromView_machine {a b d e f g : Word → Word}
    (xs : PolyComputes a) (raw : PolyComputes b) (src : PolyComputes d)
    (data : PolyComputes e) (grid : PolyComputes f) (key : PolyComputes g) :
    PolyComputes (fun x => fromView (a x) (b x) (d x) (e x) (f x) (g x)) :=
  let old := FeeBits.child_machine (FeeBits.prepare_machine xs raw src data) data
  unpack_machine grid old data key

variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} [DecidableRel P.G.hard] {h : D.Ready A r P}
    {j : ℕ} (a : D.active A r j) (w : Window h j)

theorem fromView_eq (full : P.G.verts = Finset.univ) :
    fromView (setKey node (Finset.univ : Finset V)) (config D A r j) (view D A r j)
      (FeeBits.report h a) (BinaryRational.encode A.meshSize) (windowTag a w) =
        bufferWord (capture (w.tape a)) := by
  have same : selected h j = (D.raw A r j).trim (base h j) (h.scene j a) A.L := by
    rw [selected,dite_eq_left a]
  have dom := window_domain a w
  unfold Sheet.finish at dom
  rw [same] at dom
  dsimp only [fromView]
  rw [FeeBits.child_eq h a full,windowTag,Window.tape,solved,Sheet.finish,same]
  exact unpack_eq (D.raw A r j) (base h j) (h.scene j a) (w.pair a).val (padding a w)
    (oldSets h a) (w.sets a) full A.L dom
end

/-! One polynomial machine materializes all rows of any named window from a reached level and the pair and padding tag. Generating these tags remains a separate obligation. -/

section
open JointBits (sequenceInput)
open Fund.Packed (batchWord)
open LevelBits (roster roster_machine roster_eq finalWord finalWord_machine finalWord_eq)
open TrackBits (observations observations_machine observations_eq)
attribute [local instance] FlatNet.formHard
attribute [local irreducible] Model.run jointAnswer Samples.offset

open Fund.Sheet

noncomputable def gridWord (b : ℕ) (g : Word) :=
  BinaryRational.natWords (UnaryResources.lengthBits (ScaleInput.mesh b g))

noncomputable def gridWord_machine (b : ℕ) (hb : 0 < b) : PolyComputes (gridWord b) :=
  let m := after (after (ScaleInput.mesh_machine b hb) UnaryResources.lengthBits_computes)
    BinaryRational.natWords_computes
  m

noncomputable def materialize (b : ℕ) (arg data key : Word) :=
  let g := items (items arg)
  let xs := vertices g
  let raw := items (context arg)
  let buf := accum (context arg)
  fromView xs raw (SupplyBits.scan xs raw buf) data (gridWord b g) key

noncomputable def materialize_machine (b : ℕ) (hb : 0 < b) {a d e : Word → Word}
    (arg : PolyComputes a) (data : PolyComputes d) (key : PolyComputes e) :
    PolyComputes (fun x => materialize b (a x) (d x) (e x)) :=
  let g := after (after arg items_computes) items_computes
  let xs := after g vertices_machine
  let src := after arg context_computes
  let raw := after src items_computes
  let buf := after src accum_computes
  fromView_machine xs raw (SupplyBits.scan_machine xs raw buf) data
    (after g (gridWord_machine b hb)) key

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {r : Request V} {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

attribute [local instance] OldBits.planHard

theorem materialize_eq (hb : 0 < b) (full : G.verts = Finset.univ) (L : EventLog V) (j : ℕ)
    (live : u.data.active (chooseScale G.verts.card b) r j) (w : Window u.ready j) :
    materialize b (QueryBits.input L u j) (FeeBits.report u.ready live) (windowTag live w) =
      bufferWord (capture (w.tape live)) := by
  have verts := (vertices_eq node G).trans (congrArg (setKey node) full)
  simp only [materialize,QueryBits.input,items_pack,context_pack,accum_pack,verts,
    SupplyBits.scan_eq,gridWord,ScaleInput.mesh_eq node G b hb,UnaryResources.lengthBits_eq,
    List.length_replicate,BinaryRational.natWords_bits]
  exact fromView_eq live w full

theorem uniform_window (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
      {k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
      {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r},
      G.verts = Finset.univ → Compute.Good G b k L → Track G b k L x a r u →
      ∀ j (live : u.data.active (chooseScale G.verts.card b) r j) (w : Window u.ready j),
      run (pairBits (QueryBits.input L u j,windowTag live w)) =
        bufferWord (capture (w.tape live)) := by
  obtain ⟨run,⟨M⟩,ok⟩ := QueryBits.uniform_queries b hb
  refine ⟨fun x => materialize b (extractPrefix x) (run (extractPrefix x)) (discardPrefix x),
    ⟨materialize_machine b hb extractPrefix_computes (after extractPrefix_computes M)
      discardPrefix_computes⟩,?_⟩
  intro V ord ft G rel k L x a r u full valid path j live w
  dsimp only
  rw [extractPrefix_pairBits,discardPrefix_pairBits,ok full valid path j live]
  exact materialize_eq hb full L j live w
end

end Polylog.Exact.WindowBits
