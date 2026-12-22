import Polylog.QueryRun

/-! One subtraction on the support of the initial fee. The distance test is closed and the test for positive excess is strict. -/

namespace Polylog.Exact.FeeBits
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
open JointBits (active active_eq active_machine mul mul_eq mul_machine)
open Fund.Packed.Numeric (sub sub_machine)
open MarkBits (flags flags_machine marked_eq timeWord crossing)

section
noncomputable def not_machine {p : Word → Bool} (m : PolyComputes (fun x => [p x])) :
    PolyComputes (fun x => [!(p x)]) := by
  have e : (fun x => [!(p x)]) = (fun x => if p x then [false] else [true]) := by
    funext x
    cases p x <;> rfl
  rw [e]
  exact m.cond (const_computes [false]) (const_computes [true])

def charge (e d t : Word) :=
  if active e d && !(leQ t (scale 3 e)) then sub (pairBits (t,scale 3 e))
  else BinaryRational.encode 0

noncomputable def charge_machine {a b k : Word → Word}
    (e : PolyComputes a) (d : PolyComputes b) (t : PolyComputes k) :
    PolyComputes (fun x => charge (a x) (b x) (k x)) :=
  let bound := scale_machine 3 e
  let ok := ProbeBits.and_machine (active_machine e d) (not_machine (leQ_machine t bound))
  ok.cond (after (t.pair bound) sub_machine) (const_computes _)

theorem charge_eq (e d t : ℚ) :
    charge (BinaryRational.encode e) (BinaryRational.encode d) (BinaryRational.encode t) =
      BinaryRational.encode (Shared.fee e d t) := by
  by_cases near : d ≤ 2*e
  · by_cases low : t ≤ 3*e
    · simp [charge,active_eq,scale_eq,leQ_eq,Shared.fee,near,low]
    · simp [charge,active_eq,scale_eq,leQ_eq,Shared.fee,near,low,BinaryRational.subWords_pair,
        max_eq_left (sub_nonneg.mpr (le_of_not_ge low))]
  · simp [charge,active_eq,Shared.fee,near]
end

/-! Reusing the average pass without its division gives exactly the initial fee of one row. -/

section
noncomputable def cell (w : Word) :=
  let env := extractPrefix w
  let a := items env
  let u := context env
  let v := discardPrefix w
  charge (accum env) (distance (extractPrefix a) u v) (distance (discardPrefix a) u v)

noncomputable def cell_machine : PolyComputes cell :=
  let a := after extractPrefix_computes items_computes
  let u := after extractPrefix_computes context_computes
  let v := discardPrefix_computes
  charge_machine (after extractPrefix_computes accum_computes) (distance_machine (first a) u v)
    (distance_machine (second a) u v)

noncomputable def price (m u e y : Word) := sumWords (walk cell (pack m u e) y)

noncomputable def price_machine {a b k d : Word → Word}
    (m : PolyComputes a) (u : PolyComputes b) (e : PolyComputes k) (y : PolyComputes d) :
    PolyComputes (fun x => price (a x) (b x) (k x) (d x)) :=
  let r := after (walk_machine cell_machine (pack_computes m u e) y) sum_machine
  r

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word) (hc : Function.Injective c)
    (y : Finset V) (e : ℚ) (d t : V → V → ℚ)
include hc

theorem price_eq (u : V) :
    price (pairBits (data c d,data c t)) (c u) (BinaryRational.encode e) (setKey c y) =
      BinaryRational.encode (Shared.row y e d t u) := by
  refine QueryBits.sum_walk c y (fun v => Shared.fee e (d u v) (t u v)) (fun v _ => ?_)
  simp only [cell,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,
    accum_pack,data,distance_eq c hc,charge_eq]
end

/-! An exact threshold equality leaves a row unmarked. Compute the ordered marked set directly. -/

section
noncomputable def test (x : Word) :=
  let env := extractPrefix x
  let rates := accum env
  !(leQ (price (items env) (discardPrefix x) (extractPrefix rates) (context env))
    (discardPrefix rates))

noncomputable def test_machine : PolyComputes (fun x => [test x]) :=
  let env := extractPrefix_computes
  let rates := after env accum_computes
  let val := price_machine (after env items_computes) discardPrefix_computes
    (first rates) (after env context_computes)
  not_machine (leQ_machine val (second rates))

noncomputable def costly (m y e b : Word) :=
  sieve test (pack m y (pairBits (e,mul b e))) y

noncomputable def costly_machine {a b d k : Word → Word}
    (m : PolyComputes a) (y : PolyComputes b) (e : PolyComputes d) (limit : PolyComputes k) :
    PolyComputes (fun x => costly (a x) (b x) (d x) (k x)) :=
  sieve_machine test_machine (pack_computes m y (e.pair (mul_machine limit e))) y

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word) (hc : Function.Injective c)
    (y : Finset V) (e b : ℚ) (d t : V → V → ℚ)
include hc

theorem costly_eq :
    costly (pairBits (data c d,data c t)) (setKey c y)
      (BinaryRational.encode e) (BinaryRational.encode b) = setKey c (Shared.marks y e b d t) := by
  refine sieve_set c y (fun u => b*e < Shared.row y e d t u) (fun u _ => ?_)
  apply Bool.eq_iff_iff.mpr
  simp only [test,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,accum_pack,
    price_eq c hc,mul_eq,leQ_eq,Bool.not_eq_true',decide_eq_false_iff_not,not_le,decide_eq_true_eq]
end

/-! Read the shared metric at time zero directly from the uncompressed path, even if the final answer is absent. -/

section
open ProbeBits (matrix matrix_machine)
open LevelBits (shared shared_machine roster roster_machine initial initial_machine)
open JointBits (sequenceInput frozen common)
attribute [local instance] FlatNet.formHard
attribute [local irreducible] Model.run Decision

noncomputable def readCost (all base cur : Word) :=
  let aux := accum base
  let m := pairBits (matrix all (discardPrefix aux),matrix all cur)
  costly m (items base) (context base) (extractPrefix aux)

noncomputable def readCost_machine {a b d : Word → Word}
    (all : PolyComputes a) (base : PolyComputes b) (cur : PolyComputes d) :
    PolyComputes (fun x => readCost (a x) (b x) (d x)) :=
  let aux := after base accum_computes
  let m := (matrix_machine all (second aux)).pair (matrix_machine all cur)
  costly_machine m (after base items_computes) (after base context_computes) (first aux)

noncomputable def fromPath (seq path : Word) :=
  let r := roster seq
  readCost (items r) (accum (extractPrefix seq)) (shared r (initial path))

noncomputable def fromPath_machine {a b : Word → Word}
    (seq : PolyComputes a) (path : PolyComputes b) :
    PolyComputes (fun x => fromPath (a x) (b x)) :=
  let r := after seq roster_machine
  readCost_machine (after r items_computes) (after (first seq) accum_computes)
    (shared_machine r (after path initial_machine))

variable {V : Type} [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V}
    [DecidableRel G.hard] {B : ℚ} (S : Samples V) (t : Table V) (p : F.Valid G B)

omit [DecidableRel G.hard] in
theorem readCost_eq (z : Table V) :
    readCost (setKey node (Finset.univ : Finset V)) (frozen node (t.form p)) (metric z.t₀) =
      setKey node (z.costly F) := by
  simp only [readCost,frozen,items_pack,context_pack,accum_pack,extractPrefix_pairBits,
    discardPrefix_pairBits]
  exact costly_eq node node_injective F.Y₀ (F.radius/4096) F.b F.d₀ z.t₀

theorem fromPath_eq (full : G.verts = Finset.univ) :
    fromPath (sequenceInput S t p) (LevelBits.pathWord (S.freeze t p)) =
      setKey node ((S.freeze t p).costly F) := by
  rw [fromPath,LevelBits.roster_eq S t p full,LevelBits.pathWord,LevelBits.initial_eq]
  dsimp only
  rw [LevelBits.shared_eq,sequenceInput,extractPrefix_pairBits,common,accum_pack,
    LevelBits.info,items_pack]
  exact readCost_eq t p (S.freeze t p)
end

/-! Derive the fixed part of every child domain from a saved level. The joint marks for any later prefix use just the saved first-hit times. -/

section
open LevelBits (saved hitWord)
attribute [local instance] FlatNet.formHard
attribute [local irreducible] Model.run Decision Samples.offset

noncomputable def header (w : Word) :=
  let seq := context (extractPrefix w)
  let data := discardPrefix w
  pack (LevelBits.baseline seq) (fromPath seq (accum data)) (context data)

noncomputable def header_machine : PolyComputes header :=
  let seq := after extractPrefix_computes context_computes
  let data := discardPrefix_computes
  pack_computes (after seq LevelBits.baseline_machine)
    (fromPath_machine seq (after data accum_computes)) (after data context_computes)

variable {V : Type} [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V}
    [DecidableRel G.hard] {B : ℚ} (S : Samples V) (t : Table V) (p : F.Valid G B)

theorem header_eq (L : ℕ) (full : G.verts = Finset.univ) :
    let u := S.trim t p L
    header (saved S t p L) =
      pack (setKey node F.Y₀) (setKey node ((u.freeze t p).costly F)) (hitWord u t p) := by
  simp only [header,saved,extractPrefix_pairBits,discardPrefix_pairBits,context_pack,accum_pack,
    LevelBits.baseline_eq,fromPath_eq _ t p full]

omit [DecidableRel G.hard] in
theorem joint_prefix {i : ℕ} (hi : i ≤ S.N) :
    flags i.bits (setKey node F.Y₀) (hitWord S t p) =
      setKey node (({S.freeze t p with N := i} : Table V).shifted F) := by
  exact marked_eq node F.Y₀ (t.pairs F ×ˢ F.Y₀) (S.freeze t p).path (Quota.threshold t.K)
    t.width hi
end

/-! Supplier marks need only the earliest crossing, so skip the subsequent compaction and sampling pass. -/

section
open SupplyBits (rowsOf row_eq)
open Fund.Packed (entryWord)
open TrackBits (frame settings)

def matrixAt (x : Word) := discardPrefix (discardPrefix (discardPrefix x))

noncomputable def matrixAt_machine : PolyComputes matrixAt :=
  second (second discardPrefix_computes)

noncomputable def prior (xs y cfg rows : Word) :=
  let hist := pack (cross xs xs) y (walk matrixAt [] rows)
  context (MarkBits.prepare (pack y (pairBits (items cfg,context cfg)) hist))

noncomputable def prior_machine {a b d k : Word → Word}
    (xs : PolyComputes a) (y : PolyComputes b) (cfg : PolyComputes d) (rows : PolyComputes k) :
    PolyComputes (fun x => prior (a x) (b x) (d x) (k x)) :=
  let hist := pack_computes (cross_machine xs xs) y
    (walk_machine matrixAt_machine (const_computes []) rows)
  let opts := (after cfg items_computes).pair (after cfg context_computes)
  let m := after (after (pack_computes y opts hist) MarkBits.prepare_machine) context_computes
  m

variable {V : Type} [LinearOrder V] [Fintype V] (t : Tape V) (Y : Finset V)
    (b : ℕ) (z : ℚ) (L : ℕ)

theorem matrices_eq :
    walk matrixAt [] (rowsOf t) =
      listKey (fun i => metric (fun u v => t.f i (u,v))) (List.range (t.N+1)) := by
  refine walk_eq (List.range (t.N+1)) (fun i => entryWord (frame t i))
    (fun i => metric (fun u v => t.f i (u,v))) ?_
  intro i _
  simp only [matrixAt,discardPrefix_pairBits,row_eq]

theorem prior_eq :
    prior (setKey node (Finset.univ : Finset V)) (setKey node Y) (settings b z L) (rowsOf t) =
      setKey (fun v => timeWord (crossing Y t.f b z t.N v)) Y := by
  let r := MarkBits.oldReader node node_injective t.f
  have e := MarkBits.prepare_eq r Y Y.sort b z t.N (Finset.sort_nodup ..)
  simpa only [prior,matrices_eq,TrackBits.settings,items_pack,context_pack,
    r,MarkBits.Reader.input,MarkBits.oldReader,Finset.sort_toFinset,setKey]
    using congrArg context e
end

/-! A single filter over the current domain implements both arrivals and all three kinds of marks. Intermediate lists may overlap or contain repeated keys. -/

section
noncomputable def includeRow (x : Word) :=
  let u := discardPrefix x
  let e := extractPrefix x
  !(!(Agree.absent (pairBits (u,extractPrefix e))) && Agree.absent (pairBits (u,discardPrefix e)))

noncomputable def includeRow_machine : PolyComputes (fun x => [includeRow x]) :=
  let out := after (discardPrefix_computes.pair (first extractPrefix_computes)) Agree.absent_machine
  let ok := after (discardPrefix_computes.pair (second extractPrefix_computes)) Agree.absent_machine
  not_machine (ProbeBits.and_machine (not_machine out) ok)

noncomputable def selectRows (y base old cost joint : Word) :=
  sieve includeRow (pairBits (base,old ++ cost ++ joint)) y

noncomputable def selectRows_machine {a b d e g : Word → Word}
    (y : PolyComputes a) (base : PolyComputes b) (old : PolyComputes d)
    (cost : PolyComputes e) (joint : PolyComputes g) :
    PolyComputes (fun x => selectRows (a x) (b x) (d x) (e x) (g x)) :=
  sieve_machine includeRow_machine (base.pair ((old.append cost).append joint)) y

variable {V : Type} [LinearOrder V] (c : V → Word) (hc : Function.Injective c)
    (Y B O C J : Finset V)
include hc

theorem absent_set (l : List V) (v : V) :
    Agree.absent (pairBits (c v,listKey c l)) = decide (v ∉ l) := by
  apply Bool.eq_iff_iff.mpr
  rw [JointBits.absent_key c hc,decide_eq_true_eq]

theorem selectRows_eq :
    selectRows (setKey c Y) (setKey c B) (setKey c O) (setKey c C) (setKey c J) =
      setKey c ((((Y \ B) ∪ O) ∪ C ∪ J) ∩ Y) := by
  have eq : setKey c O ++ setKey c C ++ setKey c J = listKey c (O.sort ++ C.sort ++ J.sort) := by
    simp only [setKey,listKey,List.map_append,WordList.encode_append]
  have e : Y.filter (fun v => v ∉ B ∨ v ∈ O ∨ v ∈ C ∨ v ∈ J) =
      (((Y \ B) ∪ O) ∪ C ∪ J) ∩ Y := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_inter,Finset.mem_union,Finset.mem_sdiff]
    tauto
  rw [← e,selectRows,eq]
  refine sieve_set c Y _ (fun v _ => ?_)
  apply Bool.eq_iff_iff.mpr
  simp [includeRow,extractPrefix_pairBits,discardPrefix_pairBits,setKey,absent_set c hc]
end

/-! Read at two independent prefix lengths. All queries and fees are fixed at the baseline even when the supplier and joint epoch starts differ. -/

section
open Anchor (IntervalData)
open MarkBits (readTime readTime_machine readTime_eq)

noncomputable def domain (h old y k i : Word) :=
  let base := items h
  selectRows (readTime k y) base (flags k base old) (context h) (flags i base (accum h))

noncomputable def domain_machine {a b d e g : Word → Word}
    (h : PolyComputes a) (old : PolyComputes b) (y : PolyComputes d)
    (k : PolyComputes e) (i : PolyComputes g) :
    PolyComputes (fun x => domain (a x) (b x) (d x) (e x) (g x)) :=
  let base := after h items_computes
  selectRows_machine (readTime_machine k y) base (flags_machine k base old)
    (after h context_computes) (flags_machine i base (after h accum_computes))

variable {V : Type} [LinearOrder V] [Fintype V] (I : IntervalData V)

def fixed :=
  let F := I.frame 0
  let t := I.table
  let j := crossing (t.pairs F ×ˢ F.Y₀) t.path (Quota.threshold t.K) t.width t.N
  pack (setKey node F.Y₀) (setKey node (t.costly F)) (setKey (fun v => timeWord (j v)) F.Y₀)

def earlier (n : ℕ) :=
  let Y := I.Y 0
  let j := crossing Y I.f (Quota.threshold I.table.K) I.z n
  setKey (fun v => timeWord (j v)) Y

def history (n : ℕ) := listKey (fun j => setKey node (I.Y j)) (List.range (n+1))

theorem domain_eq {k i n : ℕ} (hk : k ≤ n) (hi : i ≤ I.table.N) :
    domain (fixed I) (earlier I n) (history I n) k.bits i.bits = setKey node (I.old k i) := by
  let F := I.frame 0
  let t := I.table
  have old := marked_eq node (I.Y 0) (I.Y 0) I.f (Quota.threshold t.K) I.z hk
  have joint := marked_eq node F.Y₀ (t.pairs F ×ˢ F.Y₀) t.path (Quota.threshold t.K) t.width hi
  rw [domain,fixed,history,earlier,items_pack,context_pack,accum_pack,
    readTime_eq _ hk]
  dsimp only
  rw [joint,show (I.frame 0).Y₀ = I.Y 0 from rfl,old,selectRows_eq node node_injective]
  rfl
end

/-! The uncompressed path supplies the clock. Recover all old child sets by translating each index once, including the final endpoint. -/

section
open Anchor (IntervalData)

noncomputable def atIndex (w : Word) :=
  let env := extractPrefix w
  let src := accum env
  let i := discardPrefix w
  domain (items env) (context env) (extractPrefix src) (ScaleInput.add (discardPrefix src) i) i

noncomputable def atIndex_machine : PolyComputes atIndex :=
  let env := extractPrefix_computes
  let src := after env accum_computes
  let i := discardPrefix_computes
  domain_machine (after env items_computes) (after env context_computes) (first src)
    (NatOps.add (second src) i) i

noncomputable def allDomains (h old y offset path : Word) :=
  walk atIndex (pack h old (pairBits (y,offset))) (WordList.Indices.run path)

noncomputable def allDomains_machine {a b d e f : Word → Word}
    (h : PolyComputes a) (old : PolyComputes b) (y : PolyComputes d) (offset : PolyComputes e)
    (path : PolyComputes f) :
    PolyComputes (fun x => allDomains (a x) (b x) (d x) (e x) (f x)) :=
  walk_machine atIndex_machine (pack_computes h old (y.pair offset))
    (after path WordList.Indices.run_computes)

variable {V : Type} [LinearOrder V] [Fintype V] (I : IntervalData V)

theorem allDomains_eq {n a : ℕ} (le : a + I.table.N ≤ n) :
    allDomains (fixed I) (earlier I n) (history I n) a.bits (LevelBits.pathWord I.table) =
      listKey (fun i => setKey node (I.old (a+i) i)) (List.range (I.table.N+1)) := by
  have ids : WordList.Indices.run (LevelBits.pathWord I.table) =
      listKey Nat.bits (List.range (I.table.N+1)) := by
    rw [LevelBits.pathWord,listKey,WordList.Indices.run_encode,List.length_map,List.length_range,
      listKey]
  rw [allDomains,ids]
  refine walk_eq (List.range (I.table.N+1)) Nat.bits
    (fun i => setKey node (I.old (a+i) i)) ?_
  intro i hi
  have h := Nat.le_of_lt_succ (List.mem_range.mp hi)
  simp only [atIndex,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,
    accum_pack,ScaleInput.add_eq]
  exact domain_eq I ((Nat.add_le_add_left h a).trans le) h
end

/-! Synchronize the two first-hit arrays and the supplier domains using the saved level and the raw supplier view. -/

section
open Fund.Sheet
open SupplyBits (view config)
open LevelBits (saved pathWord)
attribute [local irreducible] Model.run jointAnswer Samples.offset

noncomputable def prepare (xs raw src data : Word) :=
  let fixedPart := header data
  let cfg := TrackBits.makeParams raw
  let old := prior xs (items fixedPart) cfg (accum src)
  pack fixedPart old (context src)

noncomputable def prepare_machine {a b d e : Word → Word}
    (xs : PolyComputes a) (raw : PolyComputes b) (src : PolyComputes d) (data : PolyComputes e) :
    PolyComputes (fun x => prepare (a x) (b x) (d x) (e x)) :=
  let h := after data header_machine
  let cfg := after raw TrackBits.makeParams_machine
  let old := prior_machine xs (after h items_computes) cfg (after src accum_computes)
  pack_computes h old (after src context_computes)

variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} [DecidableRel P.G.hard] (h : D.Ready A r P)
    {j : ℕ} (a : D.active A r j)

def report := saved (D.raw A r j) (base h j) (h.scene j a) A.L

theorem fixed_eq (full : P.G.verts = Finset.univ) :
    header (report h a) = fixed (interval h a) := by
  rw [report,header_eq _ _ _ _ full]
  unfold interval selected
  rw [dite_eq_left a]
  rfl

theorem prepare_eq (full : P.G.verts = Finset.univ) :
    let I := interval h a
    let n := (D.view A r j).N
    prepare (setKey node (Finset.univ : Finset V)) (config D A r j) (view D A r j)
      (report h a) = pack (fixed I) (earlier I n) (history I n) := by
  have y : items (fixed (interval h a)) = setKey node ((D.view A r j).Y 0) := by
    rw [fixed,items_pack]
    rfl
  simp only [prepare,fixed_eq h a full,y,config,TrackBits.makeParams_eq,SupplyBits.view,accum_pack,
    context_pack,prior_eq]
  rfl
end

/-! The offset of the joint level aligns every historical old child domain with its supplier row. -/

section
open Fund.Sheet
open SupplyBits (view config)
open LevelBits (saved pathWord)
attribute [local irreducible] Model.run jointAnswer Samples.offset

noncomputable def child (args data : Word) :=
  allDomains (items args) (context args) (accum args) (items (extractPrefix data))
    (accum (discardPrefix data))

noncomputable def child_machine {a b : Word → Word}
    (args : PolyComputes a) (data : PolyComputes b) :
    PolyComputes (fun x => child (a x) (b x)) :=
  allDomains_machine (after args items_computes) (after args context_computes)
    (after args accum_computes) (after (first data) items_computes) (after (second data) accum_computes)

variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} [DecidableRel P.G.hard] (h : D.Ready A r P)
    {j : ℕ} (a : D.active A r j)

theorem path_eq : accum (discardPrefix (report h a)) = pathWord (interval h a).table := by
  simp only [report,saved,discardPrefix_pairBits,accum_pack]
  unfold interval selected
  rw [dite_eq_left a]

theorem child_eq (full : P.G.verts = Finset.univ) :
    let data := report h a
    child (prepare (setKey node (Finset.univ : Finset V)) (config D A r j)
      (view D A r j) data) data =
      listKey (fun i => setKey node (oldSets h a i)) (List.range (finish h (j := j)+1)) := by
  have off : items (extractPrefix (report h a)) =
      ((D.raw A r j).offset (base h j) (h.scene j a) A.L).bits := by
    simp only [report,saved,extractPrefix_pairBits,items_pack]
  dsimp only
  rw [prepare_eq h a full,child,items_pack,context_pack,accum_pack,off,path_eq]
  exact allDomains_eq (interval h a) (a := (D.raw A r j).offset (base h j) (h.scene j a) A.L)
    (shift_end h a).le
end

end Polylog.Exact.FeeBits
