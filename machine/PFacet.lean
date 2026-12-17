import PRelay
import CorrelationClustering.AstraDeviceFacetRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History
open BinaryPhaseFirst

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 250000

def facetTerm (p : ℤ × ℕ) := pairBits (p.2.bits,Signed.encode p.1)

def facetRow (x : SparseRow) :=
  pairBits (WordList.encode (x.1.map facetTerm),Signed.encode x.2)

def facetRows (xs : List SparseRow) := WordList.encode (xs.map facetRow)

noncomputable def facetCellProgram {m j a b x y : Tape → Tape}
    (hm : PolyComputes m) (hj : PolyComputes j) (ha : PolyComputes a) (hb : PolyComputes b)
    (hx : PolyComputes x) (hy : PolyComputes y) :
    PolyComputes (fun t => (frontCell (value (m t)) (value (j t))
      (value (a t)) (value (b t)) (value (x t)) (value (y t))).bits) := by
  have sq := NatOps.mul hm hm
  have cube := NatOps.mul hm sq
  have off := NatOps.mul hj (NatOps.mul hm cube)
  have col := NatOps.add (NatOps.mul ha cube) (NatOps.add (NatOps.mul hb sq)
    (NatOps.add (NatOps.mul hx hm) hy))
  simpa only [frontCell,value_bits] using NatOps.add off col

noncomputable def facetOne {c : Tape → ℕ} (hc : PolyComputes (fun t => (c t).bits)) (s : ℤ) :
    PolyComputes (fun t => facetRow ([(s,c t)],0)) :=
  (WordList.cons_computes (hc.pair (const_computes (Signed.encode s))) (const_computes [])).pair
    (const_computes (Signed.encode 0))

noncomputable def facetTwo {c d : Tape → ℕ}
    (hc : PolyComputes (fun t => (c t).bits)) (hd : PolyComputes (fun t => (d t).bits)) :
    PolyComputes (fun t => facetRow ([(1,c t),(-1,d t)],0)) :=
  (WordList.cons_computes (hc.pair (const_computes (Signed.encode 1)))
    (WordList.cons_computes (hd.pair (const_computes (Signed.encode (-1))))
      (const_computes []))).pair (const_computes (Signed.encode 0))

noncomputable def facetThree {c d e : Tape → ℕ}
    (hc : PolyComputes (fun t => (c t).bits)) (hd : PolyComputes (fun t => (d t).bits))
    (he : PolyComputes (fun t => (e t).bits)) :
    PolyComputes (fun t => facetRow ([(1,c t),(-1,d t),(-1,e t)],0)) :=
  (WordList.cons_computes (hc.pair (const_computes (Signed.encode 1)))
    (WordList.cons_computes (hd.pair (const_computes (Signed.encode (-1))))
      (WordList.cons_computes (he.pair (const_computes (Signed.encode (-1))))
        (const_computes [])))).pair (const_computes (Signed.encode 0))

def facetFixed (n j a b x y : ℕ) :=
  let d := frontCell n j
  let c := d a b x y
  facetRows [([(-1,c)],0),([(1,c),(-1,d x y a b)],0),([(1,c),(-1,d b a x y)],0),
    ([(1,d a a x y)],0),([(1,c),(-1,d a b a b)],0)]

def facetTriangle (n j a b x y z : ℕ) :=
  let d := frontCell n j
  facetRow ([(1,d a b x y),(-1,d a z x y),(-1,d z b x y)],0)

noncomputable def facetBuild (m j a b x y ids : Tape → Tape) (t : Tape) :=
  let fixed := fun u => facetFixed (value (m u)) (value (j u))
    (value (a u)) (value (b u)) (value (x u)) (value (y u))
  let tri := fun u =>
    let v := extractPrefix u
    facetTriangle (value (m v)) (value (j v)) (value (a v)) (value (b v))
      (value (x v)) (value (y v)) (value (discardPrefix u))
  fixed t ++ WordList.mapWith tri (pairBits (t,ids t))

noncomputable def facetBuildProgram {m j a b x y ids : Tape → Tape}
    (hm : PolyComputes m) (hj : PolyComputes j) (ha : PolyComputes a) (hb : PolyComputes b)
    (hx : PolyComputes x) (hy : PolyComputes y) (hi : PolyComputes ids) :
    PolyComputes (facetBuild m j a b x y ids) := by
  have c := facetCellProgram hm hj ha hb hx hy
  have fixed := WordList.cons_computes (facetOne c (-1))
    (WordList.cons_computes (facetTwo c (facetCellProgram hm hj hx hy ha hb))
    (WordList.cons_computes (facetTwo c (facetCellProgram hm hj hb ha hx hy))
    (WordList.cons_computes (facetOne (facetCellProgram hm hj ha ha hx hy) 1)
    (WordList.cons_computes (facetTwo c (facetCellProgram hm hj ha hb ha hb))
      (const_computes [])))))
  have l := extractPrefix_computes
  have z := discardPrefix_computes
  have tri := facetThree
    (facetCellProgram (l.comp hm) (l.comp hj) (l.comp ha) (l.comp hb) (l.comp hx) (l.comp hy))
    (facetCellProgram (l.comp hm) (l.comp hj) (l.comp ha) z (l.comp hx) (l.comp hy))
    (facetCellProgram (l.comp hm) (l.comp hj) z (l.comp hb) (l.comp hx) (l.comp hy))
  have h := fixed.append ((id_computes.pair hi).comp (WordList.mapWith_computes tri))
  simpa only [facetBuild,facetFixed,facetRows,facetTriangle,List.map_cons,List.map_nil,
    WordList.encode,Function.comp_def,id_eq] using h

theorem facet_build (m j a b x y ids : Tape → Tape) (t : Tape)
    (h : ids t = addrWords (List.range (value (m t)))) :
    facetBuild m j a b x y ids t = facetRows (frontGeometry (value (m t)) (value (j t))
      (value (a t)) (value (b t)) (value (x t)) (value (y t))) := by
  simp only [facetBuild,h,addrWords,WordList.mapWith_encode,List.map_map,Function.comp_def,
    extractPrefix_pairBits,discardPrefix_pairBits,value_bits,facetFixed,facetTriangle,frontGeometry,
    facetRows,List.map_append,WordList.encode_append]

def facetPoint (p : (ℕ × ℕ) × (ℕ × ℕ)) := pairBits (siftEdge p.1,siftEdge p.2)

def facetRead (t : Tape) :=
  let edge := fun e => (value (extractPrefix e),value (discardPrefix e))
  (edge (extractPrefix t),edge (discardPrefix t))

theorem facet_read (p : (ℕ × ℕ) × (ℕ × ℕ)) : facetRead (facetPoint p) = p := by
  simp only [facetRead,facetPoint,siftEdge,extractPrefix_pairBits,discardPrefix_pairBits,
    value_bits,Prod.mk.eta]

noncomputable def facetPoints (ticks : Tape) :=
  siftProduct (siftProduct (WordList.Indices.run ticks))

theorem facet_points (n : ℕ) :
    facetPoints (trialList n) = WordList.encode ((facetGrid n).map facetPoint) := by
  have e : WordList.Indices.run (trialList n) = addrWords (List.range n) := by
    rw [trialList,WordList.Indices.run_encode,List.length_replicate,addrWords]
  let es := (List.range n).product (List.range n)
  rw [facetPoints,e,sift_product,siftEdges,siftProduct,WordList.flatMapWith_encode _ _ _
    (fun x => es.map fun i => pairBits (x,siftEdge i))]
  · rw [List.flatMap_map]
    simp only [es,facetGrid,facetPoint,List.product,List.flatMap_map,List.map_flatMap,
      List.map_map,Function.comp_def]
  · intro w _
    simp only [es,siftRow,extractPrefix_pairBits,discardPrefix_pairBits,WordList.mapWith_encode,
      List.map_map,Function.comp_def,id_eq]

theorem facet_quad (n : ℕ) (ctx : Tape) (f : Tape → Tape)
    (g : ℕ → ℕ → ℕ → ℕ → List SparseRow)
    (h : ∀ a b x y, a < n → b < n → f (pairBits (ctx,facetPoint ((a,b),(x,y)))) = facetRows (g a b x y)) :
    WordList.flatMapWith f (pairBits (ctx,facetPoints (trialList n))) =
      facetRows (frontQuad n g) := by
  let rows := fun p : (ℕ × ℕ) × (ℕ × ℕ) => g p.1.1 p.1.2 p.2.1 p.2.2
  rw [facet_points,WordList.flatMapWith_encode _ _ _
    (fun t => (rows (facetRead t)).map facetRow)]
  · rw [facetRows,← facet_grid,List.map_flatMap,List.flatMap_map]
    simp only [Function.comp_def,facet_read,rows]
  · intro w hw
    obtain ⟨⟨⟨a,b⟩,x,y⟩,hp,rfl⟩ := List.mem_map.mp hw
    rw [facet_read]
    have left := List.mem_product.mp (List.mem_product.mp hp).1
    exact h a b x y (List.mem_range.mp left.1) (List.mem_range.mp left.2)

noncomputable def facetEntry :=
  let l := extractPrefix
  let r := discardPrefix
  let ticks := l ∘ l
  facetBuild (WordList.lengthBits ∘ ticks) (r ∘ l)
    (l ∘ l ∘ r) (r ∘ l ∘ r) (l ∘ r ∘ r) (r ∘ r ∘ r) (WordList.Indices.run ∘ ticks)

noncomputable def facetEntryProgram : PolyComputes facetEntry := by
  have l := extractPrefix_computes
  have r := discardPrefix_computes
  have ticks := l.comp l
  exact facetBuildProgram (ticks.comp WordList.lengthBits_computes) (l.comp r)
    ((r.comp l).comp l) ((r.comp l).comp r) ((r.comp r).comp l) ((r.comp r).comp r)
    (ticks.comp WordList.Indices.run_computes)

noncomputable def facetRun (t : Tape) :=
  WordList.flatMapWith facetEntry (pairBits (t,facetPoints (extractPrefix t)))

noncomputable def facetProgram : PolyComputes facetRun := by
  have ids := extractPrefix_computes.comp WordList.Indices.run_computes
  have grid := (ids.comp siftProductProgram).comp siftProductProgram
  exact (id_computes.pair grid).comp (WordList.flatMapWith_computes facetEntryProgram)

theorem facet_run (n j : ℕ) :
    facetRun (pairBits (trialList n,j.bits)) = facetRows (frontQuad n (frontGeometry n j)) := by
  rw [facetRun,extractPrefix_pairBits]
  apply facet_quad
  intro a b x y _ _
  unfold facetEntry
  rw [facet_build]
  · simp only [Function.comp_def,facetPoint,siftEdge,extractPrefix_pairBits,discardPrefix_pairBits,
      trialList,WordList.lengthBits_encode,List.length_replicate,value_bits]
  · simp only [Function.comp_def,extractPrefix_pairBits,trialList,WordList.lengthBits_encode,
      WordList.Indices.run_encode,List.length_replicate,value_bits,addrWords]

theorem facet_machine (n j : ℕ) :
    Nonempty (Turing.TM2OutputsInTime facetProgram.program.machine
      (pairBits (trialList n,j.bits)) (some (facetRows (frontQuad n (frontGeometry n j))))
      (facetProgram.time.eval (2*(2*n)+j.size+1))) := by
  have step := facetProgram.outputs (pairBits (trialList n,j.bits))
  rw [facet_run] at step
  have e : (pairBits (trialList n,j.bits)).length = 2*(2*n)+j.size+1 := by
    rw [pairBits_length,trial_size,Nat.size_eq_bits_len]
    omega
  rw [← e]
  exact ⟨step⟩

def facetBook (as : List FrontRow) :=
  WordList.encode (as.map fun a => pairBits (addrWords a.1,addrWords a.2))

noncomputable def facetAdj (t : Tape) := extractPrefix (WordList.Lookup.run t)

theorem facet_adj (as : List FrontRow) (x : ℕ) :
    facetAdj (pairBits (x.bits,facetBook as)) = addrWords (as[x]?.getD ([],[])).1 := by
  rw [facetAdj,facetBook,WordList.Lookup.run_encode,List.getElem?_map]
  cases as[x]? with
  | none => rfl
  | some a => exact extractPrefix_pairBits _ _

noncomputable def facetMove (m j child B a b x y adj : Tape → Tape) (t : Tape) :=
  let d := frontCell (value (m t)) (value (j t))
  let i := value (a t)
  let k := value (b t)
  let u := value (x t)
  let v := value (y t)
  let c := frontCell (value (m t)) (value (child t)) u v u v
  let term := fun w =>
    let s := extractPrefix w
    facetTerm (1,frontCell (value (m s)) (value (j s)) (value (x s))
      (value (discardPrefix w)) (value (a s)) (value (b s)))
  let terms := WordList.cons (facetTerm (-(value (B t):ℤ),d i k i k))
    (WordList.mapWith term (pairBits (t,adj t)))
  WordList.cons (facetRow ([(1,c),(-1,d u v i k)],0))
    (WordList.cons (facetRow ([(1,d u v i k),(-1,c)],0))
    (WordList.cons (pairBits (terms,Signed.encode 0)) []))

noncomputable def facetMoveProgram {m j child B a b x y adj : Tape → Tape}
    (hm : PolyComputes m) (hj : PolyComputes j) (hc : PolyComputes child) (hB : PolyComputes B)
    (ha : PolyComputes a) (hb : PolyComputes b) (hx : PolyComputes x) (hy : PolyComputes y)
    (hs : PolyComputes adj) : PolyComputes (facetMove m j child B a b x y adj) := by
  have l := extractPrefix_computes
  have col := facetCellProgram (l.comp hm) (l.comp hj) (l.comp hx) discardPrefix_computes
    (l.comp ha) (l.comp hb)
  have tail := (id_computes.pair hs).comp
    (WordList.mapWith_computes (col.pair (const_computes (Signed.encode 1))))
  have neg := (Signed.cast_computes hB).comp Signed.neg_computes
  have terms := WordList.cons_computes ((facetCellProgram hm hj ha hb ha hb).pair neg) tail
  have last := terms.pair (const_computes (Signed.encode 0))
  have c := facetCellProgram hm hc hx hy hx hy
  have d := facetCellProgram hm hj hx hy ha hb
  have h := WordList.cons_computes (facetTwo c d) (WordList.cons_computes (facetTwo d c)
    (WordList.cons_computes last (const_computes [])))
  simpa only [facetMove,facetTerm,Signed.encode_decode,Function.comp_def,id_eq] using h

theorem facet_move (m j child B a b x y adj : Tape → Tape) (t : Tape) (ns : List ℕ)
    (h : adj t = addrWords ns) :
    facetMove m j child B a b x y adj t = facetRows (frontAdvance (value (m t)) (value (j t))
      (value (child t)) (value (B t)) (value (a t)) (value (b t)) (value (x t)) (value (y t)) ns) := by
  simp only [facetMove,h,addrWords,WordList.mapWith_encode,List.map_map,Function.comp_def,
    extractPrefix_pairBits,discardPrefix_pairBits,value_bits,frontAdvance,facetRows,
    List.map_cons,List.map_nil,WordList.encode,facetRow]

def facetCtx (as : List FrontRow) (n j B width prev : ℕ) :=
  pairBits (pairBits (trialList n,j.bits),
    pairBits (pairBits (facetBook as,B.bits),pairBits (width.bits,prev.bits)))

noncomputable def facetNext :=
  let l := extractPrefix
  let r := discardPrefix
  let a := l ∘ l ∘ r
  let b := r ∘ l ∘ r
  let x := l ∘ r ∘ r
  let y := r ∘ r ∘ r
  let data := l ∘ r ∘ l
  let rank := r ∘ r ∘ l
  let child := fun t => (vineId (value (a t),value (b t)) * value (l (rank t))
    + value (r (rank t)) + 1).bits
  facetMove (WordList.lengthBits ∘ l ∘ l ∘ l) (r ∘ l ∘ l) child (r ∘ data) a b x y
    (fun t => facetAdj (pairBits (x t,l (data t))))

noncomputable def facetNextProgram : PolyComputes facetNext := by
  have l := extractPrefix_computes
  have r := discardPrefix_computes
  have a := (r.comp l).comp l
  have b := (r.comp l).comp r
  have x := (r.comp r).comp l
  have y := (r.comp r).comp r
  have row := (l.comp r).comp l
  have rank := (l.comp r).comp r
  have mul := NatOps.mul (vineIdProgram a b) (rank.comp l)
  have hc := NatOps.add (NatOps.add mul (rank.comp r)) (const_computes (1:ℕ).bits)
  have adj := ((x.pair (row.comp l)).comp WordList.Lookup.run_computes).comp l
  have h := facetMoveProgram (((l.comp l).comp l).comp WordList.lengthBits_computes)
    ((l.comp l).comp r) hc (row.comp r) a b x y adj
  simpa only [facetNext,facetAdj,Function.comp_def,value_bits] using h

noncomputable def facetMoves (t : Tape) :=
  WordList.flatMapWith facetNext (pairBits (t,facetPoints (extractPrefix (extractPrefix t))))

noncomputable def facetMovesProgram : PolyComputes facetMoves := by
  have ids := (extractPrefix_computes.comp extractPrefix_computes).comp WordList.Indices.run_computes
  have grid := (ids.comp siftProductProgram).comp siftProductProgram
  exact (id_computes.pair grid).comp (WordList.flatMapWith_computes facetNextProgram)

theorem facet_moves (as : List FrontRow) (n j B width prev : ℕ) :
    facetMoves (facetCtx as n j B width prev) = facetRows (frontQuad n fun a b x y =>
      frontAdvance n j (fernId n (a,b) * width + prev + 1) B a b x y (as[x]?.getD ([],[])).1) := by
  rw [facetMoves,facetCtx,extractPrefix_pairBits,extractPrefix_pairBits]
  apply facet_quad
  intro a b x y ha hb
  unfold facetNext
  rw [facet_move _ _ _ _ _ _ _ _ _ _ (as[x]?.getD ([],[])).1]
  · simp only [Function.comp_def,facetPoint,siftEdge,extractPrefix_pairBits,discardPrefix_pairBits,
      trialList,WordList.lengthBits_encode,List.length_replicate,value_bits,vine_id n (a,b) ⟨ha,hb⟩]
  · simp only [Function.comp_def,facetPoint,siftEdge,extractPrefix_pairBits,discardPrefix_pairBits,
      facet_adj]

def facetInput (as : List FrontRow) (n r B j prev depth : ℕ) :=
  pairBits (pairBits (r.bits,depth.bits),facetCtx as n j B (fernWidth n (r-1)) prev)

noncomputable def facetLayer (t : Tape) :=
  let p := extractPrefix t
  let ctx := discardPrefix t
  facetRun (extractPrefix ctx) ++
    if decide (value (extractPrefix p) ≤ value (discardPrefix p)) then [] else facetMoves ctx

noncomputable def facetLayerProgram : PolyComputes facetLayer := by
  have l := extractPrefix_computes
  have r := discardPrefix_computes
  have stop := NatOps.le (l.comp l) (l.comp r)
  have tail := stop.cond (const_computes []) (r.comp facetMovesProgram)
  exact ((r.comp l).comp facetProgram).append tail

theorem facet_rows_append (xs ys : List SparseRow) :
    facetRows (xs ++ ys) = facetRows xs ++ facetRows ys := by
  rw [facetRows,List.map_append,WordList.encode_append]
  rfl

theorem facet_layer_run (as : List FrontRow) (n r B j prev depth : ℕ) :
    facetLayer (facetInput as n r B j prev depth) = facetRows (frontLayer as n r B j prev depth) := by
  have e : extractPrefix (facetCtx as n j B (fernWidth n (r-1)) prev) =
      pairBits (trialList n,j.bits) := extractPrefix_pairBits _ _
  rw [facetLayer,facetInput,extractPrefix_pairBits,discardPrefix_pairBits,e,facet_run,
    extractPrefix_pairBits,discardPrefix_pairBits,value_bits,value_bits,frontLayer,facet_rows_append]
  by_cases lt : depth < r
  · rw [if_pos lt,if_neg (by simp [Nat.not_le.mpr lt]),facet_moves]
  · rw [if_neg lt,if_pos (by simp [Nat.le_of_not_gt lt])]
    rfl

def facetSize (as : List FrontRow) (n r B j prev depth : ℕ) :=
  8*n + 4*(facetBook as).length + 4*r.size + 2*depth.size + 2*j.size + 2*B.size +
    2*(fernWidth n (r-1)).size + prev.size + 10

theorem facet_size (as : List FrontRow) (n r B j prev depth : ℕ) :
    (facetInput as n r B j prev depth).length = facetSize as n r B j prev depth := by
  simp only [facetInput,facetCtx,facetSize,pairBits_length,trial_size,Nat.size_eq_bits_len]
  omega

theorem facet_layer_machine (as : List FrontRow) (n r B j prev depth : ℕ) :
    Nonempty (Turing.TM2OutputsInTime facetLayerProgram.program.machine
      (facetInput as n r B j prev depth) (some (facetRows (frontLayer as n r B j prev depth)))
      (facetLayerProgram.time.eval (facetSize as n r B j prev depth))) := by
  have step := facetLayerProgram.outputs (facetInput as n r B j prev depth)
  rw [facet_layer_run] at step
  rw [← facet_size]
  exact ⟨step⟩

noncomputable def facetCols (t : Tape) :=
  WordList.flatMapWith extractPrefix (pairBits (discardPrefix t,facetPoints (extractPrefix t)))

noncomputable def facetColsProgram : PolyComputes facetCols := by
  have ids := extractPrefix_computes.comp WordList.Indices.run_computes
  have grid := (ids.comp siftProductProgram).comp siftProductProgram
  exact (discardPrefix_computes.pair grid).comp
    (WordList.flatMapWith_computes extractPrefix_computes)

theorem facet_cols (n w : ℕ) :
    facetCols (pairBits (trialList n,trialList w)) = trialList (w * (n*(n*(n*n)))) := by
  have mul {α β : Type} (xs : List α) (ys : List β) :
      (xs.product ys).length = xs.length * ys.length := List.length_product _ _
  have aux (ws : List Tape) :
      (ws.flatMap fun _ => List.replicate w ([] : Tape)) = List.replicate (w * ws.length) [] := by
    induction ws with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,ih,List.length_cons,Nat.mul_succ,Nat.add_comm,List.replicate_add]
  rw [facetCols,extractPrefix_pairBits,discardPrefix_pairBits,facet_points,
    WordList.flatMapWith_encode _ _ _ (fun _ => List.replicate w ([] : Tape))]
  · rw [aux,List.length_map]
    simp only [facetGrid,mul,List.length_range,mul_assoc,trialList]
  · intro x _
    exact extractPrefix_pairBits _ _

def facetJobs (as : List FrontRow) (n r B : ℕ) :=
  (frontPaths n r).map fun p =>
    facetInput as n r B (frontNumber n r p) (frontNumber n (r-1) p) p.length

def facetBatch (as : List FrontRow) (n r B : ℕ) :=
  pairBits (pairBits (trialList n,trialList (fernWidth n r)),WordList.encode (facetJobs as n r B))

noncomputable def facetPack (t : Tape) :=
  pairBits (facetCols (extractPrefix t),
    WordList.flatMapWith (facetLayer ∘ discardPrefix) (pairBits ([],discardPrefix t)))

noncomputable def facetPackProgram : PolyComputes facetPack := by
  have rows := ((const_computes []).pair discardPrefix_computes).comp
    (WordList.flatMapWith_computes (discardPrefix_computes.comp facetLayerProgram))
  exact (extractPrefix_computes.comp facetColsProgram).pair rows

theorem facet_pack (as : List FrontRow) (n r B : ℕ) :
    facetPack (facetBatch as n r B) = pairBits (trialList (fernWidth n r * (n*(n*(n*n)))),
      facetRows (frontRemainder as n r B)) := by
  simp only [facetPack,facetBatch,extractPrefix_pairBits,discardPrefix_pairBits,facet_cols,
    facetJobs,frontRemainder,WordList.flatMapWith,Function.comp_def,WordList.mapWith_encode,
    List.map_map,WordList.Flatten.run_encode,facet_layer_run,facetRows,List.map_flatMap,
    WordList.Flatten.encode_flatMap]

def facetTail (n : ℕ) (q : SparseTrial) :=
  pairBits (trialList q.key.plan.base.cols,facetRows (q.rows.drop (n*(n+2))))

theorem facet_tail {n : ℕ} (pos neg : Fin n → Finset (Fin n)) (r B : ℕ)
    (hb : B ≤ (List.finRange n).length) :
    facetPack (facetBatch (frontGraph pos neg) n r B) =
      facetTail n (sparseTrial (fun i => List.mem_finRange i) (List.nodup_finRange n) pos neg r B hb) := by
  have eq := congrArg Prod.fst (front_data pos neg r B hb)
  simp only [frontData,(front_size pos neg).1] at eq
  have len := front_length (frontGraph pos neg) B
  rw [(front_size pos neg).1] at len
  rw [facet_pack,facetTail,front_trial,← len,List.drop_left,front_remainder pos neg,eq]

theorem facet_tail_machine {n : ℕ} (pos neg : Fin n → Finset (Fin n)) (r B : ℕ)
    (hb : B ≤ (List.finRange n).length) :
    let t := sparseTrial (fun i => List.mem_finRange i) (List.nodup_finRange n) pos neg r B hb
    let x := facetBatch (frontGraph pos neg) n r B
    Nonempty (Turing.TM2OutputsInTime facetPackProgram.program.machine x
      (some (facetTail n t)) (facetPackProgram.time.eval x.length)) := by
  have step := facetPackProgram.outputs (facetBatch (frontGraph pos neg) n r B)
  rw [facet_tail pos neg r B hb] at step
  exact ⟨step⟩

#print axioms facetTerm
#print axioms facetRow
#print axioms facetRows
#print axioms facetCellProgram
#print axioms facetOne
#print axioms facetTwo
#print axioms facetThree
#print axioms facetFixed
#print axioms facetTriangle
#print axioms facetBuild
#print axioms facetBuildProgram
#print axioms facet_build
#print axioms facetPoint
#print axioms facetRead
#print axioms facet_read
#print axioms facetPoints
#print axioms facet_points
#print axioms facet_quad
#print axioms facetEntry
#print axioms facetEntryProgram
#print axioms facetRun
#print axioms facetProgram
#print axioms facet_run
#print axioms facet_machine
#print axioms facetBook
#print axioms facetAdj
#print axioms facet_adj
#print axioms facetMove
#print axioms facetMoveProgram
#print axioms facet_move
#print axioms facetCtx
#print axioms facetNext
#print axioms facetNextProgram
#print axioms facetMoves
#print axioms facetMovesProgram
#print axioms facet_moves
#print axioms facetInput
#print axioms facetLayer
#print axioms facetLayerProgram
#print axioms facet_rows_append
#print axioms facet_layer_run
#print axioms facetSize
#print axioms facet_size
#print axioms facet_layer_machine
#print axioms facetCols
#print axioms facetColsProgram
#print axioms facet_cols
#print axioms facetJobs
#print axioms facetBatch
#print axioms facetPack
#print axioms facetPackProgram
#print axioms facet_pack
#print axioms facetTail
#print axioms facet_tail
#print axioms facet_tail_machine
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
