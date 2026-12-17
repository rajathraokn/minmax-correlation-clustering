/-
Modified file. This module contains code from OpenAI's Lean library
https://github.com/openai/math (commit 231fff3d84657fd4e36282e32c099d048bbe6b68,
directory lean/OAI/Combinatorics/KMedianRecovery/), licensed under the Apache
License 2.0; see machine/LICENSE-OpenAI-Math. The upstream code was changed for
this release: whole files or excerpts were concatenated into this module, in some
modules together with project code, and ported from Lean 4.34.1 / Mathlib d13f23b
to Lean 4.20.1 / Mathlib 5c0c94b by mechanical rewriting. machine/README.md
describes the changes, and machine/PROVENANCE.json lists the upstream files.
-/
import PQuill

namespace CorrelationClustering.Astra.UnitBox
open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic
open Exec.Bits.Radial.Device

def slotWords (js : List ℕ) := WordList.encode (js.map Nat.bits)

def termWord (p : ℤ × ℕ) := pairBits (p.2.bits,Signed.encode p.1)

def sparseWord (x : SparseRow) :=
  pairBits (WordList.encode (x.1.map termWord),Signed.encode x.2)

def sparseList (xs : List SparseRow) := WordList.encode (xs.map sparseWord)

def keyWord {n : ℕ} (x : KeyRow n) :=
  pairBits (x.1.bits,pairBits (RationalArray.encode (List.ofFn fun j => (x.2.1 j : ℚ)),
    BinaryRational.encode (x.2.2 : ℚ)))

def keyList {n : ℕ} (xs : List (KeyRow n)) := WordList.encode (xs.map keyWord)

def keyBody (q : KeyInput) :=
  pairBits (List.replicate q.plan.base.cols true,keyList q.data)

def wireInput (z : List KeyInput × List Bool) :=
  pairBits (WordList.encode (z.1.map keyBody),z.2)

open WordList in
theorem slate_injective : Function.Injective encode := by
  intro xs
  induction xs with
  | nil=>
    intro ys he
    cases ys with
    | nil=>rfl
    | cons y ys=>exact (cons_ne_nil y (encode ys) he.symm).elim
  | cons x xs ih=>
    intro ys he
    cases ys with
    | nil=>exact (cons_ne_nil x (encode xs) he).elim
    | cons y ys=>
      have hh:=congrArg head he
      have ht:=congrArg tail he
      simp only [encode,head_cons] at hh
      simp only [encode,tail_cons] at ht
      exact congrArg₂ List.cons hh (ih ht)

theorem term_inj : Function.Injective termWord := by
  intro a b h
  have x := congrArg (fun w => BinaryArithmetic.value (extractPrefix w)) h
  have y := congrArg (fun w => Signed.decode (discardPrefix w)) h
  simp only [termWord,extractPrefix_pairBits,discardPrefix_pairBits,
    BinaryArithmetic.value_bits,Signed.encode_decode] at x y
  exact Prod.ext y x

theorem sparse_inj : Function.Injective sparseWord := by
  intro a b h
  have x := congrArg extractPrefix h
  have y := congrArg (fun w => Signed.decode (discardPrefix w)) h
  simp only [sparseWord,extractPrefix_pairBits,discardPrefix_pairBits,Signed.encode_decode] at x y
  exact Prod.ext (List.map_injective_iff.mpr term_inj (slate_injective x)) y

noncomputable def sparseMatch (x : List Bool) :=
  let ctx := extractPrefix x
  let row := WordList.Lookup.run (pairBits (discardPrefix x,extractPrefix ctx))
  cullEqual (pairBits (row,discardPrefix ctx))

noncomputable def sparseMatchProgram : PolyComputes (fun x => [sparseMatch x]) := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have row := (b.pair (a.comp a)).comp WordList.Lookup.run_computes
  exact (row.pair (a.comp b)).comp cullEqualProgram

theorem sparse_match (xs : List SparseRow) (a : SparseRow) (j : ℕ) :
    sparseMatch (pairBits (pairBits (sparseList xs,sparseWord a),j.bits)) =
      decide (xs[j]? = some a) := by
  simp only [sparseMatch,sparseList,extractPrefix_pairBits,discardPrefix_pairBits,
    cull_equal,WordList.Lookup.run_encode,List.getElem?_map]
  cases xs[j]? with
  | none =>
    have h : [] ≠ sparseWord a := by
      intro he
      have l := congrArg List.length he
      rw [sparseWord,pairBits_length,List.length_nil] at l
      omega
    simp [h]
  | some b => simp [sparse_inj.eq_iff]

noncomputable def firstRun (x : List Bool) :=
  (WordList.Find.run sparseMatch (pairBits (x,WordList.Indices.run (extractPrefix x)))).tail

noncomputable def firstRunProgram : PolyComputes firstRun :=
  ((id_computes.pair (extractPrefix_computes.comp WordList.Indices.run_computes)).comp
    (WordList.Find.run_computes sparseMatchProgram)).comp WordOperations.tail_computes

theorem first_run (xs : List SparseRow) (a : SparseRow) (ha : a ∈ xs) :
    firstRun (pairBits (sparseList xs,sparseWord a)) =
      (@List.idxOf _ instBEqOfDecidableEq a xs).bits := by
  have e : WordList.Indices.run (sparseList xs) =
      WordList.encode ((List.range xs.length).map Nat.bits) := by
    rw [sparseList,WordList.Indices.run_encode,List.length_map]
  rw [firstRun,extractPrefix_pairBits,e,WordList.Find.run_encode,List.find?_map]
  simp only [Function.comp_def,sparse_match,sparse_first xs a ha,Option.map_some,
    WordList.Find.optionEncode,List.tail_cons]

noncomputable def selectTerm (x : List Bool) :=
  let p := discardPrefix x
  if BinaryPhaseFirst.natEq (pairBits (extractPrefix x,extractPrefix p)) then
    discardPrefix p else Signed.encode 0

noncomputable def selectTermProgram : PolyComputes selectTerm := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  exact ((a.pair (b.comp a)).comp BinaryPhaseFirst.natEq_computes).cond
    (b.comp b) (const_computes (Signed.encode 0))

theorem select_term (p : ℤ × ℕ) (j : ℕ) :
    selectTerm (pairBits (j.bits,termWord p)) =
      Signed.encode (if j = p.2 then p.1 else 0) := by
  simp only [selectTerm,termWord,extractPrefix_pairBits,discardPrefix_pairBits,
    BinaryPhaseFirst.natEq,BinaryArithmetic.value_bits,decide_eq_true_eq]
  split <;> rfl

noncomputable def coeffWord (x : List Bool) :=
  BinaryRational.castIntWords (IntegerArray.sumWords
    (WordList.mapWith selectTerm (pairBits (discardPrefix x,extractPrefix x))))

noncomputable def coeffWordProgram : PolyComputes coeffWord := by
  have prog := (((discardPrefix_computes.pair extractPrefix_computes).comp
    (WordList.mapWith_computes selectTermProgram)).comp
      IntegerArray.sumWords_computes).comp BinaryRational.castIntWords_computes
  unfold coeffWord
  simpa only [Function.comp_def] using prog

theorem coeff_word (a : SparseRow) (j : ℕ) :
    coeffWord (pairBits (WordList.encode (a.1.map termWord),j.bits)) =
      BinaryRational.encode (sparseEntry a j : ℚ) := by
  simp only [coeffWord,extractPrefix_pairBits,discardPrefix_pairBits,WordList.mapWith_encode,
    List.map_map,Function.comp_def,select_term]
  unfold sparseEntry
  rw [← BinaryRational.castIntWords_encode,← IntegerArray.sumWords_encode
    (a.1.map fun p => if j = p.2 then p.1 else 0)]
  simp only [IntegerArray.encode,List.map_map,Function.comp_def]

noncomputable def sparseItem (x : List Bool) :=
  let ctx := extractPrefix x
  let row := discardPrefix x
  let key := firstRun (pairBits (discardPrefix ctx,row))
  let cols := WordList.mapWith coeffWord (pairBits (extractPrefix row,extractPrefix ctx))
  pairBits (key,pairBits (cols,BinaryRational.castIntWords (discardPrefix row)))

noncomputable def sparseItemProgram : PolyComputes sparseItem := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have key := ((a.comp b).pair b).comp firstRunProgram
  have cols := ((b.comp a).pair (a.comp a)).comp (WordList.mapWith_computes coeffWordProgram)
  have prog := key.pair (cols.pair ((b.comp b).comp BinaryRational.castIntWords_computes))
  unfold sparseItem
  simpa only [Function.comp_def] using prog

def columnIndices (n : ℕ) := WordList.encode ((List.range n).map Nat.bits)

theorem sparse_item (n : ℕ) (xs : List SparseRow) (a : SparseRow) (ha : a ∈ xs) :
    sparseItem (pairBits (pairBits (columnIndices n,sparseList xs),sparseWord a)) =
      keyWord (n := n) (@List.idxOf _ instBEqOfDecidableEq a xs,
        (fun j => sparseEntry a j.val),a.2) := by
  simp only [sparseItem,extractPrefix_pairBits,discardPrefix_pairBits,first_run xs a ha]
  simp only [columnIndices,sparseWord,extractPrefix_pairBits,discardPrefix_pairBits,
    WordList.mapWith_encode,List.map_map,Function.comp_def,coeff_word,
    BinaryRational.castIntWords_encode,keyWord,RationalArray.encode]
  congr 5
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp

def sparseBody (q : SparseTrial) :=
  pairBits (WordList.encode (List.replicate q.key.plan.base.cols []),sparseList q.rows)

noncomputable def sparsePrepare (x : List Bool) :=
  let n := extractPrefix x
  let rows := discardPrefix x
  let ctx := pairBits (WordList.Indices.run n,rows)
  pairBits (WordList.Count.run n,WordList.mapWith sparseItem (pairBits (ctx,rows)))

noncomputable def sparsePrepareProgram : PolyComputes sparsePrepare := by
  have n := extractPrefix_computes
  have rows := discardPrefix_computes
  have ctx := (n.comp WordList.Indices.run_computes).pair rows
  have prog := (n.comp WordList.Count.run_computes).pair
    ((ctx.pair rows).comp (WordList.mapWith_computes sparseItemProgram))
  unfold sparsePrepare
  simpa only [Function.comp_def] using prog

theorem sparse_prepare (q : SparseTrial) : sparsePrepare (sparseBody q) = keyBody q.key := by
  simp only [sparsePrepare,sparseBody,extractPrefix_pairBits,discardPrefix_pairBits,
    WordList.Count.run_encode,WordList.Indices.run_encode,List.length_replicate,keyBody,
    keyList,← q.exactKeys,sparseKeys,sparseList,WordList.mapWith_encode,List.map_map,
    Function.comp_def]
  refine congrArg (fun ws => pairBits (List.replicate q.key.plan.base.cols true,WordList.encode ws)) ?_
  apply List.map_congr_left
  intro a ha
  exact sparse_item _ _ _ ha

def sparseInput (z : List SparseTrial × List Bool) :=
  pairBits (WordList.encode (z.1.map sparseBody),z.2)

noncomputable def sparseStage (x : List Bool) :=
  pairBits (WordList.mapWith (sparsePrepare ∘ discardPrefix)
    (pairBits ([],extractPrefix x)),discardPrefix x)

noncomputable def sparseStageProgram : PolyComputes sparseStage := by
  have item := discardPrefix_computes.comp sparsePrepareProgram
  have rows := ((const_computes []).pair extractPrefix_computes).comp
    (WordList.mapWith_computes item)
  simpa only [sparseStage,Function.comp_def] using rows.pair discardPrefix_computes

theorem sparse_stage (ts : List SparseTrial) (t : List Bool) :
    sparseStage (sparseInput (ts,t)) = wireInput (ts.map SparseTrial.key,t) := by
  simp only [sparseStage,sparseInput,wireInput,extractPrefix_pairBits,discardPrefix_pairBits,
    WordList.mapWith_encode,List.map_map,Function.comp_def,sparse_prepare]

def frontEdge (a : FrontRow) := pairBits (slotWords a.1,slotWords a.2)
def frontBook (as : List FrontRow) := WordList.encode (as.map frontEdge)

def frontAddr (w : List Bool) :=
  (frontIndex (value (extractPrefix w)) (value (extractPrefix (discardPrefix w)))
    (value (discardPrefix (discardPrefix w)))).bits

noncomputable def frontAddrProgram : PolyComputes frontAddr := by
  have n := extractPrefix_computes
  have d := discardPrefix_computes
  have x := d.comp n
  have y := d.comp d
  have a := NatOps.mul n n
  have b := NatOps.mul x (NatOps.mul n a)
  have c := NatOps.add (NatOps.mul y a) (NatOps.add (NatOps.mul x n) y)
  unfold frontAddr
  simpa only [frontIndex,Function.comp_def,value_bits] using NatOps.add b c

def frontTerm (z : ℤ) (w : List Bool) :=
  let c := extractPrefix w
  pairBits (frontAddr (pairBits (extractPrefix c,pairBits (discardPrefix c,discardPrefix w))),
    Signed.encode z)

noncomputable def frontTermProgram (z : ℤ) : PolyComputes (frontTerm z) := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have i := ((a.comp a).pair ((a.comp b).pair b)).comp frontAddrProgram
  unfold frontTerm
  simpa only [Function.comp_def] using i.pair (const_computes (Signed.encode z))

def frontUpper (w : List Bool) :=
  pairBits (WordList.cons (frontTerm 1 w) [],Signed.encode 1)

noncomputable def frontUpperProgram : PolyComputes frontUpper := by
  have h := (frontTermProgram 1).pair (const_computes [])
  unfold frontUpper
  simpa only [WordList.cons,Function.comp_def,List.singleton_append] using
    ((const_computes [true]).append h).pair (const_computes (Signed.encode 1))

theorem front_term (z : ℤ) (n x y : ℕ) :
    frontTerm z (pairBits (pairBits (n.bits,x.bits),y.bits)) = termWord (z,frontIndex n x y) := by
  simp only [frontTerm,frontAddr,extractPrefix_pairBits,discardPrefix_pairBits,value_bits,termWord]

theorem front_upper (n x y : ℕ) :
    frontUpper (pairBits (pairBits (n.bits,x.bits),y.bits)) =
      sparseWord ([(1,frontIndex n x y)],1) := by
  rw [frontUpper,front_term]
  rfl

def frontMinus (x : List Bool) :=
  Signed.encode (Signed.decode (extractPrefix x) + Signed.decode
    (Signed.encode (-Signed.decode (false :: discardPrefix x))))

noncomputable def frontMinusProgram : PolyComputes frontMinus := by
  have neg := ((const_computes [false]).append discardPrefix_computes).comp Signed.neg_computes
  have h := (extractPrefix_computes.pair neg).comp Signed.add_computes
  unfold frontMinus
  simpa only [Function.comp_def,extractPrefix_pairBits,discardPrefix_pairBits,
    List.singleton_append] using h

theorem front_minus (B d : ℕ) :
    frontMinus (pairBits (Signed.encode B,d.bits)) = Signed.encode ((B:ℤ)-d) := by
  have e : false :: d.bits = Signed.encode d := by simp [Signed.encode]
  simp only [frontMinus,extractPrefix_pairBits,discardPrefix_pairBits,e,Signed.encode_decode,sub_eq_add_neg]

noncomputable def frontMake (w : List Bool) :=
  let d := extractPrefix w
  let book := extractPrefix d
  let x := discardPrefix w
  let B := false :: discardPrefix d
  let a := WordList.Lookup.run (pairBits (x,book))
  let p := extractPrefix a
  let m := discardPrefix a
  let c := pairBits (WordList.lengthBits book,x)
  let pos := pairBits (WordList.mapWith (frontTerm 1) (pairBits (c,p)),B)
  let neg := pairBits (WordList.mapWith (frontTerm (-1)) (pairBits (c,m)),
    frontMinus (pairBits (B,WordList.lengthBits m)))
  let upper := WordList.mapWith frontUpper (pairBits (c,WordList.Indices.run book))
  WordList.cons pos (WordList.cons neg upper)

noncomputable def frontMakeProgram : PolyComputes frontMake := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have book := a.comp a
  have B := (const_computes [false]).append (a.comp b)
  have row := (b.pair book).comp WordList.Lookup.run_computes
  have c := (book.comp WordList.lengthBits_computes).pair b
  have pos := ((c.pair (row.comp a)).comp (WordList.mapWith_computes (frontTermProgram 1))).pair B
  have bound := (B.pair ((row.comp b).comp WordList.lengthBits_computes)).comp frontMinusProgram
  have neg := ((c.pair (row.comp b)).comp (WordList.mapWith_computes (frontTermProgram (-1)))).pair bound
  have up := (c.pair (book.comp WordList.Indices.run_computes)).comp
    (WordList.mapWith_computes frontUpperProgram)
  have tag := const_computes [true]
  have h := tag.append (pos.pair (tag.append (neg.pair up)))
  unfold frontMake
  simpa only [Function.comp_def,WordList.cons,List.singleton_append] using h

theorem front_make (as : List FrontRow) (B x : ℕ) (hx : x < as.length) :
    frontMake (pairBits (pairBits (frontBook as,B.bits),x.bits)) =
      sparseList (frontBlock as.length B x (as[x]?.getD ([],[]))) := by
  have b : false :: B.bits = Signed.encode B := by simp [Signed.encode]
  simp only [frontMake,frontBook,extractPrefix_pairBits,discardPrefix_pairBits,
    WordList.Lookup.run_encode,List.getElem?_map,List.getElem?_eq_getElem hx,Option.map_some,
    Option.getD_some,frontEdge,WordList.lengthBits_encode,WordList.Indices.run_encode,
    slotWords,List.length_map,b,front_minus,WordList.mapWith_encode,List.map_map,Function.comp_def,
    front_term,front_upper,frontBlock,sparseList,List.map_cons,
    List.cons_append,List.nil_append]
  simp only [sparseWord,List.map_map,Function.comp_def,WordList.encode]


def frontStack (x : List Bool) := WordList.Fold.context x ++ WordList.Fold.accum x

noncomputable def frontStackProgram : PolyComputes frontStack :=
  WordList.Fold.context_computes.append WordList.Fold.accum_computes

theorem front_one (a w : List Bool) :
    WordList.Fold.operation frontStack [] a w = w ++ a := by
  change frontStack (WordList.Fold.pack [] w a) = _
  rw [frontStack,WordList.Fold.context_pack,WordList.Fold.accum_pack]

theorem front_bound (ws : List (List Bool)) (a : List Bool) :
    (ws.foldl (fun t w => w ++ t) a).length ≤ a.length+(WordList.encode ws).length := by
  induction ws generalizing a with
  | nil => simp
  | cons w ws ih =>
    rw [List.foldl_cons]
    apply (ih _).trans
    rw [WordList.encode,WordList.length_cons,List.length_append]
    omega

noncomputable def frontFlat (x : List Bool) :=
  WordList.Fold.run frontStack (2*Polynomial.X) (WordList.Fold.pack (WordList.reverse x) [] [])

noncomputable def frontFlatProgram : PolyComputes frontFlat := by
  have p := WordList.Fold.pack_computes WordList.reverse_computes (const_computes []) (const_computes [])
  have h := p.comp (WordList.Fold.run_computes frontStackProgram (2*Polynomial.X))
  unfold frontFlat
  simpa only [Function.comp_def] using h

theorem front_flat (ws : List (List Bool)) :
    frontFlat (WordList.encode ws) = ws.flatten := by
  have eq : WordList.Fold.operation frontStack [] = (fun t w => w ++ t) := by
    funext a b
    exact front_one a b
  have acc : ws.reverse.foldl (WordList.Fold.operation frontStack []) [] = ws.flatten := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      rw [List.reverse_cons,List.foldl_append,ih,List.foldl_cons,List.foldl_nil,front_one,List.flatten_cons]
  rw [frontFlat,WordList.reverse_encode,← acc]
  apply WordList.Fold.run_encode _ _ _ _ _ (WordList.encode ws.reverse).length
  · intro j
    rw [eq]
    apply (front_bound _ _).trans
    have e := WordList.length_encode_append (ws.reverse.take j) (ws.reverse.drop j)
    rw [List.take_append_drop] at e
    simp only [List.length_nil]
    omega
  · rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,WordList.Fold.length_pack]
    omega



theorem front_flat_rows (blocks : List (List SparseRow)) :
    (blocks.map sparseList).flatten = sparseList blocks.flatten := by
  induction blocks with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons,List.flatten_cons,ih,List.flatten_cons]
    simp only [sparseList,List.map_append,WordList.encode_append]

noncomputable def frontGen (w : List Bool) :=
  frontFlat (WordList.mapWith frontMake (pairBits (w, WordList.Indices.run (extractPrefix w))))

noncomputable def frontGenProgram : PolyComputes frontGen := by
  have p := id_computes.pair (extractPrefix_computes.comp WordList.Indices.run_computes)
  have h := (p.comp (WordList.mapWith_computes frontMakeProgram)).comp frontFlatProgram
  unfold frontGen
  simpa only [Function.comp_def,id_eq] using h

theorem front_gen (as : List FrontRow) (B : ℕ) :
    frontGen (pairBits (frontBook as,B.bits)) = sparseList (frontRows as B) := by
  have h : WordList.Indices.run (frontBook as) = slotWords (List.range as.length) := by
    rw [frontBook, WordList.Indices.run_encode,List.length_map,slotWords]
  simp only [frontGen,extractPrefix_pairBits,h,slotWords,WordList.mapWith_encode,
    front_flat,List.map_map,Function.comp_def,frontRows,List.flatMap_def,← front_flat_rows]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro x hx
  exact front_make as B x (List.mem_range.mp hx)

def frontTail (n : ℕ) (q : SparseTrial) :=
  pairBits (WordList.encode (List.replicate q.key.plan.base.cols []),
    sparseList (q.rows.drop (n*(n+2))))

def frontTails (n : ℕ) (ts : List SparseTrial) := WordList.encode (ts.map (frontTail n))

noncomputable def frontFill (x : List Bool) :=
  let ctx := extractPrefix x
  let b := discardPrefix x
  let tail := WordList.Lookup.run (pairBits (b,discardPrefix ctx))
  let xs := frontGen (pairBits (extractPrefix ctx,b))
  pairBits (extractPrefix tail,xs ++ discardPrefix tail)

noncomputable def frontFillProgram : PolyComputes frontFill := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have tail := (b.pair (a.comp b)).comp WordList.Lookup.run_computes
  have xs := ((a.comp a).pair b).comp frontGenProgram
  have h := (tail.comp a).pair (xs.append (tail.comp b))
  unfold frontFill
  simpa only [Function.comp_def] using h

theorem front_fill (as : List FrontRow) (ts : List SparseTrial)
    (ok : FrontOK as ts) (b : ℕ) (hb : b < ts.length) :
    frontFill (pairBits (pairBits (frontBook as,frontTails as.length ts),b.bits)) =
      sparseBody ts[b] := by
  have h := ok b ts[b] (List.getElem?_eq_getElem hb)
  have he := congrArg sparseList h
  simp only [sparseList,List.map_append,WordList.encode_append] at he
  simp only [frontFill,extractPrefix_pairBits,discardPrefix_pairBits,front_gen,frontTails,
    WordList.Lookup.run_encode,List.getElem?_map,List.getElem?_eq_getElem hb,Option.map_some,
    Option.getD_some,frontTail,sparseBody,sparseList,← he]

def frontInput (z : List FrontRow × List SparseTrial × List Bool) :=
  pairBits (pairBits (frontBook z.1,frontTails z.1.length z.2.1),z.2.2)

noncomputable def frontStage (x : List Bool) :=
  let ctx := extractPrefix x
  pairBits (WordList.mapWith frontFill (pairBits (ctx, WordList.Indices.run (discardPrefix ctx))),
    discardPrefix x)

noncomputable def frontStageProgram : PolyComputes frontStage := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have i := (a.comp b).comp WordList.Indices.run_computes
  have h := ((a.pair i).comp (WordList.mapWith_computes frontFillProgram)).pair b
  unfold frontStage
  simpa only [Function.comp_def] using h

theorem front_stage (as : List FrontRow) (ts : List SparseTrial) (t : List Bool)
    (ok : FrontOK as ts) :
    frontStage (frontInput (as,ts,t)) = sparseInput (ts,t) := by
  have h : WordList.Indices.run (frontTails as.length ts) = slotWords (List.range ts.length) := by
    rw [frontTails,WordList.Indices.run_encode,List.length_map,slotWords]
  simp only [frontStage,frontInput,extractPrefix_pairBits,discardPrefix_pairBits,
    h,slotWords,WordList.mapWith_encode,List.map_map,Function.comp_def,sparseInput]
  refine congrArg (fun ws => pairBits (WordList.encode ws,t)) ?_
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    rw [List.getElem_map,List.getElem_range,List.getElem_map]
    exact front_fill as ts ok j (by simpa using hj')

#print axioms slotWords
#print axioms termWord
#print axioms sparseWord
#print axioms sparseList
#print axioms keyWord
#print axioms keyList
#print axioms keyBody
#print axioms wireInput
#print axioms slate_injective
#print axioms term_inj
#print axioms sparse_inj
#print axioms sparseMatch
#print axioms sparseMatchProgram
#print axioms sparse_match
#print axioms firstRun
#print axioms firstRunProgram
#print axioms first_run
#print axioms selectTerm
#print axioms selectTermProgram
#print axioms select_term
#print axioms coeffWord
#print axioms coeffWordProgram
#print axioms coeff_word
#print axioms sparseItem
#print axioms sparseItemProgram
#print axioms columnIndices
#print axioms sparse_item
#print axioms sparseBody
#print axioms sparsePrepare
#print axioms sparsePrepareProgram
#print axioms sparse_prepare
#print axioms sparseInput
#print axioms sparseStage
#print axioms sparseStageProgram
#print axioms sparse_stage
#print axioms frontEdge
#print axioms frontBook
#print axioms frontAddr
#print axioms frontAddrProgram
#print axioms frontTerm
#print axioms frontTermProgram
#print axioms frontUpper
#print axioms frontUpperProgram
#print axioms front_term
#print axioms front_upper
#print axioms frontMinus
#print axioms frontMinusProgram
#print axioms front_minus
#print axioms frontMake
#print axioms frontMakeProgram
#print axioms front_make
#print axioms frontStack
#print axioms frontStackProgram
#print axioms front_one
#print axioms front_bound
#print axioms frontFlat
#print axioms frontFlatProgram
#print axioms front_flat
#print axioms front_flat_rows
#print axioms frontGen
#print axioms frontGenProgram
#print axioms front_gen
#print axioms frontTail
#print axioms frontTails
#print axioms frontFill
#print axioms frontFillProgram
#print axioms front_fill
#print axioms frontInput
#print axioms frontStage
#print axioms frontStageProgram
#print axioms front_stage
end CorrelationClustering.Astra.UnitBox

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History
open BinaryPhaseFirst

set_option maxHeartbeats 300000

theorem slate_input {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    quillLPInput G r = frontInput (frontGraph G.pos G.neg,relayTrials G r,relaySuffix n) := by
  rw [frontInput,(front_size G.pos G.neg).1]
  rfl

noncomputable def slateBuild := sparseStage ∘ frontStage

noncomputable def slateBuildProgram : PolyComputes slateBuild :=
  frontStageProgram.comp sparseStageProgram

def slateInput {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :=
  wireInput ((relayTrials G r).map SparseTrial.key,relaySuffix n)

theorem slate_build {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    slateBuild (quillLPInput G r) = slateInput G r := by
  rw [slate_input,slateBuild,Function.comp_apply,front_stage _ _ _ (relay_graph G r).1,sparse_stage]
  rfl

noncomputable def slateMachine (r : ℕ) :=
  Composition.program (quillSetup r) slateBuildProgram.program

noncomputable def slateCost := slateBuildProgram.time.comp quillTapeBound + quillCost

noncomputable def slateBound := slateBuildProgram.lengthPolynomial.comp quillTapeBound

theorem slate_size {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    (slateInput G r).length ≤ slateBound.eval (clockCap n r) := by
  rw [slateBound,Polynomial.eval_comp,← slate_build]
  exact (slateBuildProgram.length_bound _).trans (polynomial_monotone _ (quill_lp_size G r))

theorem slate_machine {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    Nonempty (Turing.TM2OutputsInTime (slateMachine r).machine (flareInput G)
      (some (slateInput G r)) (slateCost.eval (clockCap n r))) := by
  obtain ⟨prior⟩ := quill_setup G r
  have h := slateBuildProgram.outputs (quillLPInput G r)
  rw [slate_build] at h
  have last : Turing.TM2OutputsInTime slateBuildProgram.program.machine
      (quillLPInput G r) (some (slateInput G r))
      (slateBuildProgram.time.eval (quillTapeBound.eval (clockCap n r))) :=
    ⟨h.toEvalsTo,h.steps_le_m.trans (polynomial_monotone _ (quill_lp_size G r))⟩
  rw [slateCost,Polynomial.eval_add,Polynomial.eval_comp]
  exact ⟨Composition.outputs (quillSetup r) slateBuildProgram.program prior last⟩

def SlateSolver (f : Tape → Tape) :=
  ∀ {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ), 2 ≤ n → 0 < r →
    RootResult ((relayTrials G r).map SparseTrial.key) (relaySuffix n) (f (slateInput G r))

theorem slate_solver {f : Tape → Tape} (ok : SlateSolver f) : QuillSolver (f ∘ slateBuild) := by
  intro n G r hn hr
  rw [Function.comp_apply,slate_build]
  exact ok G r hn hr

theorem slate_front {f : Tape → Tape} (p : PolyComputes f) (ok : SlateSolver f)
    {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) (hr : 0 < r) :
    RelayFront (Composition.program (slateMachine r) p.program)
      (p.time.comp slateBound + slateCost) G r (flareInput G) := by
  obtain ⟨prior⟩ := slate_machine G r
  have h := p.outputs (slateInput G r)
  have last : Turing.TM2OutputsInTime p.program.machine (slateInput G r)
      (some (f (slateInput G r))) (p.time.eval (slateBound.eval (clockCap n r))) :=
    ⟨h.toEvalsTo,h.steps_le_m.trans (polynomial_monotone _ (slate_size G r))⟩
  refine ⟨_,ok G r hn hr,?_⟩
  rw [Polynomial.eval_add,Polynomial.eval_comp]
  exact ⟨Composition.outputs (slateMachine r) p.program prior last⟩

#print axioms slate_input
#print axioms slateBuild
#print axioms slateBuildProgram
#print axioms slateInput
#print axioms slate_build
#print axioms slateMachine
#print axioms slateCost
#print axioms slateBound
#print axioms slate_size
#print axioms slate_machine
#print axioms SlateSolver
#print axioms slate_solver
#print axioms slate_front
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
