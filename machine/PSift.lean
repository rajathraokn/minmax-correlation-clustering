import PTip
import CorrelationClustering.AstraDeviceSiftCount

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst

noncomputable def siftPack (x : Tape) :=
  let v := extractPrefix x
  let bs := extractPrefix v
  let ctx := pairBits (pairBits (WordList.lengthBits bs,discardPrefix v),discardPrefix x)
  let ws := WordList.reverse (selectVertices bs)
  let a := WordList.Fold.run trunkOp (2*Polynomial.X) (WordList.Fold.pack ws ctx [])
  a

noncomputable def siftPackProgram : PolyComputes siftPack := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have bs := a.comp a
  have c := ((bs.comp WordList.lengthBits_computes).pair (a.comp b)).pair b
  have ws := (bs.comp selectProgram).comp WordList.reverse_computes
  have p := WordList.Fold.pack_computes ws c (const_computes [])
  have f := p.comp (WordList.Fold.run_computes trunkOpProgram (2*Polynomial.X))
  simpa only [siftPack,Function.comp_def] using f

theorem sift_pack (bs : Tape) (u : ℕ) (xs : List ℚ) :
    siftPack (trunkInput bs u xs) =
      addrWords (trunkPack bs.length u xs (flagPoints bs)) := by
  let vs := (flagPoints bs).reverse
  let ctx := trunkContext bs.length u xs
  let ws := vs.map Nat.bits
  have len : WordList.lengthBits (flagWords bs) = bs.length.bits := by
    rw [flagWords,WordList.lengthBits_encode,List.length_map]
  have e : WordList.reverse (addrWords (flagPoints bs)) = WordList.encode ws := by
    rw [addrWords,WordList.reverse_encode,← List.map_reverse]
  simp only [siftPack,trunkInput,extractPrefix_pairBits,discardPrefix_pairBits,len,select_vertices,e]
  change WordList.Fold.run trunkOp (2*Polynomial.X)
    (WordList.Fold.pack (WordList.encode ws) ctx []) = _
  rw [WordList.Fold.run_encode trunkOp (2*Polynomial.X) ctx [] ws (WordList.encode ws).length]
  · exact trunk_fold bs.length u xs vs []
  · intro j
    apply (trunk_budget _ _ _).trans
    simpa only [List.length_nil,add_zero] using WordList.length_encode_take ws j
  · rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,WordList.Fold.length_pack]
    omega

noncomputable def siftMember (x : Tape) :=
  !(decide (WordList.Find.run cullEqual (pairBits (discardPrefix x,extractPrefix x)) = []))

noncomputable def siftMemberProgram : PolyComputes (fun x => [siftMember x]) := by
  have t := (discardPrefix_computes.pair extractPrefix_computes).comp
    (WordList.Find.run_computes cullEqualProgram)
  have h := (t.comp isEmpty_computes).cond (const_computes [false]) (const_computes [true])
  have lift (b : Bool) : [!b] = (if b then [false] else [true]) := by cases b <;> rfl
  simpa only [siftMember,Function.comp_def,lift] using h

theorem sift_member (is : List ℕ) (i : ℕ) :
    siftMember (pairBits (addrWords is,i.bits)) = decide (i ∈ is) := by
  have inj : Function.Injective Nat.bits := by
    intro x y h
    simpa only [value_bits] using congrArg value h
  apply Bool.eq_iff_iff.mpr
  rw [siftMember,discardPrefix_pairBits,extractPrefix_pairBits,Bool.not_eq_true',
    decide_eq_false_iff_not,addrWords,WordList.Find.run_encode,
    BinaryOpeningActivity.optionEncode_nil_iff,List.find?_eq_none]
  simp [cull_equal,inj.eq_iff]

noncomputable def siftRoots (x : Tape) :=
  let ids := WordList.Indices.run (extractPrefix (extractPrefix x))
  WordList.filterWith siftMember (pairBits (siftPack x,ids))

noncomputable def siftRootsProgram : PolyComputes siftRoots := by
  have a := extractPrefix_computes
  have ids := (a.comp a).comp WordList.Indices.run_computes
  have h := (siftPackProgram.pair ids).comp (WordList.filterWith_computes siftMemberProgram)
  simpa only [siftRoots,Function.comp_def] using h

theorem sift_roots (bs : Tape) (u : ℕ) (xs : List ℚ) :
    siftRoots (trunkInput bs u xs) = addrWords (rankRoots bs u xs) := by
  have e : extractPrefix (extractPrefix (trunkInput bs u xs)) = flagWords bs := by
    rw [trunkInput,extractPrefix_pairBits,extractPrefix_pairBits]
  have h : WordList.Indices.run (flagWords bs) = WordList.encode ((List.range bs.length).map Nat.bits) := by
    rw [flagWords,WordList.Indices.run_encode,List.length_map]
  rw [siftRoots,e,h,sift_pack,WordList.filterWith_encode,List.filter_map]
  simp only [Function.comp_def,sift_member]
  rfl

def siftEdge (p : ℕ × ℕ) := pairBits (p.1.bits,p.2.bits)
def siftEdges (ps : List (ℕ × ℕ)) := WordList.encode (ps.map siftEdge)

noncomputable def siftRow (x : Tape) :=
  WordList.mapWith id (pairBits (discardPrefix x,extractPrefix x))

noncomputable def siftRowProgram : PolyComputes siftRow := by
  have h := (discardPrefix_computes.pair extractPrefix_computes).comp
    (WordList.mapWith_computes id_computes)
  simpa only [siftRow,Function.comp_def] using h

noncomputable def siftProduct (x : Tape) :=
  WordList.flatMapWith siftRow (pairBits (x,x))

noncomputable def siftProductProgram : PolyComputes siftProduct := by
  have h := (id_computes.pair id_computes).comp (WordList.flatMapWith_computes siftRowProgram)
  simpa only [siftProduct,Function.comp_def,id_eq] using h

theorem sift_product (is : List ℕ) :
    siftProduct (addrWords is) = siftEdges (is.product is) := by
  rw [siftProduct,addrWords,WordList.flatMapWith_encode _ _ _
    (fun x => is.map fun i => pairBits (x,i.bits))]
  · simp only [siftEdges,siftEdge,List.product,List.flatMap_map,List.map_flatMap,
      List.map_map,Function.comp_def]
  · intro w _
    simp only [siftRow,extractPrefix_pairBits,discardPrefix_pairBits,WordList.mapWith_encode,
      List.map_map,Function.comp_def,id_eq]

def siftContext (n : ℕ) (xs : List ℚ) := pairBits (n.bits,RationalArray.encode xs)

noncomputable def siftValue (x : Tape) :=
  let v := extractPrefix x
  let e := discardPrefix x
  let z := pairBits (pairBits (extractPrefix v,discardPrefix e),discardPrefix v)
  distAt (pairBits (z,extractPrefix e))

noncomputable def siftValueProgram : PolyComputes siftValue := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have z := ((a.comp a).pair (b.comp b)).pair (a.comp b)
  have f := (z.pair (b.comp a)).comp atProgram
  simpa only [siftValue,Function.comp_def] using f

theorem sift_value (n : ℕ) (xs : List ℚ) (p : ℕ × ℕ) :
    siftValue (pairBits (siftContext n xs,siftEdge p)) = BinaryRational.encode (rankWeight n xs p) := by
  simp only [siftValue,siftContext,siftEdge,discardPrefix_pairBits,extractPrefix_pairBits]
  exact dist_at n p.2 p.1 xs

noncomputable def siftLE (x : Tape) :=
  let v := extractPrefix x
  let b := siftValue (pairBits (extractPrefix v,discardPrefix x))
  rationalLE (pairBits (b,siftValue v))

noncomputable def siftLEProgram : PolyComputes (fun x => [siftLE x]) := by
  have a := extractPrefix_computes
  have b := ((a.comp a).pair discardPrefix_computes).comp siftValueProgram
  have f := (b.pair (a.comp siftValueProgram)).comp rationalLEProgram
  simpa only [siftLE,Function.comp_def] using f

noncomputable def siftNeg {p : Tape → Bool} (h : PolyComputes (fun x => [p x])) :
    PolyComputes (fun x => [!p x]) := by
  have t := h.cond (const_computes [false]) (const_computes [true])
  convert t using 1
  funext x
  cases p x <;> rfl

theorem sift_le (n : ℕ) (xs : List ℚ) (a b : ℕ × ℕ) :
    siftLE (pairBits (pairBits (siftContext n xs,siftEdge a),siftEdge b)) = rankLE n xs a b := by
  simp only [siftLE,discardPrefix_pairBits,extractPrefix_pairBits,sift_value,rationalLE,
    BinaryRational.decode_encode,rankLE]

noncomputable def siftOp (x : Tape) :=
  let d := discardPrefix x
  let w := extractPrefix d
  let t := pairBits (pairBits (extractPrefix x,w),discardPrefix d)
  let l := WordList.filterWith (fun z => !siftLE z) t
  let r := WordList.filterWith siftLE t
  l ++ (true :: pairBits (w,r))

noncomputable def siftOpProgram : PolyComputes siftOp := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have w := b.comp a
  have t := (a.pair w).pair (b.comp b)
  have l := t.comp (WordList.filterWith_computes (siftNeg siftLEProgram))
  have r := t.comp (WordList.filterWith_computes siftLEProgram)
  have h := l.append ((const_computes [true]).append (w.pair r))
  simpa only [siftOp,Function.comp_def,List.cons_append,List.nil_append] using h

theorem sift_op (n : ℕ) (xs : List ℚ) (a : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    WordList.Fold.operation siftOp (siftContext n xs) (siftEdges a) (siftEdge p) =
      siftEdges (rankStep (rankLE n xs) a p) := by
  simp only [WordList.Fold.operation,siftOp,extractPrefix_pairBits,discardPrefix_pairBits,
    siftEdges,WordList.filterWith_encode,List.filter_map,Function.comp_def,sift_le,rankStep,
    List.map_append,List.map_cons,WordList.encode_append]
  rfl

theorem sift_loop (n : ℕ) (xs : List ℚ) (ps a : List (ℕ × ℕ)) :
    (ps.map siftEdge).foldl (WordList.Fold.operation siftOp (siftContext n xs)) (siftEdges a) =
      siftEdges (ps.foldl (rankStep (rankLE n xs)) a) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => rw [List.map_cons,List.foldl_cons,sift_op,ih,List.foldl_cons]

noncomputable def siftSort (x : Tape) :=
  let v := extractPrefix (extractPrefix x)
  let c := pairBits (WordList.lengthBits v,discardPrefix x)
  let ws := WordList.reverse (siftProduct (siftRoots x))
  WordList.Fold.run siftOp (2*Polynomial.X) (WordList.Fold.pack ws c [])

noncomputable def siftSortProgram : PolyComputes siftSort := by
  have a := extractPrefix_computes
  have c := ((a.comp a).comp WordList.lengthBits_computes).pair discardPrefix_computes
  have ws := (siftRootsProgram.comp siftProductProgram).comp WordList.reverse_computes
  have p := WordList.Fold.pack_computes ws c (const_computes [])
  have f := p.comp (WordList.Fold.run_computes siftOpProgram (2*Polynomial.X))
  simpa only [siftSort,Function.comp_def] using f

theorem sift_sort (bs : Tape) (u : ℕ) (xs : List ℚ) :
    siftSort (trunkInput bs u xs) = siftEdges (rankTree bs u xs) := by
  let ids := rankRoots bs u xs
  let ps := (ids.product ids).reverse
  let ws := ps.map siftEdge
  let ctx := siftContext bs.length xs
  have a : extractPrefix (extractPrefix (trunkInput bs u xs)) = flagWords bs := by
    rw [trunkInput,extractPrefix_pairBits,extractPrefix_pairBits]
  have b : discardPrefix (trunkInput bs u xs) = RationalArray.encode xs := by
    rw [trunkInput,discardPrefix_pairBits]
  have len : WordList.lengthBits (flagWords bs) = bs.length.bits := by
    rw [flagWords,WordList.lengthBits_encode,List.length_map]
  have h : WordList.reverse (siftEdges (ids.product ids)) = WordList.encode ws := by
    rw [siftEdges,WordList.reverse_encode,← List.map_reverse]
  rw [siftSort,a,b,len,sift_roots,sift_product,h]
  change WordList.Fold.run siftOp (2*Polynomial.X) (WordList.Fold.pack (WordList.encode ws) ctx []) = _
  rw [WordList.Fold.run_encode siftOp (2*Polynomial.X) ctx [] ws (WordList.encode ws).length]
  · exact sift_loop bs.length xs ps []
  · intro j
    have e : ((ws.take j).foldl (WordList.Fold.operation siftOp ctx) []).length =
        (WordList.encode (ws.take j)).length := by
      unfold ws ctx
      rw [← List.map_take]
      change (((ps.take j).map siftEdge).foldl (WordList.Fold.operation siftOp
        (siftContext bs.length xs)) (siftEdges [])).length = _
      rw [sift_loop,siftEdges,WordList.length_encode,WordList.length_encode]
      exact sift_budget _ ps j siftEdge
    rw [e]
    exact WordList.length_encode_take ws j
  · rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,WordList.Fold.length_pack]
    omega

noncomputable def siftList (x : Tape) :=
  siftSort (pairBits (extractPrefix x,stretchRun (discardPrefix x)))

noncomputable def siftListProgram : PolyComputes siftList := by
  have p := (extractPrefix_computes.pair (discardPrefix_computes.comp stretchProgram)).comp siftSortProgram
  simpa only [siftList,Function.comp_def] using p

def siftInput (bs : Tape) (u : ℕ) (qs : List ℚ) :=
  pairBits (pairBits (flagWords bs,u.bits),UnitBox.wireRow qs)

theorem sift_list (bs : Tape) (u : ℕ) (qs : List ℚ) :
    siftList (siftInput bs u qs) = siftEdges (rankTree bs u (stretchRows qs)) := by
  have e : UnitBox.wireRow qs = RationalArray.encode qs := by
    induction qs with
    | nil => rfl
    | cons q qs ih => rw [UnitBox.wireRow,ih]; rfl
  rw [siftList,siftInput,extractPrefix_pairBits,discardPrefix_pairBits,e,stretch_run]
  exact sift_sort bs u (stretchRows qs)

theorem sift_sorted (read : Query (Fin n)) (H : Finset (Fin n)) (u : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let Q := (indexedPack vs get u (enumerate vs H)).1.1
    siftList (siftInput (packedMask H) u (denseRows read)) =
      siftEdges ((sortedPairs vs get Q).map rankEdge) := by
  rw [sift_list,rank_tree]

noncomputable def siftProbe (x : Tape) :=
  let ids := WordList.mapWith (extractPrefix ∘ discardPrefix) (pairBits ([],siftList x))
  WordList.lengthBits (cullUnique ids)

noncomputable def siftProbeProgram : PolyComputes siftProbe := by
  have f := discardPrefix_computes.comp extractPrefix_computes
  have ids := ((const_computes []).pair siftListProgram).comp (WordList.mapWith_computes f)
  have p := (ids.comp cullUniqueProgram).comp WordList.lengthBits_computes
  simpa only [siftProbe,Function.comp_def] using p

theorem sift_probe (read : Query (Fin n)) (H : Finset (Fin n)) (u : ℕ) :
    let x := siftInput (packedMask H) u (denseRows read)
    siftProbe x = limbProbe x := by
  intro x
  let ps := rankTree (packedMask H) u (stretchRows (denseRows read))
  have e : WordList.mapWith (extractPrefix ∘ discardPrefix) (pairBits ([],siftEdges ps)) =
      addrWords (ps.map Prod.fst) := by
    simp only [siftEdges,WordList.mapWith_encode,List.map_map,Function.comp_def,
      discardPrefix_pairBits,siftEdge,extractPrefix_pairBits,addrWords]
  have inj : Function.Injective Nat.bits := fun i j h => by
    simpa only [value_bits] using congrArg value h
  unfold x
  rw [siftProbe,sift_list,e,addrWords,cull_unique,List.dedup_map_of_injective inj,
    WordList.lengthBits_encode,List.length_map,← List.card_toFinset]
  rw [sift_count read H u,siftInput,limb_probe]

noncomputable def siftBranch (x : Tape) :=
  let v := extractPrefix x
  let k := extractPrefix v
  let t := discardPrefix v
  let scale := extractPrefix t
  let d := discardPrefix x
  let a := extractPrefix d
  let m := siftProbe a
  let bs := extractPrefix (extractPrefix a)
  let K := WordList.lengthBits k
  let L := (524288*value K*value (WordList.lengthBits scale)).bits
  let data := pairBits (K,pairBits (m,pairBits (scale,pairBits (bs,discardPrefix d))))
  if 2 ≤ value m then shellRun (pairBits (pairBits (k,pairBits (L,discardPrefix t)),data)) else []

noncomputable def siftBranchProgram : PolyComputes siftBranch := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have k := a.comp a
  have t := a.comp b
  have s := t.comp a
  have v := b.comp a
  have m := v.comp siftProbeProgram
  have bs := (v.comp a).comp a
  have K := k.comp WordList.lengthBits_computes
  have L := NatOps.mul (NatOps.mul (const_computes (524288 : ℕ).bits) K) (s.comp WordList.lengthBits_computes)
  have f := K.pair (m.pair (s.pair (bs.pair (b.comp b))))
  have job := ((k.pair (L.pair (t.comp b))).pair f).comp shellProgram
  have p := (NatOps.le (const_computes (2 : ℕ).bits) m).cond job (const_computes [])
  simpa only [siftBranch,Function.comp_def,decide_eq_true_eq,value_bits] using p


noncomputable def siftJoin (x : Tape) :=
  let v := discardPrefix x
  pairBits (extractPrefix v,pairBits (discardPrefix v,siftBranch (extractPrefix x)))

noncomputable def siftJoinProgram : PolyComputes siftJoin := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have h := (b.comp a).pair ((b.comp b).pair (a.comp siftBranchProgram))
  simpa only [siftJoin,Function.comp_def] using h

theorem sift_branch (read : Query (Fin n)) (H : Finset (Fin n)) (k Z B : ℕ) (ys : List ℚ) :
    let x := limbInput k Z B (packedMask H) (denseRows read) ys
    siftBranch x = limbRun x := by
  intro x
  have e := sift_probe read H (128*Z)
  simp only [siftInput] at e
  simp only [siftBranch,limbRun,x,limbInput,discardPrefix_pairBits,extractPrefix_pairBits,e]

theorem sift_join (read : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) (ys : List ℚ) :
    let a := nodeTask read S B r K Z
    let x := twigExpand (budRestore (twigRequest a (budArgs read S B r K Z ys)))
    siftJoin x = limbJoin x := by
  intro a x
  let L := (scaleWord a.k Z).1.2.1
  let M := min (thresholdWord B Z 1).1 n
  let D := min B n
  let t := budLabels (budRows read S B r K Z)
  obtain ⟨H,_,mask,_,_⟩ := twig_machine read S B r K Z
  unfold x
  change siftJoin (twigExpand (budRestore (twigRequest a (L,D,M,D,t,ys)))) =
    limbJoin (twigExpand (budRestore (twigRequest a (L,D,M,D,t,ys))))
  rw [bud_restore _ _ _ _ _ _ _ _ (bud_join read S B r K Z),
    twig_expand _ _ _ _ _ _ _ _ mask]
  have e : siftBranch (limbInput a.k a.Z D (packedMask H) a.qs ys) =
      limbRun (limbInput a.k a.Z D (packedMask H) a.qs ys) :=
    sift_branch read H _ _ _ _
  unfold a at e
  simp only [siftJoin,limbJoin,limbRequest,extractPrefix_pairBits,discardPrefix_pairBits,e]

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 9000000

noncomputable def siftBatchProgram :
    PolyComputes (((((((((((bundleRun ∘ refill) ∘ sheetRestore) ∘ gateInsert) ∘ weaveRestore) ∘ sproutMake) ∘ cullMake) ∘ siftJoin) ∘ twigExpand) ∘ budRestore) ∘ stemRestore) ∘ tipRestore) :=
  tipRestoreProgram.comp (stemRestoreProgram.comp (budRestoreProgram.comp
    (twigExpandProgram.comp (siftJoinProgram.comp cullBatchProgram))))

theorem sift_machine_rate (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    let P := siftBatchProgram.time.comp twigBound
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    ∃ costs : List ℕ, List.Forall₂
      (preparedCost siftBatchProgram budValid tipRequest)
      (runTasks G r) costs ∧
    (2 ≤ n → ((zTotal G r + costs.sum : ℕ) : ℝ) ≤
      (9 + (priceConstant P : ℝ)) * ((n : ℝ)^(1600720/δ))^(priceDegree P)) := by
  apply prepared_rate siftBatchProgram twigBound budValid tipRequest G ε he q
  intro r a ha
  obtain ⟨w,S,D,K,Z,rfl⟩ := weave_run G r a ha
  let a := nodeTask w S D r K Z
  let L := (scaleWord a.k Z).1.2.1
  let B := min D n
  let M := min (thresholdWord D Z 1).1 n
  let jobs := (UnitBox.wireSplit a.v).2
  obtain ⟨ok,ds,hm⟩ := bud_actual w S D r K Z
  obtain ⟨ys,eq,len⟩ := bud_supply G w S D r K Z ha
  have valid : budValid a (budArgs w S D r K Z ys) := ⟨n,w,S,D,r,K,Z,ys,rfl,rfl,eq,ok⟩
  refine ⟨_,valid,?_,(tip_length _ _).trans ((stem_length _ _).trans len)⟩
  have h := repack_run G r a ha
  rw [Function.comp_apply,tip_restore _ _ valid,Function.comp_apply,stem_restore _ _ valid,Function.comp_apply,Function.comp_apply,Function.comp_apply,
    sift_join w S D r K Z ys,eq,Function.comp_apply,
    cull_make a (L,B,M,jobs) w S rfl rfl,Function.comp_apply,
    sprout_make a (cullFields a (L,B,M,jobs)) ok w S ds rfl rfl hm]
  exact weave_word a L (sproutList a (cullData a L B M jobs)) h ok.2.2.2.2


#print axioms siftPack
#print axioms siftPackProgram
#print axioms sift_pack
#print axioms siftMember
#print axioms siftMemberProgram
#print axioms sift_member
#print axioms siftRoots
#print axioms siftRootsProgram
#print axioms sift_roots
#print axioms siftEdge
#print axioms siftEdges
#print axioms siftRow
#print axioms siftRowProgram
#print axioms siftProduct
#print axioms siftProductProgram
#print axioms sift_product
#print axioms siftContext
#print axioms siftValue
#print axioms siftValueProgram
#print axioms sift_value
#print axioms siftLE
#print axioms siftLEProgram
#print axioms siftNeg
#print axioms sift_le
#print axioms siftOp
#print axioms siftOpProgram
#print axioms sift_op
#print axioms sift_loop
#print axioms siftSort
#print axioms siftSortProgram
#print axioms sift_sort
#print axioms siftList
#print axioms siftListProgram
#print axioms siftInput
#print axioms sift_list
#print axioms sift_sorted
#print axioms siftProbe
#print axioms siftProbeProgram
#print axioms sift_probe
#print axioms siftBranch
#print axioms siftBranchProgram
#print axioms siftJoin
#print axioms siftJoinProgram
#print axioms sift_branch
#print axioms sift_join
#print axioms siftBatchProgram
#print axioms sift_machine_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
