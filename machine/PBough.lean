import PGraft
import CorrelationClustering.AstraDeviceBoughTree

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst


theorem bough_member (es : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    siftMember (pairBits (siftEdges es,siftEdge p)) = decide (p ∈ es) := by
  have inj : Function.Injective siftEdge := by
    intro x y h
    apply Prod.ext
    · simpa only [siftEdge,extractPrefix_pairBits,value_bits] using
        congrArg (fun w => value (extractPrefix w)) h
    · simpa only [siftEdge,discardPrefix_pairBits,value_bits] using
        congrArg (fun w => value (discardPrefix w)) h
  apply Bool.eq_iff_iff.mpr
  rw [siftMember,discardPrefix_pairBits,extractPrefix_pairBits,Bool.not_eq_true',
    decide_eq_false_iff_not,siftEdges,WordList.Find.run_encode,
    BinaryOpeningActivity.optionEncode_nil_iff,List.find?_eq_none]
  simp [cull_equal]
  constructor
  · rintro ⟨_,i,j,h,eq,he⟩
    rw [inj (he.trans eq.symm)]
    exact h
  · intro h
    exact ⟨_,p.1,p.2,h,rfl,rfl⟩

noncomputable def boughTest (x : Tape) :=
  let p := discardPrefix x
  if siftMember x then true else
    siftMember (pairBits (extractPrefix x,pairBits (discardPrefix p,extractPrefix p)))

noncomputable def boughTestProgram : PolyComputes (fun x => [boughTest x]) := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have r := (a.pair ((b.comp b).pair (b.comp a))).comp siftMemberProgram
  have h := siftMemberProgram.cond (const_computes [true]) r
  have f (p q : Bool) : [if p then true else q] = (if p then [true] else [q]) := by cases p <;> rfl
  simpa only [boughTest,Function.comp_def,f] using h

theorem bough_test (es : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    boughTest (pairBits (siftEdges es,siftEdge p)) = boughHit es p := by
  have h : pairBits (discardPrefix (siftEdge p),extractPrefix (siftEdge p)) = siftEdge p.swap := by
    rw [siftEdge,discardPrefix_pairBits,extractPrefix_pairBits]; rfl
  rw [boughTest,discardPrefix_pairBits,extractPrefix_pairBits,h,bough_member,bough_member,boughHit]
  cases decide (p ∈ es) <;> rfl

noncomputable def boughOp (x : Tape) :=
  let d := discardPrefix x
  let a := discardPrefix d
  let p := extractPrefix d
  if boughTest (pairBits (extractPrefix x,p)) then
    if boughTest (pairBits (a,p)) then a else true :: d
  else a

noncomputable def boughOpProgram : PolyComputes boughOp := by
  have v := extractPrefix_computes
  have d := discardPrefix_computes
  have p := d.comp v
  have a := d.comp d
  have h := ((v.pair p).comp boughTestProgram).cond
    (((a.pair p).comp boughTestProgram).cond a (d.comp (prefix_computes true))) a
  simpa only [boughOp,Function.comp_def] using h

theorem bough_op (es a : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    WordList.Fold.operation boughOp (siftEdges es) (siftEdges a) (siftEdge p) =
      siftEdges (boughStep es a p) := by
  simp only [WordList.Fold.operation,boughOp,extractPrefix_pairBits,discardPrefix_pairBits,
    bough_test,boughStep]
  cases boughHit es p <;> cases boughHit a p <;> rfl

theorem bough_fold (es ps a : List (ℕ × ℕ)) :
    (ps.map siftEdge).foldl (WordList.Fold.operation boughOp (siftEdges es)) (siftEdges a) =
      siftEdges (ps.foldl (boughStep es) a) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => rw [List.map_cons,List.foldl_cons,bough_op,ih,List.foldl_cons]

theorem bough_size (es ps : List (ℕ × ℕ)) :
    (siftEdges (ps.foldl (boughStep es) [])).length ≤ (siftEdges ps).length := by
  have e : (ps.foldl (boughStep es) []).Sublist ps.reverse := by
    simpa only [List.append_nil] using bough_sublist es ps []
  have h := graft_le (e.map siftEdge)
  rw [List.map_reverse,WordList.length_encode_reverse] at h
  exact h

noncomputable def boughLoop (x : Tape) :=
  let ids := WordList.Indices.run (extractPrefix x)
  let ws := WordList.reverse (siftProduct ids)
  WordList.Fold.run boughOp (2*Polynomial.X) (WordList.Fold.pack ws (discardPrefix x) [])

noncomputable def boughLoopProgram : PolyComputes boughLoop := by
  have ids := extractPrefix_computes.comp WordList.Indices.run_computes
  have ws := (ids.comp siftProductProgram).comp WordList.reverse_computes
  have p := WordList.Fold.pack_computes ws discardPrefix_computes (const_computes [])
  have f := p.comp (WordList.Fold.run_computes boughOpProgram (2*Polynomial.X))
  simpa only [boughLoop,Function.comp_def] using f

theorem bough_loop (bs : Tape) (es : List (ℕ × ℕ)) :
    boughLoop (pairBits (flagWords bs,siftEdges es)) = siftEdges (boughEdges bs.length es) := by
  let ids := List.range bs.length
  let ps := (ids.product ids).reverse
  let ws := ps.map siftEdge
  have e : WordList.Indices.run (flagWords bs) = addrWords ids := by
    rw [flagWords,WordList.Indices.run_encode,List.length_map,addrWords]
  have h : WordList.reverse (siftEdges (ids.product ids)) = WordList.encode ws := by
    rw [siftEdges,WordList.reverse_encode,← List.map_reverse]
  rw [boughLoop,extractPrefix_pairBits,discardPrefix_pairBits,e,sift_product,h]
  rw [WordList.Fold.run_encode boughOp (2*Polynomial.X) (siftEdges es) [] ws
    (WordList.encode ws).length]
  · change (ps.map siftEdge).foldl (WordList.Fold.operation boughOp (siftEdges es))
      (siftEdges []) = _
    rw [bough_fold]
    rfl
  · intro j
    change ((ps.map siftEdge).take j |>.foldl (WordList.Fold.operation boughOp (siftEdges es))
      (siftEdges [])).length ≤ _
    rw [← List.map_take,bough_fold]
    apply (bough_size es (ps.take j)).trans
    rw [siftEdges,List.map_take]
    exact WordList.length_encode_take _ _
  · rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,WordList.Fold.length_pack]
    omega

noncomputable def boughRun (x : Tape) :=
  boughLoop (pairBits (extractPrefix (extractPrefix x),graftRun x))

noncomputable def boughRunProgram : PolyComputes boughRun := by
  have a := extractPrefix_computes
  have p := ((a.comp a).pair graftRunProgram).comp boughLoopProgram
  simpa only [boughRun,Function.comp_def] using p

theorem bough_result (bs : Tape) (u : ℕ) (qs : List ℚ) :
    boughRun (siftInput bs u qs) = siftEdges (boughEdges bs.length
      (graftTree bs u (stretchRows qs))) := by
  have v : extractPrefix (extractPrefix (siftInput bs u qs)) = flagWords bs := by
    rw [siftInput,extractPrefix_pairBits,extractPrefix_pairBits]
  rw [boughRun,v,graft_result,bough_loop]

theorem bough_correct (read : Query (Fin n)) (H : Finset (Fin n)) (u K : ℕ)
    (d : Fin n → Fin n → ℚ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let Q := (indexedPack vs get u (enumerate vs H)).1.1
    let F := (tapeTree vs get Q).1
    ∃ qs : List (Fin n × Fin n),
      boughRun (siftInput (packedMask H) u (denseRows read)) = siftEdges (qs.map rankEdge) ∧
      Mix.query read d (qs.map boughPair) K = (Mix.prepare vs read d F K).1 ∧
      values (Mix.query read (distance (values read)) (qs.map boughPair) K) =
        update (values read) F K := by
  intro vs get Q F
  obtain ⟨qs,ha,hb,hc⟩ := bough_query read H u K d
  refine ⟨qs,?_,hb,hc⟩
  rw [bough_result,show (packedMask H).length = n by simp [packedMask],ha]

noncomputable def boughBranch (x : Tape) :=
  let v := extractPrefix x
  let k := extractPrefix v
  let t := discardPrefix v
  let scale := extractPrefix t
  let d := discardPrefix x
  let a := extractPrefix d
  let m := limbProbe a
  let bs := extractPrefix (extractPrefix a)
  let K := WordList.lengthBits k
  let L := (524288*value K*value (WordList.lengthBits scale)).bits
  let data := pairBits (K,pairBits (m,pairBits (scale,pairBits (bs,discardPrefix d))))
  if boughRun a = [] then [] else shellRun (pairBits (pairBits (k,pairBits (L,discardPrefix t)),data))

noncomputable def boughBranchProgram : PolyComputes boughBranch := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have k := a.comp a
  have t := a.comp b
  have s := t.comp a
  have v := b.comp a
  have m := v.comp limbProbeProgram
  have bs := (v.comp a).comp a
  have K := k.comp WordList.lengthBits_computes
  have L := NatOps.mul (NatOps.mul (const_computes (524288 : ℕ).bits) K) (s.comp WordList.lengthBits_computes)
  have f := K.pair (m.pair (s.pair (bs.pair (b.comp b))))
  have job := ((k.pair (L.pair (t.comp b))).pair f).comp shellProgram
  have p := ((v.comp boughRunProgram).comp isEmpty_computes).cond (const_computes []) job
  simpa only [boughBranch,Function.comp_def,decide_eq_true_eq,value_bits] using p


noncomputable def boughJoin (x : Tape) :=
  let v := discardPrefix x
  pairBits (extractPrefix v,pairBits (discardPrefix v,boughBranch (extractPrefix x)))

noncomputable def boughJoinProgram : PolyComputes boughJoin := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have h := (b.comp a).pair ((b.comp b).pair (a.comp boughBranchProgram))
  simpa only [boughJoin,Function.comp_def] using h

theorem bough_branch (read : Query (Fin n)) (H : Finset (Fin n)) (k Z B : ℕ) (ys : List ℚ) :
    let x := limbInput k Z B (packedMask H) (denseRows read) ys
    boughBranch x = limbRun x := by
  intro x
  let bs := packedMask H
  let qs := denseRows read
  have e : boughRun (siftInput bs (128*Z) qs) = [] ↔ limbCount (128*Z) bs qs ≤ 1 := by
    rw [bough_result,show bs.length = n by simp [bs,packedMask]]
    have h : boughEdges n (graftTree bs (128*Z) (stretchRows qs)) = [] ↔ limbCount (128*Z) bs qs ≤ 1 :=
      bough_live read H (128*Z)
    rw [← h]
    cases boughEdges n (graftTree bs (128*Z) (stretchRows qs)) <;> simp [siftEdges,WordList.encode,WordList.cons]
  unfold siftInput bs qs at e
  simp only [boughBranch,limbRun,x,limbInput,discardPrefix_pairBits,extractPrefix_pairBits,
    e,limb_probe,value_bits]
  split <;> split <;> first | rfl | omega

theorem bough_join (read : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) (ys : List ℚ) :
    let a := nodeTask read S B r K Z
    let x := twigExpand (budRestore (twigRequest a (budArgs read S B r K Z ys)))
    boughJoin x = limbJoin x := by
  intro a x
  let L := (scaleWord a.k Z).1.2.1
  let M := min (thresholdWord B Z 1).1 n
  let D := min B n
  let t := budLabels (budRows read S B r K Z)
  obtain ⟨H,_,mask,_,_⟩ := twig_machine read S B r K Z
  unfold x
  change boughJoin (twigExpand (budRestore (twigRequest a (L,D,M,D,t,ys)))) =
    limbJoin (twigExpand (budRestore (twigRequest a (L,D,M,D,t,ys))))
  rw [bud_restore _ _ _ _ _ _ _ _ (bud_join read S B r K Z),
    twig_expand _ _ _ _ _ _ _ _ mask]
  have e : boughBranch (limbInput a.k a.Z D (packedMask H) a.qs ys) =
      limbRun (limbInput a.k a.Z D (packedMask H) a.qs ys) :=
    bough_branch read H _ _ _ _
  unfold a at e
  simp only [boughJoin,limbJoin,limbRequest,extractPrefix_pairBits,discardPrefix_pairBits,e]

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 9000000

noncomputable def boughBatchProgram :
    PolyComputes (((((((((((bundleRun ∘ refill) ∘ sheetRestore) ∘ gateInsert) ∘ weaveRestore) ∘ sproutMake) ∘ cullMake) ∘ boughJoin) ∘ twigExpand) ∘ budRestore) ∘ stemRestore) ∘ tipRestore) :=
  tipRestoreProgram.comp (stemRestoreProgram.comp (budRestoreProgram.comp
    (twigExpandProgram.comp (boughJoinProgram.comp cullBatchProgram))))

theorem bough_machine_rate (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    let P := boughBatchProgram.time.comp twigBound
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    ∃ costs : List ℕ, List.Forall₂
      (preparedCost boughBatchProgram budValid tipRequest)
      (runTasks G r) costs ∧
    (2 ≤ n → ((zTotal G r + costs.sum : ℕ) : ℝ) ≤
      (9 + (priceConstant P : ℝ)) * ((n : ℝ)^(1600720/δ))^(priceDegree P)) := by
  apply prepared_rate boughBatchProgram twigBound budValid tipRequest G ε he q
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
    bough_join w S D r K Z ys,eq,Function.comp_apply,
    cull_make a (L,B,M,jobs) w S rfl rfl,Function.comp_apply,
    sprout_make a (cullFields a (L,B,M,jobs)) ok w S ds rfl rfl hm]
  exact weave_word a L (sproutList a (cullData a L B M jobs)) h ok.2.2.2.2


#print axioms bough_member
#print axioms boughTest
#print axioms boughTestProgram
#print axioms bough_test
#print axioms boughOp
#print axioms boughOpProgram
#print axioms bough_op
#print axioms bough_fold
#print axioms bough_size
#print axioms boughLoop
#print axioms boughLoopProgram
#print axioms bough_loop
#print axioms boughRun
#print axioms boughRunProgram
#print axioms bough_result
#print axioms bough_correct
#print axioms boughBranch
#print axioms boughBranchProgram
#print axioms boughJoin
#print axioms boughJoinProgram
#print axioms bough_branch
#print axioms bough_join
#print axioms boughBatchProgram
#print axioms bough_machine_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
