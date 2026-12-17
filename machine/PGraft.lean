import PSift
import CorrelationClustering.AstraDeviceGraftTree

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst

def graftWord (a : GraftState) := pairBits (addrWords a.1,siftEdges a.2)

noncomputable def graftReplace (x : Tape) :=
  let v := extractPrefix x
  let i := discardPrefix x
  if natEq (pairBits (i,discardPrefix v)) then extractPrefix v else i

noncomputable def graftReplaceProgram : PolyComputes graftReplace := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have h := ((b.pair (a.comp b)).comp natEq_computes).cond (a.comp a) b
  simpa only [graftReplace,Function.comp_def] using h

theorem graft_replace (a : List ℕ) (x y : ℕ) :
    WordList.mapWith graftReplace (pairBits (pairBits (x.bits,y.bits),addrWords a)) =
      addrWords (a.map fun i => if i = y then x else i) := by
  simp only [addrWords,WordList.mapWith_encode,List.map_map,Function.comp_def,graftReplace,
    natEq,discardPrefix_pairBits,extractPrefix_pairBits,value_bits,decide_eq_true_eq]
  apply congrArg WordList.encode
  apply List.map_congr_left
  intro i _
  split <;> rfl

theorem graft_lookup (a : List ℕ) (i : ℕ) :
    WordList.Lookup.run (pairBits (i.bits,addrWords a)) = (a[i]?.getD 0).bits := by
  rw [addrWords,WordList.Lookup.run_encode,List.getElem?_map]
  cases a[i]? <;> simp [Nat.zero_bits]

noncomputable def graftNext (p a k : Tape) :=
  if natEq k then a else pairBits (WordList.mapWith graftReplace (pairBits (k,extractPrefix a)),
    true :: pairBits (p,discardPrefix a))

noncomputable def graftNextProgram {p a k : Tape → Tape} (hp : PolyComputes p)
    (ha : PolyComputes a) (hk : PolyComputes k) :
    PolyComputes (fun x => graftNext (p x) (a x) (k x)) := by
  have t := (hk.pair (ha.comp extractPrefix_computes)).comp (WordList.mapWith_computes graftReplaceProgram)
  have f := (hp.pair (ha.comp discardPrefix_computes)).comp (prefix_computes true)
  have b : PolyComputes (fun x => [natEq (k x)]) := hk.comp natEq_computes
  have t' : PolyComputes (fun x => WordList.mapWith graftReplace (pairBits (k x,extractPrefix (a x)))) := by
    simpa only [Function.comp_def] using t
  have f' : PolyComputes (fun x => true :: pairBits (p x,discardPrefix (a x))) := by
    simpa only [Function.comp_def] using f
  unfold graftNext
  exact b.cond ha (t'.pair f')

noncomputable def graftOp (x : Tape) :=
  let d := discardPrefix x
  let p := extractPrefix d
  let a := discardPrefix d
  let row := extractPrefix a
  let l := WordList.Lookup.run (pairBits (extractPrefix p,row))
  let r := WordList.Lookup.run (pairBits (discardPrefix p,row))
  graftNext p a (pairBits (l,r))

noncomputable def graftOpProgram : PolyComputes graftOp := by
  have v := extractPrefix_computes
  have d := discardPrefix_computes
  have p := d.comp v
  have a := d.comp d
  have row := a.comp v
  have l := ((p.comp v).pair row).comp WordList.Lookup.run_computes
  have r := ((p.comp d).pair row).comp WordList.Lookup.run_computes
  have h := graftNextProgram p a (l.pair r)
  simpa only [graftOp,Function.comp_def] using h

theorem graft_op (a : GraftState) (p : ℕ × ℕ) :
    WordList.Fold.operation graftOp [] (graftWord a) (siftEdge p) =
      graftWord (graftStep a p) := by
  simp only [WordList.Fold.operation,graftOp,graftNext,graftWord,siftEdge,extractPrefix_pairBits,
    discardPrefix_pairBits,graft_lookup,natEq,value_bits,decide_eq_true_eq,graft_replace,graftStep]
  split <;> rfl

theorem graft_fold (ps : List (ℕ × ℕ)) (a : GraftState) :
    (ps.map siftEdge).foldl (WordList.Fold.operation graftOp []) (graftWord a) =
      graftWord (ps.foldl graftStep a) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => rw [List.map_cons,List.foldl_cons,graft_op,ih,List.foldl_cons]

theorem graft_le {xs ys : List Tape} (s : xs.Sublist ys) :
    (WordList.encode xs).length ≤ (WordList.encode ys).length := by
  induction s with
  | slnil => exact le_rfl
  | cons _ _ ih =>
    rw [WordList.encode,WordList.length_cons]
    omega
  | cons₂ _ _ ih =>
    rw [WordList.encode,WordList.encode,WordList.length_cons,WordList.length_cons]
    omega

def graftInit (n : ℕ) : GraftState := (List.range n,[])

theorem graft_size (n : ℕ) (ps : List (ℕ × ℕ)) :
    (graftWord (ps.foldl graftStep (graftInit n))).length ≤
      2*(n*(2*n+2))+1+(siftEdges ps).length := by
  let a := ps.foldl graftStep (graftInit n)
  have init : ∀ i ∈ (graftInit n).1, i ≤ n :=
    fun _ hi => (List.mem_range.mp hi).le
  obtain ⟨len,ok⟩ := graft_bound ps (graftInit n) n init
  have b : (addrWords a.1).length ≤ n*(2*n+2) := by
    refine (WordList.encode_le_bound _ n ?_).trans ?_
    · intro w hw
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
      exact (WordList.Indices.bits_length_le i).trans (ok i hi)
    · rw [List.length_map,show a.1.length = n from len.trans List.length_range]
  have c : (siftEdges a.2).length ≤ (siftEdges ps).length := by
    have e : a.2.Sublist ps.reverse := by
      simpa only [graftInit,List.append_nil] using graft_sublist ps (graftInit n)
    have h := graft_le (e.map siftEdge)
    rw [List.map_reverse,WordList.length_encode_reverse] at h
    exact h
  change (pairBits (addrWords a.1,siftEdges a.2)).length ≤ _
  simp only [pairBits_length]
  omega

noncomputable def graftCap : Polynomial ℕ := 12*(Polynomial.X+1)^2

theorem graft_limit (n : ℕ) (ws : Tape) :
    2*ws.length+2*(([] : Tape).length : ℕ)+(2*(n*(2*n+2))+1+ws.length)+2 ≤
      graftCap.eval (WordList.Fold.pack ws [] (graftWord (graftInit n))).length := by
  let c := (WordList.Fold.pack ws [] (graftWord (graftInit n))).length
  have h := WordList.length_le_encode ((List.range n).map Nat.bits)
  rw [List.length_map,List.length_range] at h
  have hc : n ≤ c ∧ ws.length ≤ c := by
    simp only [c,WordList.Fold.length_pack,graftWord,graftInit,pairBits_length,addrWords,
      List.length_nil]
    omega
  have p := Nat.mul_le_mul hc.1 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hc.1) 2)
  change 2*ws.length+2*0+(2*(n*(2*n+2))+1+ws.length)+2 ≤ graftCap.eval c
  simp only [graftCap,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  nlinarith [hc.2]

noncomputable def graftLoop (x : Tape) :=
  let ids := WordList.Indices.run (extractPrefix x)
  discardPrefix (WordList.Fold.run graftOp graftCap
    (WordList.Fold.pack (discardPrefix x) [] (pairBits (ids,[]))))

noncomputable def graftLoopProgram : PolyComputes graftLoop := by
  have ids := extractPrefix_computes.comp WordList.Indices.run_computes
  have z := const_computes []
  have p := WordList.Fold.pack_computes discardPrefix_computes z (ids.pair z)
  have f := (p.comp (WordList.Fold.run_computes graftOpProgram graftCap)).comp discardPrefix_computes
  simpa only [graftLoop,Function.comp_def] using f

theorem graft_loop (bs : Tape) (ps : List (ℕ × ℕ)) :
    graftLoop (pairBits (flagWords bs,siftEdges ps)) =
      siftEdges (ps.foldl graftStep (graftInit bs.length)).2 := by
  let n := bs.length
  let ws := ps.map siftEdge
  have e : WordList.Indices.run (flagWords bs) = addrWords (List.range n) := by
    rw [flagWords,WordList.Indices.run_encode,List.length_map,addrWords]
  rw [graftLoop,extractPrefix_pairBits,discardPrefix_pairBits,e]
  change discardPrefix (WordList.Fold.run graftOp graftCap
    (WordList.Fold.pack (WordList.encode ws) [] (graftWord (graftInit n)))) = _
  rw [WordList.Fold.run_encode graftOp graftCap [] (graftWord (graftInit n)) ws _
    _ (graft_limit n (WordList.encode ws))]
  · unfold ws
    rw [graft_fold,graftWord,discardPrefix_pairBits]
  · intro j
    unfold ws
    rw [← List.map_take,graft_fold]
    refine (graft_size n (ps.take j)).trans (Nat.add_le_add_left ?_ _)
    rw [siftEdges,List.map_take]
    exact WordList.length_encode_take _ _

noncomputable def graftRun (x : Tape) :=
  graftLoop (pairBits (extractPrefix (extractPrefix x),siftList x))

noncomputable def graftRunProgram : PolyComputes graftRun := by
  have a := extractPrefix_computes
  have p := ((a.comp a).pair siftListProgram).comp graftLoopProgram
  simpa only [graftRun,Function.comp_def] using p

theorem graft_result (bs : Tape) (u : ℕ) (qs : List ℚ) :
    graftRun (siftInput bs u qs) = siftEdges (graftTree bs u (stretchRows qs)) := by
  have v : extractPrefix (extractPrefix (siftInput bs u qs)) = flagWords bs := by
    rw [siftInput,extractPrefix_pairBits,extractPrefix_pairBits]
  rw [graftRun,v,sift_list,graft_loop]
  rfl

theorem graft_correct (read : Query (Fin n)) (H : Finset (Fin n)) (u : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let Q := (indexedPack vs get u (enumerate vs H)).1.1
    ∃ es, graftRun (siftInput (packedMask H) u (denseRows read)) = siftEdges es ∧
      graftValid es (tapeTree vs get Q).1 := by
  exact ⟨_,graft_result _ _ _,graft_tree read H u⟩

noncomputable def graftBranch (x : Tape) :=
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
  if graftRun a = [] then [] else shellRun (pairBits (pairBits (k,pairBits (L,discardPrefix t)),data))

noncomputable def graftBranchProgram : PolyComputes graftBranch := by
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
  have p := ((v.comp graftRunProgram).comp isEmpty_computes).cond (const_computes []) job
  simpa only [graftBranch,Function.comp_def,decide_eq_true_eq,value_bits] using p


noncomputable def graftJoin (x : Tape) :=
  let v := discardPrefix x
  pairBits (extractPrefix v,pairBits (discardPrefix v,graftBranch (extractPrefix x)))

noncomputable def graftJoinProgram : PolyComputes graftJoin := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have h := (b.comp a).pair ((b.comp b).pair (a.comp graftBranchProgram))
  simpa only [graftJoin,Function.comp_def] using h

theorem graft_branch (read : Query (Fin n)) (H : Finset (Fin n)) (k Z B : ℕ) (ys : List ℚ) :
    let x := limbInput k Z B (packedMask H) (denseRows read) ys
    graftBranch x = limbRun x := by
  intro x
  let bs := packedMask H
  let qs := denseRows read
  have e : graftRun (siftInput bs (128*Z) qs) = [] ↔ limbCount (128*Z) bs qs ≤ 1 := by
    rw [graft_result]
    have h : graftTree bs (128*Z) (stretchRows qs) = [] ↔ limbCount (128*Z) bs qs ≤ 1 :=
      graft_live read H (128*Z)
    rw [← h]
    cases graftTree bs (128*Z) (stretchRows qs) <;> simp [siftEdges,WordList.encode,WordList.cons]
  unfold siftInput bs qs at e
  simp only [graftBranch,limbRun,x,limbInput,discardPrefix_pairBits,extractPrefix_pairBits,
    e,limb_probe,value_bits]
  split <;> split <;> first | rfl | omega

theorem graft_join (read : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) (ys : List ℚ) :
    let a := nodeTask read S B r K Z
    let x := twigExpand (budRestore (twigRequest a (budArgs read S B r K Z ys)))
    graftJoin x = limbJoin x := by
  intro a x
  let L := (scaleWord a.k Z).1.2.1
  let M := min (thresholdWord B Z 1).1 n
  let D := min B n
  let t := budLabels (budRows read S B r K Z)
  obtain ⟨H,_,mask,_,_⟩ := twig_machine read S B r K Z
  unfold x
  change graftJoin (twigExpand (budRestore (twigRequest a (L,D,M,D,t,ys)))) =
    limbJoin (twigExpand (budRestore (twigRequest a (L,D,M,D,t,ys))))
  rw [bud_restore _ _ _ _ _ _ _ _ (bud_join read S B r K Z),
    twig_expand _ _ _ _ _ _ _ _ mask]
  have e : graftBranch (limbInput a.k a.Z D (packedMask H) a.qs ys) =
      limbRun (limbInput a.k a.Z D (packedMask H) a.qs ys) :=
    graft_branch read H _ _ _ _
  unfold a at e
  simp only [graftJoin,limbJoin,limbRequest,extractPrefix_pairBits,discardPrefix_pairBits,e]

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 9000000

noncomputable def graftBatchProgram :
    PolyComputes (((((((((((bundleRun ∘ refill) ∘ sheetRestore) ∘ gateInsert) ∘ weaveRestore) ∘ sproutMake) ∘ cullMake) ∘ graftJoin) ∘ twigExpand) ∘ budRestore) ∘ stemRestore) ∘ tipRestore) :=
  tipRestoreProgram.comp (stemRestoreProgram.comp (budRestoreProgram.comp
    (twigExpandProgram.comp (graftJoinProgram.comp cullBatchProgram))))

theorem graft_machine_rate (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    let P := graftBatchProgram.time.comp twigBound
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    ∃ costs : List ℕ, List.Forall₂
      (preparedCost graftBatchProgram budValid tipRequest)
      (runTasks G r) costs ∧
    (2 ≤ n → ((zTotal G r + costs.sum : ℕ) : ℝ) ≤
      (9 + (priceConstant P : ℝ)) * ((n : ℝ)^(1600720/δ))^(priceDegree P)) := by
  apply prepared_rate graftBatchProgram twigBound budValid tipRequest G ε he q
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
    graft_join w S D r K Z ys,eq,Function.comp_apply,
    cull_make a (L,B,M,jobs) w S rfl rfl,Function.comp_apply,
    sprout_make a (cullFields a (L,B,M,jobs)) ok w S ds rfl rfl hm]
  exact weave_word a L (sproutList a (cullData a L B M jobs)) h ok.2.2.2.2


#print axioms graftWord
#print axioms graftReplace
#print axioms graftReplaceProgram
#print axioms graft_replace
#print axioms graft_lookup
#print axioms graftNext
#print axioms graftNextProgram
#print axioms graftOp
#print axioms graftOpProgram
#print axioms graft_op
#print axioms graft_fold
#print axioms graft_le
#print axioms graftInit
#print axioms graft_size
#print axioms graftCap
#print axioms graft_limit
#print axioms graftLoop
#print axioms graftLoopProgram
#print axioms graft_loop
#print axioms graftRun
#print axioms graftRunProgram
#print axioms graft_result
#print axioms graft_correct
#print axioms graftBranch
#print axioms graftBranchProgram
#print axioms graftJoin
#print axioms graftJoinProgram
#print axioms graft_branch
#print axioms graft_join
#print axioms graftBatchProgram
#print axioms graft_machine_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
