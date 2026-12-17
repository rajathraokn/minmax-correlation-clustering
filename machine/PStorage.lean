import PJoint
import CorrelationClustering.AstraDeviceRepackRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

noncomputable def fitProgram {u v : Tape → Tape} (p : PolyComputes u) (r : PolyComputes v) :
    PolyComputes (fun x => fitField (u x) (v x)) := by
  have g := ((p.comp UnaryResources.lengthBits_computes).pair r).comp RawDrop.run_computes
  have a := p.append (UnaryResources.copy_computes g (const_computes [false]))
  simpa only [fitField,Function.comp_def,RawUnary.copies_singleton,UnaryResources.lengthBits_eq,
    RawDrop.run_encode,List.length_drop] using a

noncomputable def storeOne (x : Tape) :=
  let w := discardPrefix x
  let u := (extractPrefix w).tail
  let v := discardPrefix w
  true::pairBits (extractPrefix x,decide (BinaryRational.decode w ≤ 0)::
    pairBits (fitField u v,pairBits ((fitField v u).reverse,[])))

noncomputable def storeOneProgram : PolyComputes storeOne := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have u := (b.comp a).comp tail_computes
  have v := b.comp b
  have s := RatOps.le (RatOps.ofWords b) (RatOps.const 0)
  have f := (fitProgram u v).pair (frameProgram (fitProgram v u) (const_computes []))
  exact (const_computes [true]).append (a.pair (s.append f))

theorem store_one (key : Tape) (q : ℚ) :
    storeOne (pairBits (key,BinaryRational.encode q)) = storageWord key q := by
  have le : (q ≤ 0) ↔ q.num ≤ 0 := Rat.num_nonpos.symm
  simp only [storeOne,discardPrefix_pairBits,extractPrefix_pairBits,BinaryRational.decode_encode,le]
  have e : BinaryRational.encode q = pairBits (decide (q.num < 0)::q.num.natAbs.bits,q.den.bits) := rfl
  simp only [e,extractPrefix_pairBits,discardPrefix_pairBits,List.tail_cons]
  rfl

noncomputable def combineKey (x : Tape) := extractPrefix x ++ discardPrefix x

noncomputable def combineKeyProgram : PolyComputes combineKey :=
  extractPrefix_computes.append discardPrefix_computes

noncomputable def keyRow (x : Tape) :=
  WordList.mapWith combineKey (pairBits (discardPrefix x,extractPrefix x))

noncomputable def keyRowProgram : PolyComputes keyRow := by
  have result :=
    (discardPrefix_computes.pair extractPrefix_computes).comp
      (WordList.mapWith_computes combineKeyProgram)
  simpa only [Function.comp_def,id_eq,keyRow] using result

noncomputable def keyProduct (x : Tape) := WordList.flatMapWith keyRow (pairBits (x,x))

noncomputable def keyProductProgram : PolyComputes keyProduct := by
  have result :=
    (id_computes.pair id_computes).comp (WordList.flatMapWith_computes keyRowProgram)
  simpa only [Function.comp_def,id_eq,keyProduct] using result

theorem key_product (ws : List Tape) :
    keyProduct (WordList.encode ws) =
      WordList.encode (ws.flatMap fun i => ws.map fun j => i ++ j) := by
  apply WordList.flatMapWith_encode
  intro i _
  simp only [keyRow,discardPrefix_pairBits,extractPrefix_pairBits,WordList.mapWith_encode,combineKey]

noncomputable def storageIndex (x : Tape) :=
  keyProduct (WordList.mapWith padCell (pairBits (WordList.lengthBits x,WordList.Indices.run x)))

noncomputable def storageIndexProgram : PolyComputes storageIndex := by
  have result :=
    ((WordList.lengthBits_computes.pair WordList.Indices.run_computes).comp
      (WordList.mapWith_computes padCellProgram)).comp keyProductProgram
  simpa only [Function.comp_def,id_eq,storageIndex] using result

theorem storage_index (bs : Tape) :
    storageIndex (flagWords bs) = WordList.encode (storageKeys bs.length) := by
  simp only [storageIndex,flagWords,WordList.lengthBits_encode,WordList.Indices.run_encode,
    List.length_map,WordList.mapWith_encode,List.map_map,Function.comp_def,pad_cell,
    key_product,List.flatMap_map,storageKeys]

def stackCell (x : Tape) := WordList.Fold.context x ++ WordList.Fold.accum x

noncomputable def stackCellProgram : PolyComputes stackCell :=
  WordList.Fold.context_computes.append WordList.Fold.accum_computes

theorem stack_one (a w : Tape) :
    WordList.Fold.operation stackCell [] a w = w ++ a := by
  change stackCell (WordList.Fold.pack [] w a) = _
  rw [stackCell,WordList.Fold.context_pack,WordList.Fold.accum_pack]

theorem stack_bound (ws : List Tape) (a : Tape) :
    (ws.foldl (fun t w => w ++ t) a).length ≤ a.length+(WordList.encode ws).length := by
  induction ws generalizing a with
  | nil => simp
  | cons w ws ih =>
    rw [List.foldl_cons]
    apply (ih _).trans
    rw [WordList.encode,WordList.length_cons,List.length_append]
    omega

noncomputable def stackLoop (x : Tape) :=
  WordList.Fold.run stackCell (2*Polynomial.X) (WordList.Fold.pack x [] [false])

noncomputable def stackLoopProgram : PolyComputes stackLoop := by
  have result :=
    (WordList.Fold.pack_computes id_computes (const_computes []) (const_computes [false])).comp
      (WordList.Fold.run_computes stackCellProgram (2*Polynomial.X))
  simpa only [Function.comp_def,id_eq,stackLoop] using result

theorem stack_loop (ws : List Tape) :
    stackLoop (WordList.encode ws) = storageFold ws := by
  have eq : WordList.Fold.operation stackCell [] = (fun t w => w ++ t) := by
    funext a b
    exact stack_one a b
  unfold stackLoop storageFold
  rw [← eq]
  apply WordList.Fold.run_encode _ _ _ _ _ (1+(WordList.encode ws).length)
  · intro j
    rw [eq]
    apply (stack_bound _ _).trans
    have e := WordList.length_encode_append (ws.take j) (ws.drop j)
    rw [List.take_append_drop] at e
    simp only [List.length_cons,List.length_nil]
    omega
  · rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,WordList.Fold.length_pack]
    omega

noncomputable def storageRun (x : Tape) :=
  let keys := storageIndex (extractPrefix x)
  let cells := WordList.Zip.run (pairBits (keys,discardPrefix x))
  stackLoop (WordList.mapWith (storeOne ∘ discardPrefix) (pairBits ([],cells)))

noncomputable def storageProgram : PolyComputes storageRun := by
  have result :=
    let keys := extractPrefix_computes.comp storageIndexProgram
    let cells := (keys.pair discardPrefix_computes).comp WordList.Zip.run_computes
    let each := discardPrefix_computes.comp storeOneProgram
    (((const_computes []).pair cells).comp (WordList.mapWith_computes each)).comp stackLoopProgram
  simpa only [Function.comp_def,id_eq,storageRun] using result

theorem storage_run (bs : Tape) (qs : List ℚ) :
    storageRun (pairBits (flagWords bs,UnitBox.wireRow qs)) = storageMatrix bs.length qs := by
  have e : UnitBox.wireRow qs = RationalArray.encode qs := by
    induction qs with
    | nil => rfl
    | cons q qs ih => rw [UnitBox.wireRow,ih]; rfl
  simp only [storageRun,discardPrefix_pairBits,extractPrefix_pairBits,storage_index,e,
    RationalArray.encode,WordList.Zip.run_encode,WordList.mapWith_encode,List.zip_map_right,
    List.map_map,Function.comp_def,store_one,stack_loop,storageMatrix]
  apply congrArg storageFold
  apply List.map_congr_left
  intro p _
  exact store_one p.1 p.2

noncomputable def refill (x : Tape) :=
  let d := extractPrefix x
  let z := discardPrefix x
  let t := pairBits (storageRun (flagData d),extractPrefix z)
  pairBits (d,pairBits (t,discardPrefix z))

noncomputable def refillProgram : PolyComputes refill := by
  have result :=
    let a := extractPrefix_computes
    let b := discardPrefix_computes
    let m := (a.comp flagDataProgram).comp storageProgram
    a.pair ((m.pair (b.comp a)).pair (b.comp b))
  simpa only [Function.comp_def,id_eq,refill] using result

def trimRequest (a : NodeTask) :=
  bundleRequest (wireSplit a.t).2 a.v (denseRequest a.k a.K a.Z a.bs a.qs)

theorem refill_trim (a : NodeTask) (h : hasMatrix a) :
    refill (trimRequest a) = jointRequest a := by
  let d := denseRequest a.k a.K a.Z a.bs a.qs
  have eq : flagData d = pairBits (flagWords a.bs,UnitBox.wireRow a.qs) := by
    simp only [d,denseRequest,flagRequest,flagData,discardPrefix_pairBits]
  change refill (pairBits (d,pairBits ((wireSplit a.t).2,a.v))) = pairBits (d,pairBits (a.t,a.v))
  have p : pairBits (storageMatrix a.bs.length a.qs,(wireSplit a.t).2) = a.t := h
  simp only [refill,extractPrefix_pairBits,discardPrefix_pairBits,eq,storage_run,p]

theorem trim_length (a : NodeTask) (h : hasMatrix a) :
    (trimRequest a).length ≤ nodeCap a := by
  apply le_trans _ (joint_request a)
  let d := denseRequest a.k a.K a.Z a.bs a.qs
  change (pairBits (d,pairBits ((wireSplit a.t).2,a.v))).length ≤
    (pairBits (d,pairBits (a.t,a.v))).length
  have p : pairBits (storageMatrix a.bs.length a.qs,(wireSplit a.t).2) = a.t := h
  have e := congrArg List.length p
  simp only [pairBits_length] at e ⊢
  omega

noncomputable def trimProgram : PolyComputes (bundleRun ∘ refill) :=
  refillProgram.comp bundleProgram

theorem trim_word (a : NodeTask) (h : hasMatrix a) :
    (bundleRun ∘ refill) (trimRequest a) = nodeWord a := by
  rw [Function.comp_apply,refill_trim a h,jointRequest,bundle_success,nodeWord]

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 9000000

noncomputable def trimMachine :=
  (afterWord trimProgram depthBundle (.inl (.inl .first))).machine

theorem trim_node (a : NodeTask) (h : hasMatrix a)
    (valid : nodeValid depthBundle (.inl (.inl .first)) a) :
    Nonempty (Turing.TM2OutputsInTime trimMachine (trimRequest a) (some a.y)
      (nodePrice trimProgram.time a)) := by
  obtain ⟨le,r,i,hi,run⟩ := valid
  rw [← trim_word a h] at run
  exact after_word trimProgram run hi ((trim_length a h).trans le)

theorem trim_machine (G : SignedGraph (Fin n)) (r : ℕ) :
    ∃ costs : List ℕ, List.Forall₂ (fun a m => Nonempty
      (Turing.TM2OutputsInTime trimMachine (trimRequest a) (some a.y) m)) (runTasks G r) costs ∧
        costs.sum ≤ taskCost trimProgram.time G r := by
  refine ⟨(runTasks G r).map (nodePrice trimProgram.time),?_,le_rfl⟩
  have ok (a : NodeTask) (ha : a ∈ runTasks G r) :=
    trim_node a (repack_run G r a ha) (((forest_run G r).2 a ha).1)
  generalize runTasks G r = xs at *
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    exact .cons (ok a List.mem_cons_self) (ih fun b hb => ok b (List.mem_cons_of_mem _ hb))

theorem trim_machine_rate (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    let P := trimProgram.time
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    ∃ costs : List ℕ, List.Forall₂ (fun t m => Nonempty
      (Turing.TM2OutputsInTime trimMachine (trimRequest t) (some t.y) m)) (runTasks G r) costs ∧
    (2 ≤ n → ((zTotal G r + costs.sum : ℕ) : ℝ) ≤
      (9 + (priceConstant P : ℝ)) * ((n : ℝ)^(1600720/δ))^(priceDegree P)) := by
  intro δ r a P
  obtain ⟨len,eq,bound,steps⟩ := pricing_rate P G ε he q
  obtain ⟨costs,ok,le⟩ := trim_machine G r
  refine ⟨len,eq,bound,costs,ok,fun hn => ?_⟩
  apply le_trans _ (steps hn)
  exact_mod_cast Nat.add_le_add_left le (zTotal G r)

#print axioms fitProgram
#print axioms storeOne
#print axioms storeOneProgram
#print axioms store_one
#print axioms combineKey
#print axioms combineKeyProgram
#print axioms keyRow
#print axioms keyRowProgram
#print axioms keyProduct
#print axioms keyProductProgram
#print axioms key_product
#print axioms storageIndex
#print axioms storageIndexProgram
#print axioms storage_index
#print axioms stackCell
#print axioms stackCellProgram
#print axioms stack_one
#print axioms stack_bound
#print axioms stackLoop
#print axioms stackLoopProgram
#print axioms stack_loop
#print axioms storageRun
#print axioms storageProgram
#print axioms storage_run
#print axioms refill
#print axioms refillProgram
#print axioms trimRequest
#print axioms refill_trim
#print axioms trim_length
#print axioms trimProgram
#print axioms trim_word
#print axioms trimMachine
#print axioms trim_node
#print axioms trim_machine
#print axioms trim_machine_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
