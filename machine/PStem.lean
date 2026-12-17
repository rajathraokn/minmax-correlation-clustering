import PBud
import CorrelationClustering.AstraDeviceStemThreshold

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst

def stemTest (x : Tape) :=
  let j := value (discardPrefix x)+1
  decide (j*j ≤ value (extractPrefix x))

noncomputable def stemTestProgram : PolyComputes (fun x => [stemTest x]) := by
  have j := NatOps.add discardPrefix_computes (const_computes (1 : ℕ).bits)
  have f := NatOps.le (NatOps.mul j j) extractPrefix_computes
  simpa only [stemTest,value_bits] using f

noncomputable def stemThreshold (x : Tape) :=
  let v := extractPrefix x
  let B := value (extractPrefix v)
  let Z := value (WordList.lengthBits (discardPrefix v))
  let is := WordList.Indices.run (discardPrefix x)
  WordList.lengthBits (WordList.filterWith stemTest (pairBits ((B*B*Z).bits,is)))

noncomputable def stemThresholdProgram : PolyComputes stemThreshold := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have B := a.comp a
  have Z := (a.comp b).comp WordList.lengthBits_computes
  have l := NatOps.mul (NatOps.mul B B) Z
  have is := b.comp WordList.Indices.run_computes
  have h := ((l.pair is).comp (WordList.filterWith_computes stemTestProgram)).comp
    WordList.lengthBits_computes
  simpa only [stemThreshold,Function.comp_def,value_bits] using h

theorem stem_test (bs : Tape) (B Z : ℕ) :
    stemThreshold (pairBits (pairBits (B.bits,trialList Z),flagWords bs)) =
      (stemTally bs.length B Z).bits := by
  simp only [stemThreshold,trialList,flagWords,extractPrefix_pairBits,discardPrefix_pairBits,
    WordList.lengthBits_encode,List.length_replicate,value_bits,WordList.Indices.run_encode,
    List.length_map,WordList.filterWith_encode,List.filter_map,Function.comp_def,stemTest,stemTally]

noncomputable def stemBitsProgram : PolyComputes stemBits := by
  have p := isEmpty_computes.cond (const_computes [true]) id_computes
  simpa only [stemBits,decide_eq_true_eq,id_eq] using p

theorem stem_copy (k Z : ℕ) :
    RepeatedAppend.copies k (trialList Z) = trialList (k*Z) := by
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih =>
    rw [RepeatedAppend.copies,ih,Nat.succ_mul]
    simp only [trialList,List.replicate_add,WordList.encode_append]

/-- Delay expansion of the large constant until runtime. -/
def stemLight (count : ℕ) (x : Tape) :=
  RepeatedAppend.copies (List.replicate count true).length
    (RepeatedAppend.copies (extractPrefix x).length (discardPrefix x))

noncomputable def stemLightProgram (count : ℕ) : PolyComputes (stemLight count) :=
  UnaryResources.copy_computes (const_computes (List.replicate count true))
    (UnaryResources.copy_computes extractPrefix_computes discardPrefix_computes)

def stemHeavy (x : Tape) :=
  RepeatedAppend.copies (extractPrefix x).length
    (RepeatedAppend.copies (extractPrefix x).length (discardPrefix x))

noncomputable def stemHeavyProgram : PolyComputes stemHeavy :=
  UnaryResources.copy_computes extractPrefix_computes
    (UnaryResources.copy_computes extractPrefix_computes discardPrefix_computes)

theorem stem_light (k : Tape) (Z : ℕ) :
    stemLight 524288 (pairBits (k,trialList Z)) = trialList (lightZ k.length Z) := by
  rw [stemLight,extractPrefix_pairBits,discardPrefix_pairBits,List.length_replicate,
    stem_copy,stem_copy,lightZ,Nat.mul_assoc]

theorem stem_heavy (k : Tape) (Z : ℕ) :
    stemHeavy (pairBits (k,trialList Z)) = trialList (heavyZ k.length Z) := by
  rw [stemHeavy,extractPrefix_pairBits,discardPrefix_pairBits,stem_copy,stem_copy,
    heavyZ,pow_two,Nat.mul_assoc]

def stemDense (a : NodeTask) :=
  pairBits (a.K.bits,pairBits (trialList a.Z,pairBits (flagWords a.bs,UnitBox.wireRow a.qs)))

def stemRequest (a : NodeTask) (i : LimbArgs) :=
  pairBits (stemDense a,pairBits (i.2.1.bits,pairBits (i.2.2.2.2.1,UnitBox.wireRow i.2.2.2.2.2)))

theorem stem_length (a : NodeTask) (i : LimbArgs) :
    (stemRequest a i).length ≤ (twigRequest a i).length := by
  simp only [stemRequest,stemDense,twigRequest,sproutContext,sheetDense,denseRequest,
    flagRequest,pairBits_length]
  omega

noncomputable def stemSetup (count : ℕ) (x : Tape) :=
  let d := extractPrefix x
  let z := extractPrefix (discardPrefix d)
  let v := discardPrefix (discardPrefix d)
  let flags := extractPrefix v
  let y := discardPrefix x
  let B := extractPrefix y
  let data := discardPrefix y
  let k := stemBits (WordList.lengthBits flags)
  let trials := WordList.repeatWords (pairBits (k,[]))
  let scale := pairBits (k,z)
  let l := stemLight count scale
  let m := stemThreshold (pairBits (pairBits (B,z),flags))
  let p := pairBits (trials,pairBits (stemHeavy scale,B))
  let u := (128*value (WordList.lengthBits z)).bits
  let t := pairBits (pairBits (extractPrefix data,u),discardPrefix v)
  let r := pairBits (p,pairBits (t,discardPrefix data))
  let info := pairBits (pairBits (trials,pairBits (l,B)),pairBits (UnaryResources.lengthBits k,d))
  pairBits (r,pairBits (info,m))

noncomputable def stemSetupProgram (count : ℕ) : PolyComputes (stemSetup count) := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have z := (a.comp b).comp a
  have v := (a.comp b).comp b
  have flags := v.comp a
  have B := b.comp a
  have data := b.comp b
  have k := (flags.comp WordList.lengthBits_computes).comp stemBitsProgram
  have trials := (k.pair (const_computes [])).comp WordList.repeatWords_computes
  have scale := k.pair z
  have l := scale.comp (stemLightProgram count)
  have m := ((B.pair z).pair flags).comp stemThresholdProgram
  have p := trials.pair ((scale.comp stemHeavyProgram).pair B)
  have u := NatOps.mul (const_computes (128 : ℕ).bits) (z.comp WordList.lengthBits_computes)
  have t := ((data.comp a).pair u).pair (v.comp b)
  have r := p.pair (t.pair (data.comp b))
  have info := (trials.pair (l.pair B)).pair ((k.comp UnaryResources.lengthBits_computes).pair a)
  have h := r.pair (info.pair m)
  simpa only [stemSetup,Function.comp_def,value_bits] using h

noncomputable def stemRestore := stemSetup 524288

noncomputable def stemRestoreProgram : PolyComputes stemRestore := stemSetupProgram 524288

theorem stem_restore (a : NodeTask) (i : LimbArgs) (ok : budValid a i) :
    stemRestore (stemRequest a i) = twigRequest a i := by
  obtain ⟨m,w,S,B,r,K,Z,ys,rfl,rfl,_⟩ := ok
  let a := nodeTask w S B r K Z
  have len : a.bs.length = m := by
    change (packedMask S).length = m
    simp [packedMask]
  have k : a.k = rounds m := congrArg Prod.fst (startWord_spec m r).1
  have z : a.Z = Z := rfl
  have e : WordList.lengthBits (flagWords a.bs) = m.bits := by
    rw [flagWords,WordList.lengthBits_encode,List.length_map,len]
  have t : WordList.lengthBits (trialList Z) = Z.bits := by
    rw [trialList,WordList.lengthBits_encode,List.length_replicate]
  have q : WordList.repeatWords (pairBits (stemBits m.bits,[])) = trialList a.k := by
    rw [WordList.repeatWords_pair,stem_rounds,k,trialList]
  have l : (scaleWord (startWord m r).1.1 Z).1.2.1 = lightZ (rounds m) Z := by
    rw [scaleWord_eq,(startWord_spec m r).1]
  change stemRestore (stemRequest a (budArgs w S B r K Z ys)) = twigRequest a _
  simp only [stemRestore,stemSetup,stemRequest,stemDense,budArgs,extractPrefix_pairBits,
    discardPrefix_pairBits,z,e,q,t,value_bits,stem_light,stem_heavy,stem_test,
    UnaryResources.lengthBits_eq,stem_rounds,len,stem_threshold,twigRequest,sproutContext,
    sheetDense,denseRequest,flagRequest,l,k]
attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 9000000

noncomputable def stemBatchProgram :
    PolyComputes ((((((((((bundleRun ∘ refill) ∘ sheetRestore) ∘ gateInsert) ∘ weaveRestore) ∘ sproutMake) ∘ cullMake) ∘ limbJoin) ∘ twigExpand) ∘ budRestore) ∘ stemRestore) :=
  stemRestoreProgram.comp budBatchProgram

theorem stem_machine_rate (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    let P := stemBatchProgram.time.comp twigBound
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    ∃ costs : List ℕ, List.Forall₂
      (preparedCost stemBatchProgram budValid stemRequest)
      (runTasks G r) costs ∧
    (2 ≤ n → ((zTotal G r + costs.sum : ℕ) : ℝ) ≤
      (9 + (priceConstant P : ℝ)) * ((n : ℝ)^(1600720/δ))^(priceDegree P)) := by
  apply prepared_rate stemBatchProgram twigBound budValid stemRequest G ε he q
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
  refine ⟨_,valid,?_,(stem_length _ _).trans len⟩
  have h := repack_run G r a ha
  rw [Function.comp_apply,stem_restore _ _ valid,Function.comp_apply,Function.comp_apply,Function.comp_apply,eq,Function.comp_apply,
    cull_make a (L,B,M,jobs) w S rfl rfl,Function.comp_apply,
    sprout_make a (cullFields a (L,B,M,jobs)) ok w S ds rfl rfl hm]
  exact weave_word a L (sproutList a (cullData a L B M jobs)) h ok.2.2.2.2

#print axioms stemTest
#print axioms stemTestProgram
#print axioms stemThreshold
#print axioms stemThresholdProgram
#print axioms stem_test
#print axioms stemBitsProgram
#print axioms stem_copy
#print axioms stemLight
#print axioms stemLightProgram
#print axioms stemHeavy
#print axioms stemHeavyProgram
#print axioms stem_light
#print axioms stem_heavy
#print axioms stemDense
#print axioms stemRequest
#print axioms stem_length
#print axioms stemSetup
#print axioms stemSetupProgram
#print axioms stemRestore
#print axioms stemRestoreProgram
#print axioms stem_restore
#print axioms stemBatchProgram
#print axioms stem_machine_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
