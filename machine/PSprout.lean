import PSpool
import PPeriphery
import CorrelationClustering.AstraDeviceSproutActual

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

def sproutSeed (k L M : ℕ) (d : Tape) :=
  pairBits (pairBits (trialList k,pairBits (L.bits,M.bits)),d)

noncomputable def sproutFeed (x : Tape) :=
  let v := extractPrefix x
  let k := extractPrefix v
  let q := discardPrefix v
  let d := denseLift (discardPrefix x)
  let data := discardPrefix (flagData d)
  let xs := (discardPrefix (extractPrefix data)).tail
  let us := keepWords d
  let Z := WordList.lengthBits (extractPrefix (discardPrefix (discardPrefix d)))
  let h := (32768 * value Z).bits
  let ts := peripheryRun (pairBits (pairBits (h,discardPrefix q),pairBits (us,xs)))
  let ctx := pairBits (pairBits (k ++ k,extractPrefix q),pairBits (us,xs))
  spoolRun (WordList.Fold.pack k ctx (pairBits (ts,[false])))

noncomputable def sproutFeedProgram : PolyComputes sproutFeed := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have k := a.comp a
  have q := a.comp b
  have d := b.comp denseLiftProgram
  have data := (d.comp flagDataProgram).comp b
  have xs := ((data.comp a).comp b).comp WordOperations.tail_computes
  have row := (d.comp keepWordsProgram).pair xs
  have Z := (((d.comp b).comp b).comp a).comp WordList.lengthBits_computes
  have h := NatOps.mul (const_computes (32768 : ℕ).bits) Z
  have ts := ((h.pair (q.comp b)).pair row).comp peripheryProgram
  have ctx := ((k.append k).pair (q.comp a)).pair row
  have p := (WordList.Fold.pack_computes k ctx (ts.pair (const_computes [false]))).comp spoolProgram
  simpa only [sproutFeed,Function.comp_def,value_bits] using p

theorem sprout_feed (read : Query (Fin n)) (S : Finset (Fin n)) (k K Z L M : ℕ) :
    sproutFeed (sproutSeed k L M (denseRequest k K Z (packedMask S) (denseRows read))) =
      peripheryTape k K Z L M (packedMask S) (stretchRows (denseRows read)) := by
  let xs := stretchRows (denseRows read)
  let bs := packedMask S
  let us := localRemain k K Z bs xs
  let ts := peripheryMask us (256*(128*Z)) M xs
  have dup : trialList k ++ trialList k = trialList (2*k) := by
    rw [trialList,trialList,← WordList.encode_append,← List.replicate_add,two_mul]
  have z : WordList.lengthBits (trialList Z) = Z.bits := by
    rw [trialList,WordList.lengthBits_encode,List.length_replicate]
  have d : 32768 * Z = 256*(128*Z) := by ring
  simp only [sproutFeed,sproutSeed,discardPrefix_pairBits,extractPrefix_pairBits,dense_lift,keep_words,dup]
  simp only [flagData,flagRequest,distReply,discardPrefix_pairBits,extractPrefix_pairBits,
    List.tail_cons,z,value_bits,d]
  change spoolRun (WordList.Fold.pack (trialList k) (spoolContext k L us xs)
    (pairBits (peripheryRun (peripheryInput us (256*(128*Z)) M xs),[false]))) = _
  rw [periphery_run]
  change spoolRun (spoolInput k L us ts xs) = (sweepRounds k L us xs k (ts,[false])).2
  unfold ts us bs xs
  rw [gate_grid read S k K Z L M,periphery_mask,spool_loop]

def sproutContext (a : NodeTask) (L B : ℕ) :=
  pairBits (pairBits (trialList a.k,pairBits (trialList L,B.bits)),sheetDense a)

noncomputable def sproutEntry (x : Tape) :=
  let v := extractPrefix x
  let c := extractPrefix v
  let k := extractPrefix c
  let d := discardPrefix v
  let l := extractPrefix (discardPrefix c)
  let B := discardPrefix (discardPrefix c)
  let t := WordList.lengthBits l
  let K := WordList.lengthBits k
  let w := discardPrefix (flagData d)
  let f := pairBits (K,pairBits (t,pairBits (l,pairBits (discardPrefix x,w))))
  let q := (524288*value K*value t).bits
  pairBits (discardPrefix x,sproutFeed (pairBits (pairBits (k,pairBits (q,B)),f)))

noncomputable def sproutEntryProgram : PolyComputes sproutEntry := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have c := a.comp a
  have k := c.comp a
  have v := c.comp b
  have l := v.comp a
  have t := l.comp WordList.lengthBits_computes
  have K := k.comp WordList.lengthBits_computes
  have w := ((a.comp b).comp flagDataProgram).comp b
  have f := K.pair (t.pair (l.pair (b.pair w)))
  have q := NatOps.mul (NatOps.mul (const_computes (524288 : ℕ).bits) K) t
  have p := b.pair (((k.pair (q.pair (v.comp b))).pair f).comp sproutFeedProgram)
  simpa only [sproutEntry,Function.comp_def,value_bits] using p

theorem sprout_entry (read : Query (Fin n)) (S : Finset (Fin n)) (a : NodeTask) (L B : ℕ)
    (h : a.qs = denseRows read) :
    sproutEntry (pairBits (sproutContext a L B,flagWords (packedMask S))) =
      weaveEntry (packedMask S,peripheryTape a.k L L (lightZ a.k L) B (packedMask S) (stretchRows a.qs)) := by
  have e (i : ℕ) : WordList.lengthBits (trialList i) = i.bits := by
    rw [trialList,WordList.lengthBits_encode,List.length_replicate]
  simp only [sproutEntry,sproutContext,sheetDense,denseRequest,flagData,flagRequest,
    extractPrefix_pairBits,discardPrefix_pairBits,e,value_bits,h]
  change pairBits (_,sproutFeed (sproutSeed a.k (lightZ a.k L) B
    (denseRequest a.k L L (packedMask S) (denseRows read)))) = _
  rw [sprout_feed]
  rfl

def sproutRequest (a : NodeTask) (i : SproutInput) :=
  pairBits (sproutContext a i.L i.B,pairBits (i.M.bits,
    pairBits (WordList.encode (i.masks.map flagWords),i.jobs)))

noncomputable def sproutMake (x : Tape) :=
  let v := extractPrefix x
  let d := discardPrefix v
  let c := extractPrefix v
  let k := extractPrefix c
  let l := extractPrefix (discardPrefix c)
  let t := discardPrefix x
  let w := discardPrefix t
  let passes := sproutFeed (pairBits
    (pairBits (k,pairBits (WordList.lengthBits l,extractPrefix t)),d))
  let ps := WordList.mapWith sproutEntry (pairBits (v,extractPrefix w))
  pairBits (d,pairBits (pairBits (passes.reverse,discardPrefix w),pairBits (l,ps)))

noncomputable def sproutMakeProgram : PolyComputes sproutMake := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have d := a.comp b
  have c := a.comp a
  have k := c.comp a
  have l := (c.comp b).comp a
  have w := b.comp b
  have z := (l.comp WordList.lengthBits_computes).pair (b.comp a)
  have f := ((k.pair z).pair d).comp sproutFeedProgram
  have ps := (a.pair (w.comp a)).comp (WordList.mapWith_computes sproutEntryProgram)
  have p := d.pair (((f.comp reverse_computes).pair (w.comp b)).pair (l.pair ps))
  simpa only [sproutMake,Function.comp_def] using p

theorem sprout_make (a : NodeTask) (i : SproutInput) (ok : sproutValid a i)
    (read : Query (Fin n)) (S : Finset (Fin n)) (ds : List (Finset (Fin n)))
    (hq : a.qs = denseRows read) (hb : a.bs = packedMask S) (hm : i.masks = ds.map packedMask) :
    sproutMake (sproutRequest a i) = weaveRequest a i.L (sproutList a i) := by
  have e : WordList.lengthBits (trialList i.L) = i.L.bits := by
    rw [trialList,WordList.lengthBits_encode,List.length_replicate]
  have eq : sproutFeed (sproutSeed a.k i.L i.M (sheetDense a)) = sproutPass a i := by
    rw [sproutPass,sheetDense,hq,hb,sprout_feed]
  have ps : WordList.mapWith sproutEntry (pairBits (sproutContext a i.L i.B,
      WordList.encode (i.masks.map flagWords))) = weaveList (sproutList a i) := by
    simp only [sproutList,hm,WordList.mapWith_encode,weaveList,peripheryWords,List.map_map,
      Function.comp_def,sprout_entry read _ a i.L i.B hq]
  simp only [sproutMake,sproutRequest,extractPrefix_pairBits,discardPrefix_pairBits,ps]
  unfold sproutContext
  simp only [extractPrefix_pairBits,discardPrefix_pairBits,e]
  unfold sproutSeed at eq
  rw [eq,weaveRequest,ok.2.2.2.1,← reply_pair]
  rfl

theorem sprout_masks (k L B : ℕ) (xs : List ℚ) (ms : List Tape) :
    (WordList.encode (ms.map flagWords)).length ≤ (weaveList (peripheryWords k L B xs ms)).length := by
  induction ms with
  | nil => exact le_rfl
  | cons m ms ih =>
    simp only [weaveList,peripheryWords,List.map_cons,WordList.encode,WordList.length_cons,
      weaveEntry,pairBits_length] at ih ⊢
    omega

noncomputable def sproutCap : Polynomial ℕ :=
  Polynomial.C 12000000 * Polynomial.X^2 + 24*Polynomial.X + 10

theorem sprout_length (a : NodeTask) (i : SproutInput) (h : hasMatrix a)
    (ok : sproutValid a i) :
    (sproutRequest a i).length ≤ sproutCap.eval (nodeCap a) := by
  obtain ⟨hk,hb,hm,hj⟩ := sprout_valid a i ok
  have b := (WordList.Indices.bits_length_le i.B).trans hb
  have m := (WordList.Indices.bits_length_le i.M).trans hm
  have w := weave_length a i.L (sproutList a i) h ok.2.2.2.2
  have ms : (WordList.encode (i.masks.map flagWords)).length ≤ (weaveList (sproutList a i)).length :=
    sprout_masks _ _ _ _ _
  simp only [sproutRequest,sproutContext,weaveRequest,pairBits_length,trial_size,sproutCap,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    Polynomial.eval_pow,Polynomial.eval_ofNat] at w ⊢
  omega

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 9000000

noncomputable def sproutProgram :
    PolyComputes (((((bundleRun ∘ refill) ∘ sheetRestore) ∘ gateInsert) ∘ weaveRestore) ∘ sproutMake) :=
  sproutMakeProgram.comp weaveProgram

theorem sprout_machine_rate (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    let P := sproutProgram.time.comp sproutCap
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    ∃ costs : List ℕ, List.Forall₂
      (preparedCost sproutProgram sproutValid sproutRequest)
      (runTasks G r) costs ∧
    (2 ≤ n → ((zTotal G r + costs.sum : ℕ) : ℝ) ≤
      (9 + (priceConstant P : ℝ)) * ((n : ℝ)^(1600720/δ))^(priceDegree P)) := by
  apply prepared_rate sproutProgram sproutCap sproutValid sproutRequest G ε he q
  intro r a ha
  obtain ⟨i,ok,read,S,ds,hq,hb,hm⟩ := sprout_actual G r a ha
  have h := repack_run G r a ha
  refine ⟨i,ok,?_,sprout_length a i h ok⟩
  rw [Function.comp_apply,sprout_make a i ok read S ds hq hb hm]
  exact weave_word a i.L (sproutList a i) h ok.2.2.2.2

#print axioms sproutSeed
#print axioms sproutFeed
#print axioms sproutFeedProgram
#print axioms sprout_feed
#print axioms sproutContext
#print axioms sproutEntry
#print axioms sproutEntryProgram
#print axioms sprout_entry
#print axioms sproutRequest
#print axioms sproutMake
#print axioms sproutMakeProgram
#print axioms sprout_make
#print axioms sprout_masks
#print axioms sproutCap
#print axioms sprout_length
#print axioms sproutProgram
#print axioms sprout_machine_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
