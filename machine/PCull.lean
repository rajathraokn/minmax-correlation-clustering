import PHarvest
import CorrelationClustering.AstraDeviceCullActual

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst

theorem cull_injective : Function.Injective (fun w : Tape => value (w ++ [true])) := by
  have pos (x : Tape) : 0 < value (x ++ [true]) := by
    induction x with
    | nil => decide
    | cons b x ih =>
      rw [List.cons_append,value]
      omega
  intro x y h
  dsimp only at h
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons b y =>
      have := pos y
      change 1 = value ((b::y) ++ [true]) at h
      rw [List.cons_append,value] at h
      omega
  | cons a x ih =>
    cases y with
    | nil =>
      have := pos x
      change value ((a::x) ++ [true]) = 1 at h
      rw [List.cons_append,value] at h
      omega
    | cons b y =>
      simp only [List.cons_append,value] at h
      have e : a = b := by cases a <;> cases b <;> simp at h ⊢ <;> omega
      exact congrArg₂ List.cons e (ih (by rw [e] at h; omega))

noncomputable def cullEqual (x : Tape) :=
  natEq (pairBits (extractPrefix x ++ [true],discardPrefix x ++ [true]))

noncomputable def cullEqualProgram : PolyComputes (fun x => [cullEqual x]) := by
  have t := const_computes [true]
  have p := ((extractPrefix_computes.append t).pair
    (discardPrefix_computes.append t)).comp natEq_computes
  simpa only [cullEqual,Function.comp_def] using p

theorem cull_equal (x y : Tape) : cullEqual (pairBits (x,y)) = decide (x = y) := by
  simp only [cullEqual,natEq,extractPrefix_pairBits,discardPrefix_pairBits]
  exact decide_eq_decide.mpr cull_injective.eq_iff

noncomputable def cullItem (x : Tape) :=
  let v := discardPrefix x
  let t := discardPrefix v
  if WordList.Find.run cullEqual v = [] then true :: v else t

noncomputable def cullItemProgram : PolyComputes cullItem := by
  have b := discardPrefix_computes
  have q := (b.comp (WordList.Find.run_computes cullEqualProgram)).comp isEmpty_computes
  have p := q.cond ((const_computes [true]).append b) (b.comp b)
  simpa only [cullItem,Function.comp_def,List.cons_append,List.nil_append,decide_eq_true_eq] using p

theorem cull_item (x : Tape) (ws : List Tape) :
    WordList.Fold.operation cullItem [] (WordList.encode ws.dedup) x =
      WordList.encode (x::ws).dedup := by
  have e : WordList.Find.run cullEqual (pairBits (x,WordList.encode ws.dedup)) = [] ↔ x ∉ ws := by
    rw [WordList.Find.run_encode,BinaryOpeningActivity.optionEncode_nil_iff,List.find?_eq_none]
    simp [cull_equal]
    exact ⟨fun h hx => h _ hx rfl,fun h _ hy e => h (e.symm ▸ hy)⟩
  simp only [WordList.Fold.operation,cullItem,discardPrefix_pairBits,e]
  by_cases h : x ∈ ws
  · rw [if_neg (not_not.mpr h),List.dedup_cons_of_mem h]
  · rw [if_pos h,List.dedup_cons_of_notMem h]
    rfl

theorem cull_fold (ws : List Tape) :
    ws.reverse.foldl (WordList.Fold.operation cullItem []) [] = WordList.encode ws.dedup := by
  induction ws with
  | nil => rfl
  | cons x ws ih =>
    rw [List.reverse_cons,List.foldl_append,ih,List.foldl_cons,List.foldl_nil,cull_item]

theorem cull_shrink (ws : List Tape) :
    (WordList.encode ws.dedup).length ≤ (WordList.encode ws).length := by
  induction ws with
  | nil => exact le_rfl
  | cons x ws ih =>
    by_cases h : x ∈ ws
    · rw [List.dedup_cons_of_mem h,WordList.encode,WordList.length_cons]
      omega
    · rw [List.dedup_cons_of_notMem h]
      simp only [WordList.encode,WordList.length_cons]
      omega

noncomputable def cullUnique (x : Tape) :=
  WordList.Fold.run cullItem (2*Polynomial.X) (WordList.Fold.pack (WordList.reverse x) [] [])

noncomputable def cullUniqueProgram : PolyComputes cullUnique := by
  have p := WordList.Fold.pack_computes WordList.reverse_computes (const_computes []) (const_computes [])
  have h := p.comp (WordList.Fold.run_computes cullItemProgram (2*Polynomial.X))
  simpa only [cullUnique,Function.comp_def] using h

theorem cull_unique (ws : List Tape) :
    cullUnique (WordList.encode ws) = WordList.encode ws.dedup := by
  rw [cullUnique,WordList.reverse_encode,
    WordList.Fold.run_encode cullItem (2*Polynomial.X) [] [] ws.reverse (WordList.encode ws.reverse).length,
    cull_fold]
  · intro j
    have e := cull_fold (ws.reverse.take j).reverse
    rw [List.reverse_reverse] at e
    rw [e]
    apply (cull_shrink _).trans
    rw [WordList.length_encode_reverse]
    exact WordList.length_encode_take _ _
  · rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,WordList.Fold.length_pack]
    omega

theorem cull_list (ms : List Tape) : cullUnique (harvestList ms) = harvestList ms.dedup := by
  have inj : Function.Injective flagWords := by
    have h (bs : Tape) : flattenWords (flagWords bs) = bs := by
      rw [flagWords,flatten_words]
      induction bs <;> simp [*]
    exact Function.LeftInverse.injective (f := flagWords) (g := flattenWords) h
  rw [harvestList,cull_unique,List.dedup_map_of_injective inj,harvestList]

def cullInput (k L : ℕ) (bs ts : Tape) (xs : List ℚ) :=
  WordList.Fold.pack (trialList k) (spoolContext k L bs xs) (harvestState (ts,[]))

noncomputable def cullRun (x : Tape) := discardPrefix (WordList.Fold.run harvestOp spoolLimit x)

noncomputable def cullProgram : PolyComputes cullRun :=
  (WordList.Fold.run_computes harvestOpProgram spoolLimit).comp discardPrefix_computes

theorem cull_loop (read : Query (Fin n)) (U T : Finset (Fin n)) (k L : ℕ) :
    let bs := packedMask U
    let ts := packedMask T
    let xs := stretchRows (denseRows read)
    cullRun (cullInput k L bs ts xs) = harvestList (harvestRounds k L bs xs k (ts,[])).2 := by
  intro bs ts xs
  let ws : List Tape := List.replicate k []
  let ctx := spoolContext k L bs xs
  let a := harvestState (ts,[])
  let c := (WordList.Fold.pack (WordList.encode ws) ctx a).length
  have ha : a.length = 2*(4*n)+1 := by
    simp [a,harvestState,pairBits_length,spool_mask,ts,packedMask,harvestList,WordList.encode]
  have hw : (WordList.encode ws).length = 2*k := trial_size k
  have hc : c = 2*(WordList.encode ws).length + 2*ctx.length + a.length + 2 :=
    WordList.Fold.length_pack _ _ _
  have bound (i : ℕ) :
      ((ws.take i).foldl (WordList.Fold.operation harvestOp ctx) a).length ≤ 24*(c+1)^3 := by
    have hj : (ws.take i).length ≤ c := by rw [List.length_take]; simp only [ws,List.length_replicate]; omega
    have hn : n ≤ c := by omega
    have hs := cull_prefix read U T k L (ws.take i).length [] (by simp)
    rw [harvest_fold read U T k L (ws.take i) [],harvestState,pairBits_length,spool_mask,hs.1]
    let ms := (harvestRounds k L bs xs (ws.take i).length (ts,[])).2
    have e := WordList.encode_le_bound (ms.map flagWords) (4*n) (by
      intro w hw
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
      rw [spool_mask,hs.2.2 t ht])
    rw [List.length_map] at e
    have hl : ms.length ≤ (ws.take i).length*n := by simpa only [List.length_nil,zero_add] using hs.2.1
    refine le_trans (Nat.add_le_add_left (e.trans (Nat.mul_le_mul_right _ hl)) _) ?_
    exact cull_cap hj hn
  have lim : 2*(WordList.encode ws).length+2*ctx.length+24*(c+1)^3+2 ≤ spoolLimit.eval c := by
    simp only [spoolLimit,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,
      Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_one]
    omega
  change discardPrefix (WordList.Fold.run harvestOp spoolLimit
    (WordList.Fold.pack (WordList.encode ws) ctx a)) = _
  rw [WordList.Fold.run_encode harvestOp spoolLimit ctx a ws _ bound lim]
  unfold ctx a bs ts xs
  rw [harvest_fold read U T k L ws [],harvestState,discardPrefix_pairBits]
  simp only [ws,List.length_replicate]

noncomputable def cullFeed (x : Tape) :=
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
  cullUnique (cullRun (WordList.Fold.pack k ctx (pairBits (ts,[]))))

noncomputable def cullFeedProgram : PolyComputes cullFeed := by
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
  have p := ((WordList.Fold.pack_computes k ctx (ts.pair (const_computes []))).comp cullProgram).comp cullUniqueProgram
  simpa only [cullFeed,Function.comp_def,value_bits] using p

theorem cull_feed (read : Query (Fin n)) (S : Finset (Fin n)) (k K Z L M : ℕ) :
    cullFeed (sproutSeed k L M (denseRequest k K Z (packedMask S) (denseRows read))) =
      harvestList (cullMasks k K Z L M (packedMask S) (stretchRows (denseRows read))) := by
  let xs := stretchRows (denseRows read)
  let bs := packedMask S
  let us := localRemain k K Z bs xs
  let ts := peripheryMask us (256*(128*Z)) M xs
  have dup : trialList k ++ trialList k = trialList (2*k) := by
    rw [trialList,trialList,← WordList.encode_append,← List.replicate_add,two_mul]
  have z : WordList.lengthBits (trialList Z) = Z.bits := by
    rw [trialList,WordList.lengthBits_encode,List.length_replicate]
  have d : 32768 * Z = 256*(128*Z) := by ring
  simp only [cullFeed,sproutSeed,discardPrefix_pairBits,extractPrefix_pairBits,dense_lift,keep_words,dup]
  simp only [flagData,flagRequest,distReply,discardPrefix_pairBits,extractPrefix_pairBits,
    List.tail_cons,z,value_bits,d]
  change cullUnique (cullRun (WordList.Fold.pack (trialList k) (spoolContext k L us xs)
    (pairBits (peripheryRun (peripheryInput us (256*(128*Z)) M xs),[])))) = _
  rw [periphery_run]
  change cullUnique (cullRun (cullInput k L us ts xs)) = harvestList (harvestRounds k L us xs k (ts,[])).2.dedup
  unfold ts us bs xs
  rw [gate_grid read S k K Z L M,periphery_mask,cull_loop,cull_list]

abbrev CullRequest := ℕ × ℕ × ℕ × Tape

def cullFields (a : NodeTask) (i : CullRequest) :=
  cullData a i.1 i.2.1 i.2.2.1 i.2.2.2

def cullRequest (a : NodeTask) (i : CullRequest) :=
  pairBits (sproutContext a i.1 i.2.1,pairBits (i.2.2.1.bits,i.2.2.2))

noncomputable def cullMake (x : Tape) :=
  let v := extractPrefix x
  let c := extractPrefix v
  let k := extractPrefix c
  let l := extractPrefix (discardPrefix c)
  let t := discardPrefix x
  let d := discardPrefix v
  let ms := cullFeed (pairBits (pairBits (k,pairBits (WordList.lengthBits l,extractPrefix t)),d))
  pairBits (v,pairBits (extractPrefix t,pairBits (ms,discardPrefix t)))

noncomputable def cullMakeProgram : PolyComputes cullMake := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have c := a.comp a
  have k := c.comp a
  have l := (c.comp b).comp a
  have m := b.comp a
  have z := (l.comp WordList.lengthBits_computes).pair m
  have ms := ((k.pair z).pair (a.comp b)).comp cullFeedProgram
  have p := a.pair (m.pair (ms.pair (b.comp b)))
  simpa only [cullMake,Function.comp_def] using p

theorem cull_make (a : NodeTask) (i : CullRequest) (read : Query (Fin n)) (S : Finset (Fin n))
    (hq : a.qs = denseRows read) (hb : a.bs = packedMask S) :
    cullMake (cullRequest a i) = sproutRequest a (cullFields a i) := by
  have e : WordList.lengthBits (trialList i.1) = i.1.bits := by
    rw [trialList,WordList.lengthBits_encode,List.length_replicate]
  have eq : cullFeed (sproutSeed a.k i.1 i.2.2.1 (sheetDense a)) =
      harvestList (cullFields a i).masks := by
    simp only [cullFields,cullData,sheetDense,hq,hb,cull_feed]
  unfold sproutSeed at eq
  simp only [cullMake,cullRequest,sproutContext,extractPrefix_pairBits,discardPrefix_pairBits,e,eq]
  rfl

theorem cull_length (a : NodeTask) (i : CullRequest) :
    (cullRequest a i).length ≤ (sproutRequest a (cullFields a i)).length := by
  simp only [cullRequest,sproutRequest,cullFields,cullData,pairBits_length]
  omega

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 9000000

noncomputable def cullBatchProgram :
    PolyComputes ((((((bundleRun ∘ refill) ∘ sheetRestore) ∘ gateInsert) ∘ weaveRestore) ∘ sproutMake) ∘ cullMake) :=
  cullMakeProgram.comp sproutProgram

theorem cull_machine_rate (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    let P := cullBatchProgram.time.comp sproutCap
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    ∃ costs : List ℕ, List.Forall₂
      (preparedCost cullBatchProgram (fun b i => sproutValid b (cullFields b i)) cullRequest)
      (runTasks G r) costs ∧
    (2 ≤ n → ((zTotal G r + costs.sum : ℕ) : ℝ) ≤
      (9 + (priceConstant P : ℝ)) * ((n : ℝ)^(1600720/δ))^(priceDegree P)) := by
  apply prepared_rate cullBatchProgram sproutCap (fun b i => sproutValid b (cullFields b i)) cullRequest G ε he q
  intro r a ha
  obtain ⟨L,B,M,jobs,ok,read,S,ds,hq,hb,hm⟩ := cull_actual G r a ha
  have h := repack_run G r a ha
  let i : CullRequest := (L,B,M,jobs)
  refine ⟨i,ok,?_,(cull_length a i).trans (sprout_length a (cullFields a i) h ok)⟩
  rw [Function.comp_apply,cull_make a i read S hq hb,Function.comp_apply,
    sprout_make a (cullFields a i) ok read S ds hq hb hm]
  exact weave_word a L (sproutList a (cullFields a i)) h ok.2.2.2.2

#print axioms cull_injective
#print axioms cullEqual
#print axioms cullEqualProgram
#print axioms cull_equal
#print axioms cullItem
#print axioms cullItemProgram
#print axioms cull_item
#print axioms cull_fold
#print axioms cull_shrink
#print axioms cullUnique
#print axioms cullUniqueProgram
#print axioms cull_unique
#print axioms cull_list
#print axioms cullInput
#print axioms cullRun
#print axioms cullProgram
#print axioms cull_loop
#print axioms cullFeed
#print axioms cullFeedProgram
#print axioms cull_feed
#print axioms cullFields
#print axioms cullRequest
#print axioms cullMake
#print axioms cullMakeProgram
#print axioms cull_make
#print axioms cull_length
#print axioms cullBatchProgram
#print axioms cull_machine_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
