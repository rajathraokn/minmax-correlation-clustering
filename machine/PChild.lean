import PStorage
import CorrelationClustering.AstraDeviceSheetRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

noncomputable def choiceHitBits (x : Tape) :=
  let n := extractPrefix x
  let c := discardPrefix x
  if decide (c = []) then List.replicate (plusOne n).length false
  else (padCell (pairBits (n,c.tail))).reverse

noncomputable def choiceHitBitsProgram : PolyComputes choiceHitBits := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have z := UnaryResources.copy_computes (a.comp plusOneProgram) (const_computes [false])
  have y := ((a.pair (b.comp WordOperations.tail_computes)).comp padCellProgram).comp reverse_computes
  have h := (b.comp isEmpty_computes).cond z y
  simpa only [choiceHitBits,Function.comp_def,RawUnary.copies_singleton] using h

theorem choice_hit_bits (n : ℕ) (c : Option ℕ) :
    choiceHitBits (pairBits (n.bits,WordList.Find.optionEncode (c.map Nat.bits))) = choiceWord n c := by
  cases c <;> simp [choiceHitBits,WordList.Find.optionEncode,choiceWord,
    extractPrefix_pairBits,discardPrefix_pairBits,pad_cell,plusOne,value_bits]

def labelContext (n : ℕ) (q : ℚ) (xs : List ℚ) (cs : List ℕ) :=
  pairBits (pairBits (n.bits,BinaryRational.encode q),pairBits (RationalArray.encode xs,addrWords cs))

noncomputable def labelCell (x : Tape) :=
  let v := extractPrefix x
  let i := discardPrefix x
  let n := extractPrefix (extractPrefix v)
  let q := discardPrefix (extractPrefix v)
  let row := extractPrefix (discardPrefix v)
  let ids := discardPrefix (discardPrefix v)
  let ctx := pairBits (q,pairBits (pairBits (n,i),row))
  choiceHitBits (pairBits (n,WordList.Find.run nearBit (pairBits (ctx,ids))))

noncomputable def labelCellProgram : PolyComputes labelCell := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have w := a.comp a
  have z := a.comp b
  have n := w.comp a
  have idx := (n.pair b).pair (z.comp a)
  have ctx := (w.comp b).pair idx
  have y := (ctx.pair (z.comp b)).comp (WordList.Find.run_computes nearProgram)
  have h := (n.pair y).comp choiceHitBitsProgram
  simpa only [labelCell,Function.comp_def] using h

theorem label_cell (n x : ℕ) (q : ℚ) (xs : List ℚ) (cs : List ℕ) :
    labelCell (pairBits (labelContext n q xs cs,x.bits)) =
      choiceWord n (localChoice n x q xs cs) := by
  simp only [labelCell,labelContext,discardPrefix_pairBits,extractPrefix_pairBits,addrWords,
    WordList.Find.run_encode,List.find?_map,Function.comp_def,localChoice]
  rw [← choice_hit_bits]
  simp only [← show oneIndex n x xs = pairBits (pairBits (n.bits,x.bits),RationalArray.encode xs)
    from rfl,near_bit]

noncomputable def flattenWords (x : Tape) :=
  WordList.Fold.run stackCell (2*Polynomial.X) (WordList.Fold.pack (WordList.reverse x) [] [])

noncomputable def flattenWordsProgram : PolyComputes flattenWords := by
  have p := WordList.Fold.pack_computes WordList.reverse_computes (const_computes []) (const_computes [])
  have h := p.comp (WordList.Fold.run_computes stackCellProgram (2*Polynomial.X))
  simpa only [flattenWords,Function.comp_def] using h

theorem flatten_words (ws : List Tape) :
    flattenWords (WordList.encode ws) = ws.flatten := by
  have eq : WordList.Fold.operation stackCell [] = (fun t w => w ++ t) := by
    funext a b
    exact stack_one a b
  have acc : ws.reverse.foldl (WordList.Fold.operation stackCell []) [] = ws.flatten := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      rw [List.reverse_cons,List.foldl_append,ih,List.foldl_cons,List.foldl_nil,stack_one,List.flatten_cons]
  rw [flattenWords,WordList.reverse_encode,← acc]
  apply WordList.Fold.run_encode _ _ _ _ _ (WordList.encode ws.reverse).length
  · intro j
    rw [eq]
    apply (stack_bound _ _).trans
    have e := WordList.length_encode_append (ws.reverse.take j) (ws.reverse.drop j)
    rw [List.take_append_drop] at e
    simp only [List.length_nil]
    omega
  · rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,WordList.Fold.length_pack]
    omega

noncomputable def labelRadius (x : Tape) :=
  let v := flagsToVertices x
  let u := discardPrefix (extractPrefix (discardPrefix v))
  BinaryRational.encode ((value (tickWord (flagsRun x)) : ℚ) / (value u : ℚ))

noncomputable def labelRadiusProgram : PolyComputes labelRadius := by
  have u := ((flagsProgram.comp discardPrefix_computes).comp extractPrefix_computes).comp
    discardPrefix_computes
  have h := RatOps.div (RatOps.nat (flagsRunProgram.comp tickWordProgram)) (RatOps.nat u)
  simpa only [labelRadius,Function.comp_def] using h

theorem label_radius (k K Z : ℕ) (bs : Tape) (xs : List ℚ) :
    labelRadius (flagRequest k K Z bs (distReply 0 xs [])) =
      BinaryRational.encode ((localTick k K Z bs xs : ℚ)/(128*Z : ℕ)) := by
  have e : flagsRun (flagRequest k K Z bs (distReply 0 xs [])) =
      packedScores (scoredRows k (4*Z/K) (128*Z) bs.length (flagPoints bs) xs) := by
    rw [flagsRun,Function.comp_apply,flags_vertices,vertexRun,Function.comp_apply,
      expand_request,distance_run]
    rfl
  rw [labelRadius,e,tick_word,flags_vertices]
  simp only [vertexRequest,extractPrefix_pairBits,discardPrefix_pairBits,localTick,value_bits]

noncomputable def buildLabels (x : Tape) :=
  let m := extractPrefix (flagData x)
  let row := (discardPrefix (extractPrefix (discardPrefix (flagData x)))).tail
  let ctx := pairBits (pairBits (WordList.lengthBits m,labelRadius x),pairBits (row,centersRun x))
  flattenWords (WordList.mapWith labelCell (pairBits (ctx,WordList.Indices.run m)))

noncomputable def buildLabelsProgram : PolyComputes buildLabels := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have m := flagDataProgram.comp a
  have row := (((flagDataProgram.comp b).comp a).comp b).comp WordOperations.tail_computes
  have ctx := ((m.comp WordList.lengthBits_computes).pair labelRadiusProgram).pair (row.pair centersProgram)
  have p := ((ctx.pair (m.comp WordList.Indices.run_computes)).comp
    (WordList.mapWith_computes labelCellProgram)).comp flattenWordsProgram
  simpa only [buildLabels,Function.comp_def] using p

theorem build_labels (k K Z : ℕ) (bs : Tape) (xs : List ℚ) :
    buildLabels (flagRequest k K Z bs (distReply 0 xs [])) = localRaw k K Z bs xs := by
  have ce : centersRun (flagRequest k K Z bs (distReply 0 xs [])) =
      addrWords (orderedIds k K Z bs xs) := by
    rw [centersRun,Function.comp_apply,Function.comp_apply,flags_vertices,vertex_context,
      context_order,orderedIds,centerList]
  have d : flagData (flagRequest k K Z bs (distReply 0 xs [])) =
      pairBits (flagWords bs,distReply 0 xs []) := by
    simp only [flagData,flagRequest,discardPrefix_pairBits]
  rw [buildLabels,ce,label_radius,d]
  simp only [distReply,extractPrefix_pairBits,discardPrefix_pairBits,List.tail_cons,flagWords,
    WordList.lengthBits_encode,List.length_map,WordList.Indices.run_encode,WordList.mapWith_encode,
    List.map_map,Function.comp_def,flatten_words,localRaw]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i _
  exact label_cell _ _ _ _ _

noncomputable def rawProgram : PolyComputes (buildLabels ∘ denseLift) :=
  denseLiftProgram.comp buildLabelsProgram

theorem raw_child (read : Query (Fin n)) (S : Finset (Fin n)) (B r L : ℕ) :
    (buildLabels ∘ denseLift)
      (denseRequest (startWord n r).1.1 L L (packedMask S) (denseRows read)) =
      childTableAt read B r L S := by
  rw [Function.comp_apply,dense_lift,build_labels,choice_child]

def sheetDense (a : NodeTask) := denseRequest a.k a.K a.Z a.bs a.qs

def sheetRequest (a : NodeTask) (b : ChildSheet) :=
  pairBits (sheetDense a,pairBits (a.v,pairBits (trialList b.L,
    pairBits (WordList.encode (b.masks.map flagWords),b.tail))))

noncomputable def sheetCell (x : Tape) :=
  let v := extractPrefix x
  let d := extractPrefix v
  let l := discardPrefix v
  let w := discardPrefix (flagData d)
  let r := pairBits (extractPrefix d,pairBits (WordList.lengthBits l,pairBits (l,
    pairBits (discardPrefix x,w))))
  (buildLabels (denseLift r)).reverse

noncomputable def sheetCellProgram : PolyComputes sheetCell := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have d := a.comp a
  have l := a.comp b
  have w := (d.comp flagDataProgram).comp b
  have r := (d.comp a).pair ((l.comp WordList.lengthBits_computes).pair (l.pair (b.pair w)))
  have h := (r.comp rawProgram).comp reverse_computes
  simpa only [sheetCell,Function.comp_def] using h

theorem sheet_cell (a : NodeTask) (L : ℕ) (bs : Tape) :
    sheetCell (pairBits (pairBits (sheetDense a,trialList L),flagWords bs)) =
      (sheetRow a L bs).reverse := by
  have e : WordList.lengthBits (trialList L) = L.bits := by
    rw [trialList,WordList.lengthBits_encode,List.length_replicate]
  simp only [sheetCell,sheetDense,denseRequest,flagRequest,flagData,discardPrefix_pairBits,
    extractPrefix_pairBits,e]
  change (buildLabels (denseLift (denseRequest a.k L L bs a.qs))).reverse = _
  rw [dense_lift,build_labels,sheetRow]

theorem sheet_rows (ws : List Tape) (t : Tape) :
    WordList.encode (ws.map List.reverse) ++ (false::t) = rawFeed ws t := by
  unfold rawFeed
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (true::UnitBox.wirePair w.reverse (WordList.encode (ws.map List.reverse))) ++ _ = _
    rw [List.cons_append,reply_pair,protect,List.append_assoc,ih,seriesFeed]
    rfl

noncomputable def sheetRestore (x : Tape) :=
  let d := extractPrefix x
  let z := discardPrefix x
  let p := discardPrefix z
  let v := discardPrefix p
  let t := extractPrefix (discardPrefix (discardPrefix d))
  let ctx := pairBits (d,extractPrefix p)
  let rows := WordList.mapWith sheetCell (pairBits (ctx,WordList.reverse (extractPrefix v)))
  let s := pairBits (WordList.lengthBits t,[])
  pairBits (d,pairBits (rows ++ false::pairBits (s,discardPrefix v),extractPrefix z))

noncomputable def sheetRestoreProgram : PolyComputes sheetRestore := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have p := b.comp b
  have v := p.comp b
  have t := ((a.comp b).comp b).comp a
  have c := a.pair (p.comp a)
  have ws := (v.comp a).comp WordList.reverse_computes
  have rows := (c.pair ws).comp (WordList.mapWith_computes sheetCellProgram)
  have s := (t.comp WordList.lengthBits_computes).pair (const_computes [])
  have tail := (const_computes [false]).append (s.pair (v.comp b))
  have h := a.pair ((rows.append tail).pair (b.comp a))
  simpa only [sheetRestore,Function.comp_def,List.singleton_append] using h

theorem sheet_restore (a : NodeTask) (b : ChildSheet) (ok : sheetValid a b) :
    sheetRestore (sheetRequest a b) = trimRequest a := by
  have s : pairBits (WordList.lengthBits
      (extractPrefix (discardPrefix (discardPrefix (sheetDense a)))),[]) = scaleTape a.Z := by
    simp only [sheetDense,denseRequest,flagRequest,extractPrefix_pairBits,discardPrefix_pairBits,
      trialList,WordList.lengthBits_encode,List.length_replicate,scaleTape,reply_bits]
    exact reply_pair _ _
  have f : ∀ ws : List Tape,
      WordList.mapWith sheetCell (pairBits (pairBits (sheetDense a,trialList b.L),
        WordList.encode (ws.map flagWords))) =
        WordList.encode ((ws.map (sheetRow a b.L)).map List.reverse) := by
    intro ws
    simp only [WordList.mapWith_encode,List.map_map,Function.comp_def,sheet_cell]
  simp only [sheetRestore,sheetRequest,extractPrefix_pairBits,discardPrefix_pairBits,
    WordList.reverse_encode,s]
  rw [← List.map_reverse,f,List.map_reverse (f := sheetRow a b.L)]
  change pairBits (sheetDense a,pairBits (WordList.encode
    (((b.masks.map (sheetRow a b.L)).reverse).map List.reverse) ++
      false::pairBits (scaleTape a.Z,b.tail),a.v)) = _
  have e : pairBits (scaleTape a.Z,b.tail) = protect (scaleTape a.Z) b.tail := reply_pair _ _
  rw [e,sheet_rows]
  exact congrArg (fun t => pairBits (sheetDense a,pairBits (t,a.v))) ok.2.2

theorem sheet_length (a : NodeTask) (b : ChildSheet) (h : hasMatrix a)
    (ok : sheetValid a b) :
    (sheetRequest a b).length ≤ 3000000 * nodeCap a ^ 2 := by
  let c := nodeCap a
  have one : 1 ≤ c := by unfold c nodeCap bundleCap; omega
  have le : c ≤ c^2 := Nat.le_self_pow (by decide) _
  have g : b.masks.length + b.tail.length ≤ c := sheet_size a b h ok
  have l : b.L ≤ 524288*c^2 := ok.1
  have n : a.bs.length ≤ c := by unfold c nodeCap bundleCap denseCap flagCap; omega
  have v : a.v.length ≤ c := by unfold c nodeCap bundleCap; omega
  have dc : (sheetDense a).length ≤ c := by
    have d : (sheetDense a).length ≤ denseCap a.k a.K a.Z a.bs.length a.qs :=
      flags_size a.k a.K a.Z a.bs _
    unfold c nodeCap bundleCap
    omega
  have m : (WordList.encode (b.masks.map flagWords)).length ≤ 10*c^2 := by
    have z := WordList.encode_le_bound (b.masks.map flagWords) (4*c) (by
      intro w hw
      obtain ⟨bs,hb,rfl⟩ := List.mem_map.mp hw
      have hw := WordList.encode_le_bound (bs.map fun t => [t]) 1 (by
        intro y hy
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
        exact le_rfl)
      rw [List.length_map,ok.2.1 bs hb] at hw
      unfold flagWords
      omega)
    rw [List.length_map] at z
    apply z.trans
    have x : b.masks.length ≤ c := by omega
    calc
      _ ≤ c * (10*c) := Nat.mul_le_mul x (by omega)
      _ = 10*c^2 := by ring
  change _ ≤ 3000000*c^2
  simp only [sheetRequest,pairBits_length,trial_size]
  omega

noncomputable def sheetProgram : PolyComputes ((bundleRun ∘ refill) ∘ sheetRestore) :=
  sheetRestoreProgram.comp trimProgram

noncomputable def sheetTime : Polynomial ℕ :=
  sheetProgram.time.comp (Polynomial.C 3000000 * Polynomial.X^2)

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 9000000

noncomputable def sheetMachine :=
  (afterWord sheetProgram depthBundle (.inl (.inl .first))).machine

theorem sheet_output (a : NodeTask) (b : ChildSheet) (h : hasMatrix a)
    (ok : sheetValid a b) (valid : nodeValid depthBundle (.inl (.inl .first)) a) :
    Nonempty (Turing.TM2OutputsInTime sheetMachine (sheetRequest a b) (some a.y)
      (nodePrice sheetTime a)) := by
  obtain ⟨le,r,i,hi,run⟩ := valid
  have e : ((bundleRun ∘ refill) ∘ sheetRestore) (sheetRequest a b) = nodeWord a := by
    rw [Function.comp_apply,sheet_restore a b ok,trim_word a h]
  rw [← e] at run
  have len := (sheet_length a b h ok).trans (Nat.mul_le_mul_left 3000000 (Nat.pow_le_pow_left le 2))
  rw [nodePrice,sheetTime,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X]
  exact after_word sheetProgram run hi len

def sheetRunCost (a : NodeTask) (m : ℕ) :=
  ∃ b, sheetValid a b ∧ Nonempty (Turing.TM2OutputsInTime sheetMachine (sheetRequest a b) (some a.y) m)

theorem sheet_machine (G : SignedGraph (Fin n)) (r : ℕ) :
    List.Forall₂ sheetRunCost (runTasks G r) ((runTasks G r).map (nodePrice sheetTime)) := by
  have ok (a : NodeTask) (ha : a ∈ runTasks G r) : sheetRunCost a (nodePrice sheetTime a) := by
    obtain ⟨b,hb⟩ := sheet_run G r a ha
    exact ⟨b,hb,sheet_output a b (repack_run G r a ha) hb (((forest_run G r).2 a ha).1)⟩
  generalize runTasks G r = xs at *
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    exact .cons (ok a List.mem_cons_self) (ih fun b hb => ok b (List.mem_cons_of_mem _ hb))

theorem sheet_machine_rate (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    ∃ costs : List ℕ, List.Forall₂ sheetRunCost (runTasks G r) costs ∧
    (2 ≤ n → ((zTotal G r + costs.sum : ℕ) : ℝ) ≤
      (9 + (priceConstant sheetTime : ℝ)) * ((n : ℝ)^(1600720/δ))^(priceDegree sheetTime)) := by
  intro δ r a
  obtain ⟨len,eq,bound,steps⟩ := pricing_rate sheetTime G ε he q
  exact ⟨len,eq,bound,_,sheet_machine G r,steps⟩

#print axioms choiceHitBits
#print axioms choiceHitBitsProgram
#print axioms choice_hit_bits
#print axioms labelContext
#print axioms labelCell
#print axioms labelCellProgram
#print axioms label_cell
#print axioms flattenWords
#print axioms flattenWordsProgram
#print axioms flatten_words
#print axioms labelRadius
#print axioms labelRadiusProgram
#print axioms label_radius
#print axioms buildLabels
#print axioms buildLabelsProgram
#print axioms build_labels
#print axioms rawProgram
#print axioms raw_child
#print axioms sheetDense
#print axioms sheetRequest
#print axioms sheetCell
#print axioms sheetCellProgram
#print axioms sheet_cell
#print axioms sheet_rows
#print axioms sheetRestore
#print axioms sheetRestoreProgram
#print axioms sheet_restore
#print axioms sheet_length
#print axioms sheetProgram
#print axioms sheetTime
#print axioms sheetMachine
#print axioms sheet_output
#print axioms sheetRunCost
#print axioms sheet_machine
#print axioms sheet_machine_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
