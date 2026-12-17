import PChild
import CorrelationClustering.AstraDeviceGateChild

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

noncomputable def gateFlag (x : Tape) :=
  let v := extractPrefix x
  let i := discardPrefix x
  let bs := extractPrefix v
  let c := discardPrefix v
  let ids := extractPrefix c
  let ctx := discardPrefix c
  let b := extractPrefix ctx
  let z := discardPrefix ctx
  let n := extractPrefix (extractPrefix z)
  let a := pairBits (pairBits (n,i),discardPrefix z)
  let hit := WordList.Find.run nearBit (pairBits (pairBits (discardPrefix b,a),ids))
  let p := pairBits (pairBits (extractPrefix b,a),hit.tail)
  if flagTest (pairBits (bs,i)) then
    if decide (hit = []) then [false] else [!nearBit p]
  else [false]

noncomputable def gateFlagProgram : PolyComputes gateFlag := by
  have l := extractPrefix_computes
  have r := discardPrefix_computes
  have c := l.comp r
  have h := c.comp r
  have b := h.comp l
  have z := h.comp r
  have a := (((z.comp l).comp l).pair r).pair (z.comp r)
  have f := (((b.comp r).pair a).pair (c.comp l)).comp (WordList.Find.run_computes nearProgram)
  have d := (((b.comp l).pair a).pair (f.comp WordOperations.tail_computes)).comp farProgram
  have m := ((l.comp l).pair r).comp flagTestProgram
  have p := m.cond ((f.comp isEmpty_computes).cond (const_computes [false]) d) (const_computes [false])
  simpa only [gateFlag,Function.comp_def] using p

def gateContext (bs : Tape) (j u : ℕ) (pts : List ℕ) (xs : List ℚ) (cs : List ℕ) :=
  pairBits (flagWords bs,pairBits (addrWords cs,rangeContext bs.length j u pts xs))

theorem gate_flag (bs : Tape) (j u : ℕ) (pts : List ℕ) (xs : List ℚ) (cs : List ℕ) (x : ℕ) :
    gateFlag (pairBits (gateContext bs j u pts xs cs,x.bits)) =
      [bs[x]?.getD false && localGate bs.length x j u xs cs] := by
  have choice (q : ℚ) : WordList.Find.run nearBit
      (pairBits (pairBits (BinaryRational.encode q,oneIndex bs.length x xs),addrWords cs)) =
      WordList.Find.optionEncode ((localChoice bs.length x q xs cs).map Nat.bits) := by
    simp only [addrWords,WordList.Find.run_encode,List.find?_map,Function.comp_def,near_bit,
      localChoice]
  have idx : pairBits (pairBits (bs.length.bits,x.bits),RationalArray.encode xs) =
      oneIndex bs.length x xs := rfl
  simp only [gateFlag,gateContext,rangeContext,boundPair,vertexInput,extractPrefix_pairBits,
    discardPrefix_pairBits,flag_test,idx,choice,localGate]
  cases bs[x]?.getD false with
  | false => simp
  | true =>
    cases localChoice bs.length x (((j : ℚ)+1)/u) xs cs <;>
      simp [WordList.Find.optionEncode,near_bit]

noncomputable def buildRemain (x : Tape) :=
  let bs := extractPrefix (flagData x)
  let ctx := pairBits (bs,pairBits (centersRun x,vertexContext (flagsToVertices x)))
  flattenWords (WordList.mapWith gateFlag (pairBits (ctx,WordList.Indices.run bs)))

noncomputable def buildRemainProgram : PolyComputes buildRemain := by
  have bs := flagDataProgram.comp extractPrefix_computes
  have ctx := bs.pair (centersProgram.pair (flagsProgram.comp vertexContextProgram))
  have p := ((ctx.pair (bs.comp WordList.Indices.run_computes)).comp
    (WordList.mapWith_computes gateFlagProgram)).comp flattenWordsProgram
  simpa only [Function.comp_def,buildRemain] using p

theorem build_remain (k K Z : ℕ) (bs : Tape) (xs : List ℚ) :
    buildRemain (flagRequest k K Z bs (distReply 0 xs [])) = localRemain k K Z bs xs := by
  have ce : centersRun (flagRequest k K Z bs (distReply 0 xs [])) =
      addrWords (orderedIds k K Z bs xs) := by
    rw [centersRun,Function.comp_apply,Function.comp_apply,flags_vertices,vertex_context,
      context_order,orderedIds,centerList]
  have d : extractPrefix (flagData (flagRequest k K Z bs (distReply 0 xs []))) = flagWords bs := by
    simp only [flagData,flagRequest,discardPrefix_pairBits,extractPrefix_pairBits]
  have e : WordList.Indices.run (flagWords bs) = addrWords (List.range bs.length) := by
    rw [flagWords,WordList.Indices.run_encode,List.length_map,addrWords]
  rw [buildRemain,ce,d,flags_vertices,vertex_context,e]
  let ctx := gateContext bs (localTick k K Z bs xs) (128*Z) (flagPoints bs) xs (orderedIds k K Z bs xs)
  change flattenWords (WordList.mapWith gateFlag (pairBits (ctx,addrWords (List.range bs.length)))) = _
  rw [addrWords,WordList.mapWith_encode,flatten_words,List.map_map]
  simp [ctx,Function.comp_def,gate_flag,localRemain]
  generalize List.range bs.length = is'
  induction is' <;> simp [*]

noncomputable def remainProgram : PolyComputes (buildRemain ∘ denseLift) :=
  denseLiftProgram.comp buildRemainProgram

theorem remain_child (read : Query (Fin n)) (S : Finset (Fin n)) (B r L : ℕ) :
    (buildRemain ∘ denseLift)
      (denseRequest (startWord n r).1.1 L L (packedMask S) (denseRows read)) =
      packedMask (childMaskAt read B r L S) := by
  rw [Function.comp_apply,dense_lift,build_remain,gate_child]

def gateMaskRow (a : NodeTask) (L : ℕ) (bs : Tape) :=
  localRemain a.k L L bs (stretchRows a.qs)

noncomputable def gateMaskCell (x : Tape) :=
  let v := extractPrefix x
  let d := extractPrefix v
  let l := discardPrefix v
  let w := discardPrefix (flagData d)
  let r := pairBits (extractPrefix d,pairBits (WordList.lengthBits l,pairBits (l,
    pairBits (discardPrefix x,w))))
  (buildRemain (denseLift r)).reverse

noncomputable def gateMaskCellProgram : PolyComputes gateMaskCell := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have d := a.comp a
  have l := a.comp b
  have w := (d.comp flagDataProgram).comp b
  have r := (d.comp a).pair ((l.comp WordList.lengthBits_computes).pair (l.pair (b.pair w)))
  have h := (r.comp remainProgram).comp reverse_computes
  simpa only [gateMaskCell,Function.comp_def] using h

theorem gate_mask_cell (a : NodeTask) (L : ℕ) (bs : Tape) :
    gateMaskCell (pairBits (pairBits (sheetDense a,trialList L),flagWords bs)) =
      (gateMaskRow a L bs).reverse := by
  have e : WordList.lengthBits (trialList L) = L.bits := by
    rw [trialList,WordList.lengthBits_encode,List.length_replicate]
  simp only [gateMaskCell,sheetDense,denseRequest,flagRequest,flagData,discardPrefix_pairBits,
    extractPrefix_pairBits,e]
  change (buildRemain (denseLift (denseRequest a.k L L bs a.qs))).reverse = _
  rw [dense_lift,build_remain,gateMaskRow]

def gateRows (a : NodeTask) (b : ChildSheet) :=
  rawFeed (b.masks.map (gateMaskRow a b.L)).reverse b.tail

noncomputable def gateRowsRun (x : Tape) :=
  let d := extractPrefix x
  let p := discardPrefix (discardPrefix x)
  let v := discardPrefix p
  let ctx := pairBits (d,extractPrefix p)
  let rows := WordList.mapWith gateMaskCell (pairBits (ctx,WordList.reverse (extractPrefix v)))
  rows ++ false::discardPrefix v

noncomputable def gateRowsProgram : PolyComputes gateRowsRun := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have p := b.comp b
  have v := p.comp b
  have c := a.pair (p.comp a)
  have ws := (v.comp a).comp WordList.reverse_computes
  have rows := (c.pair ws).comp (WordList.mapWith_computes gateMaskCellProgram)
  have h := rows.append ((const_computes [false]).append (v.comp b))
  simpa only [gateRowsRun,Function.comp_def,List.singleton_append] using h

theorem gate_rows_run (a : NodeTask) (b : ChildSheet) :
    gateRowsRun (sheetRequest a b) = gateRows a b := by
  have f : ∀ ws : List Tape,
      WordList.mapWith gateMaskCell (pairBits (pairBits (sheetDense a,trialList b.L),
        WordList.encode (ws.map flagWords))) =
        WordList.encode ((ws.map (gateMaskRow a b.L)).map List.reverse) := by
    intro ws
    simp only [WordList.mapWith_encode,List.map_map,Function.comp_def,gate_mask_cell]
  simp only [gateRowsRun,sheetRequest,extractPrefix_pairBits,discardPrefix_pairBits,
    WordList.reverse_encode]
  rw [← List.map_reverse,f,List.map_reverse (f := gateMaskRow a b.L),sheet_rows,gateRows]

theorem gate_rows (read : Query (Fin n)) (B r L : ℕ) (ds : List (Finset (Fin n)))
    (a : NodeTask) (hk : a.k = (startWord n r).1.1) (hq : a.qs = denseRows read) (t : Tape) :
    gateRows a ⟨L,ds.map packedMask,t⟩ =
      maskStream (ds.map (childMaskAt read B r L)).reverse t := by
  have e : (ds.map packedMask).map (gateMaskRow a L) =
      (ds.map (childMaskAt read B r L)).map packedMask := by
    simp only [List.map_map,gateMaskRow,hk,hq,Function.comp_def]
    exact List.map_congr_left (fun x _ => gate_child read x B r L)
  dsimp only [gateRows]
  rw [e,← List.map_reverse]
  generalize (ds.map (childMaskAt read B r L)).reverse = ws
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    unfold rawFeed maskStream at *
    rw [List.map_cons,seriesFeed,seriesFeed,ih]

def gateFill (a : NodeTask) (b : ChildSheet) := { b with tail := gateRows a b }

def gateValid (a : NodeTask) (b : ChildSheet) := sheetValid a (gateFill a b)

theorem gate_suffix (read : Query (Fin n)) (S : Finset (Fin n)) (B r Z L : ℕ)
    (ds : List (Finset (Fin n))) (a : NodeTask)
    (hk : a.k = (startWord n r).1.1) (hz : a.Z = Z) (hl : L = (scaleWord a.k a.Z).1.2.1)
    (hs : a.bs = packedMask S) (hq : a.qs = denseRows read)
    (ht : a.t = suffixRest read B r Z L ds) :
    ∃ b, gateValid a b := by
  let blocks := seriesAux (fun S => protect (siblingArgs read B r L L S).1) ds []
  let t := protect (protect blocks []) []
  refine ⟨⟨L,ds.map packedMask,t⟩,?_⟩
  rw [gateValid,gateFill,gate_rows read B r L ds a hk hq t]
  refine ⟨?_,?_,?_⟩
  · have eq : a.k = rounds a.bs.length := by simp [hs,hk,packedMask,(startWord_spec n r).1]
    exact hl.le.trans (sheet_scale a eq)
  · intro bs h
    obtain ⟨P,_,rfl⟩ := List.mem_map.mp h
    simp [hs,packedMask]
  · have eq : (ds.map packedMask).map (sheetRow a L) = ds.map (childTableAt read B r L) := by
      simp only [List.map_map,sheetRow,hk,hq,Function.comp_def]
      exact List.map_congr_left (fun x _ => choice_child read x B r L)
    dsimp only [sheetData]
    rw [eq,hz,ht,suffixRest,← reply_pair (matrixInput read),UnitBox.wire_split]

set_option maxHeartbeats 1500000 in
theorem gate_full_node (w : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) :
    ∃ b, gateValid (nodeTask w S B r K Z) b := by
  exact gate_suffix w S B r Z _ _ _ rfl rfl rfl rfl rfl rfl

set_option maxHeartbeats 1500000 in
theorem gate_full_tree (B r s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (w : Query (Fin n)) :
    ∀ a ∈ taskTree B r s S K Z w, ∃ b, gateValid a b := by
  induction s generalizing S K Z w with
  | zero => simp [taskTree]
  | succ s ih =>
    rw [taskTree]
    intro a ha
    split at ha
    · rw [List.mem_singleton] at ha
      exact ha.symm ▸ gate_full_node w S B r K Z
    · rcases List.mem_append.mp ha with h | h
      · obtain ⟨ys,hy,mem⟩ := List.mem_flatten.mp h
        obtain ⟨P,_,rfl⟩ := List.mem_map.mp hy
        exact ih P _ _ w a mem
      · split at h
        · exact ih _ _ _ _ a h
        · simp at h

theorem gate_full_dispatch [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) : ∀ a ∈ dispatchTasks db r h, ∃ b, gateValid a b := by
  unfold dispatchTasks
  cases (searchDB db r h n le_rfl).1 with
  | none => simp
  | some a =>
    by_cases hn : n = 0
    · simp [hn]
    by_cases hz : a.B = 0
    · simp [hz]
    simp only [hn,hz,if_false]
    exact gate_full_tree a.B r r (rootSet n) 1 (startWord n r).1.2 a.read

theorem gate_full_run (G : SignedGraph (Fin n)) (r : ℕ) :
    ∀ a ∈ runTasks G r, ∃ b, gateValid a b := by
  exact @gate_full_dispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)

noncomputable def gateInsert (x : Tape) :=
  let v := discardPrefix x
  let z := discardPrefix v
  let w := discardPrefix z
  pairBits (extractPrefix x,pairBits (extractPrefix v,
    pairBits (extractPrefix z,pairBits (extractPrefix w,gateRowsRun x))))

noncomputable def gateInsertProgram : PolyComputes gateInsert := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have z := b.comp b
  have w := z.comp b
  have h := a.pair ((b.comp a).pair ((z.comp a).pair ((w.comp a).pair gateRowsProgram)))
  simpa only [gateInsert,Function.comp_def] using h

theorem gate_insert (a : NodeTask) (b : ChildSheet) :
    gateInsert (sheetRequest a b) = sheetRequest a (gateFill a b) := by
  rw [gateInsert,gate_rows_run]
  simp only [gateFill,sheetRequest,extractPrefix_pairBits,discardPrefix_pairBits]

theorem gate_length (a : NodeTask) (b : ChildSheet) (h : hasMatrix a)
    (ok : gateValid a b) :
    (sheetRequest a b).length ≤ 3000000 * nodeCap a ^ 2 := by
  apply le_trans _ (sheet_length a (gateFill a b) h ok)
  have e : b.tail.length ≤ (gateRows a b).length :=
    (Nat.le_add_left _ _).trans (sheet_feed (b.masks.map (gateMaskRow a b.L)).reverse b.tail)
  simp only [sheetRequest,gateFill,pairBits_length]
  omega

noncomputable def gateBatchProgram :
    PolyComputes (((bundleRun ∘ refill) ∘ sheetRestore) ∘ gateInsert) :=
  gateInsertProgram.comp sheetProgram

noncomputable def gateBatchTime : Polynomial ℕ :=
  gateBatchProgram.time.comp (Polynomial.C 3000000 * Polynomial.X^2)

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 9000000

noncomputable def gateBatchMachine :=
  (afterWord gateBatchProgram depthBundle (.inl (.inl .first))).machine

theorem gate_batch_output (a : NodeTask) (b : ChildSheet) (h : hasMatrix a)
    (ok : gateValid a b) (valid : nodeValid depthBundle (.inl (.inl .first)) a) :
    Nonempty (Turing.TM2OutputsInTime gateBatchMachine (sheetRequest a b) (some a.y)
      (nodePrice gateBatchTime a)) := by
  obtain ⟨le,r,i,hi,run⟩ := valid
  have e : (((bundleRun ∘ refill) ∘ sheetRestore) ∘ gateInsert) (sheetRequest a b) = nodeWord a := by
    rw [Function.comp_apply,gate_insert,Function.comp_apply,sheet_restore a (gateFill a b) ok,trim_word a h]
  rw [← e] at run
  have len := (gate_length a b h ok).trans (Nat.mul_le_mul_left 3000000 (Nat.pow_le_pow_left le 2))
  rw [nodePrice,gateBatchTime,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X]
  exact after_word gateBatchProgram run hi len

def gateBatchCost (a : NodeTask) (m : ℕ) :=
  ∃ b, gateValid a b ∧ Nonempty (Turing.TM2OutputsInTime gateBatchMachine (sheetRequest a b) (some a.y) m)

theorem gate_batch_machine (G : SignedGraph (Fin n)) (r : ℕ) :
    List.Forall₂ gateBatchCost (runTasks G r) ((runTasks G r).map (nodePrice gateBatchTime)) := by
  have ok (a : NodeTask) (ha : a ∈ runTasks G r) : gateBatchCost a (nodePrice gateBatchTime a) := by
    obtain ⟨b,hb⟩ := gate_full_run G r a ha
    exact ⟨b,hb,gate_batch_output a b (repack_run G r a ha) hb (((forest_run G r).2 a ha).1)⟩
  generalize runTasks G r = xs at *
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    exact .cons (ok a List.mem_cons_self) (ih fun b hb => ok b (List.mem_cons_of_mem _ hb))

theorem gate_batch_machine_rate (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    ∃ costs : List ℕ, List.Forall₂ gateBatchCost (runTasks G r) costs ∧
    (2 ≤ n → ((zTotal G r + costs.sum : ℕ) : ℝ) ≤
      (9 + (priceConstant gateBatchTime : ℝ)) * ((n : ℝ)^(1600720/δ))^(priceDegree gateBatchTime)) := by
  intro δ r a
  obtain ⟨len,eq,bound,steps⟩ := pricing_rate gateBatchTime G ε he q
  exact ⟨len,eq,bound,_,gate_batch_machine G r,steps⟩

#print axioms gateFlag
#print axioms gateFlagProgram
#print axioms gateContext
#print axioms gate_flag
#print axioms buildRemain
#print axioms buildRemainProgram
#print axioms build_remain
#print axioms remainProgram
#print axioms remain_child
#print axioms gateMaskRow
#print axioms gateMaskCell
#print axioms gateMaskCellProgram
#print axioms gate_mask_cell
#print axioms gateRows
#print axioms gateRowsRun
#print axioms gateRowsProgram
#print axioms gate_rows_run
#print axioms gate_rows
#print axioms gateFill
#print axioms gateValid
#print axioms gate_suffix
#print axioms gate_full_node
#print axioms gate_full_tree
#print axioms gate_full_dispatch
#print axioms gate_full_run
#print axioms gateInsert
#print axioms gateInsertProgram
#print axioms gate_insert
#print axioms gate_length
#print axioms gateBatchProgram
#print axioms gateBatchTime
#print axioms gateBatchMachine
#print axioms gate_batch_output
#print axioms gateBatchCost
#print axioms gate_batch_machine
#print axioms gate_batch_machine_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
