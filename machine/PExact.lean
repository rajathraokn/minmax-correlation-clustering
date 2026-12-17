import PHandoff
import CorrelationClustering.AstraDeviceExactRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 250000

def exactAddress (x : Tape) :=
  let v := extractPrefix x
  vineCell (pairBits (pairBits (extractPrefix v,[]),pairBits (discardPrefix v,discardPrefix x)))

noncomputable def exactAddressProgram : PolyComputes exactAddress := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have p := (((a.comp a).pair (const_computes [])).pair ((a.comp b).pair b)).comp vineCellProgram
  simpa only [exactAddress,Function.comp_def] using p

theorem exact_address (n i : ℕ) :
    WordList.mapWith exactAddress (pairBits (pairBits (n.bits,i.bits),addrWords (List.range n))) =
      addrWords ((List.range n).map (rootSlot n i)) := by
  simp only [addrWords,WordList.mapWith_encode,List.map_map,Function.comp_def,
    exactAddress,vineCell,extractPrefix_pairBits,discardPrefix_pairBits,value_bits,
    ← Nat.zero_bits,frondIndex,zero_mul,zero_add,squareIndex,rootSlot]

noncomputable def exactEntry (x : Tape) :=
  let d := extractPrefix x
  let i := discardPrefix x
  let js := extractPrefix d
  let keys := WordList.mapWith exactAddress (pairBits (pairBits (WordList.lengthBits js,i),js))
  let row := WordList.mapWith distCell (pairBits (discardPrefix d,keys))
  pairBits (row,true::i)

noncomputable def exactEntryProgram : PolyComputes exactEntry := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have js := a.comp a
  have k := (((js.comp WordList.lengthBits_computes).pair b).pair js).comp
    (WordList.mapWith_computes exactAddressProgram)
  have row := ((a.comp b).pair k).comp (WordList.mapWith_computes distCellProgram)
  have p := row.pair (b.comp (prefix_computes true))
  unfold exactEntry
  dsimp only [Function.comp_def] at p ⊢
  exact p

theorem exact_entry (n i : ℕ) (xs : List ℚ) :
    exactEntry (pairBits (pairBits (addrWords (List.range n),RationalArray.encode (0::1::xs)),i.bits)) =
      pairBits (exactRow n i xs,true::i.bits) := by
  have len : WordList.lengthBits (addrWords (List.range n)) = n.bits := by
    rw [addrWords,WordList.lengthBits_encode,List.length_map,List.length_range]
  simp only [exactEntry,extractPrefix_pairBits,discardPrefix_pairBits,len,exact_address,
    dist_cells,exactRow,petal_wire]

def exactEntries (rows : List (Tape × Tape)) := WordList.encode (rows.map pairBits)

noncomputable def exactRows (x : Tape) :=
  let ids := WordList.Indices.run (extractPrefix x)
  let d := pairBits (ids,vineBuffer (discardPrefix x))
  WordList.mapWith exactEntry (pairBits (d,ids))

noncomputable def exactRowsProgram : PolyComputes exactRows := by
  have ids := extractPrefix_computes.comp WordList.Indices.run_computes
  have d := ids.pair (discardPrefix_computes.comp vineBufferProgram)
  have p := (d.pair ids).comp (WordList.mapWith_computes exactEntryProgram)
  unfold exactRows
  dsimp only [Function.comp_def] at p ⊢
  exact p

theorem exact_rows (n : ℕ) (xs : List ℚ) :
    exactRows (pairBits (stateTicks n,UnitBox.wireRow xs)) = exactEntries (exactTable n xs) := by
  have ids : WordList.Indices.run (stateTicks n) = addrWords (List.range n) := by
    rw [stateTicks,pulse_words,WordList.Indices.run_encode,List.length_replicate,addrWords]
  rw [exactRows,extractPrefix_pairBits,discardPrefix_pairBits,ids,petal_wire,vine_buffer]
  have h (d : Tape) : WordList.mapWith exactEntry (pairBits (d,addrWords (List.range n))) =
      WordList.encode ((List.range n).map fun i => exactEntry (pairBits (d,i.bits))) := by
    rw [addrWords,WordList.mapWith_encode,List.map_map]
    rfl
  simp only [h,exact_entry,exactEntries,exactTable,List.map_map,Function.comp_def]

theorem exact_key (p : Tape × Tape) : extractPrefix (pairBits p) = p.1 := by
  cases p
  exact extractPrefix_pairBits _ _

theorem exact_fetch (rows : List (Tape × Tape)) (key : Tape) :
    twigFetch (pairBits (key,exactEntries rows)) = exactMatch rows key := by
  simp only [twigFetch,exactEntries,WordList.Find.run_encode,List.find?_map,Function.comp_def,
    twigKey,extractPrefix_pairBits,discardPrefix_pairBits,cull_equal,exactMatch,exact_key]
  cases rows.find? (fun p => decide (key = p.1)) with
  | none => rfl
  | some p =>
    obtain ⟨k,v⟩ := p
    simp only [Option.map_some,WordList.Find.optionEncode,List.tail_cons,discardPrefix_pairBits,
      Option.getD_some]

noncomputable def exactRead (x : Tape) :=
  twigFetch (pairBits (extractPrefix (discardPrefix x),extractPrefix x))

noncomputable def exactReadProgram : PolyComputes exactRead :=
  ((discardPrefix_computes.comp extractPrefix_computes).pair extractPrefix_computes).comp
    twigFetchProgram

noncomputable def exactScan (x : Tape) :=
  let rows := exactRows x
  WordList.mapWith exactRead (pairBits (rows,rows))

noncomputable def exactScanProgram : PolyComputes exactScan := by
  have p := (exactRowsProgram.pair exactRowsProgram).comp (WordList.mapWith_computes exactReadProgram)
  unfold exactScan
  dsimp only [Function.comp_def] at p ⊢
  exact p

theorem exact_scan (n : ℕ) (xs : List ℚ) :
    exactScan (pairBits (stateTicks n,UnitBox.wireRow xs)) = exactIds n xs := by
  let rows := exactTable n xs
  have scan (d : Tape) : WordList.mapWith exactRead (pairBits (d,exactEntries rows)) =
      WordList.encode (rows.map fun p => twigFetch (pairBits (p.1,d))) := by
    simp only [exactEntries,WordList.mapWith_encode,List.map_map,Function.comp_def,
      exactRead,extractPrefix_pairBits,discardPrefix_pairBits,exact_key]
  rw [exactScan,exact_rows,scan]
  simp only [exact_fetch,exactIds,pulse_words,rows]

noncomputable def exactBuild (x : Tape) :=
  let v := extractPrefix (discardPrefix x)
  let word := extractPrefix (discardPrefix (discardPrefix x))
  let r := [true,false] ++ extractPrefix x
  let ticks := WordList.repeatWords (pairBits (v,[]))
  let ids := if word = [] then pulseLeaf ticks
    else exactScan (pairBits (ticks,(discardPrefix word).tail))
  if extractPrefix word = [] then pairBits (v,pairBits (r,pairBits ([true,true,true] ++ ids,[])))
  else handoffBuild x

noncomputable def exactBuildProgram : PolyComputes exactBuild := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have v := b.comp a
  have word := (b.comp b).comp a
  have r := (const_computes [true,false]).append a
  have ticks := (v.pair (const_computes [])).comp WordList.repeatWords_computes
  have scan := (ticks.pair ((word.comp b).comp WordOperations.tail_computes)).comp exactScanProgram
  have ids := pulseEmpty word (ticks.comp pulseLeafProgram) scan
  have halt := (const_computes [true,true,true]).append ids
  have done := v.pair (r.pair (halt.pair (const_computes [])))
  have p := pulseEmpty (word.comp a) done handoffBuildProgram
  unfold exactBuild
  dsimp only [Function.comp_def] at p ⊢
  exact p

theorem exact_build (G : SignedGraph (Fin n)) (s : ℕ) (hn : 2 ≤ n) (out : Tape)
    (run : WireResult (graphKeys (List.finRange n) G.pos G.neg (s+1) n) [] out) :
    exactBuild (handoffStage s n out) = clockInput G (s+1) := by
  have pair (u v : Tape) : UnitBox.wirePair u v = pairBits (u,v) := rfl
  have up : [true,false] ++ trialList s = stateTicks (s+1) := by
    rw [trialList,stateTicks,pulse_words,List.replicate_succ]
    rfl
  have ticks : WordList.repeatWords (pairBits (clockBase n,[])) = stateTicks n := by
    rw [WordList.repeatWords_pair,clockBase,List.length_replicate,stateTicks,pulse_words]
  by_cases pos : (UnitBox.wireSplit (UnitBox.wireSplit out).1).1 ≠ []
  · have ne : extractPrefix (extractPrefix (discardPrefix (discardPrefix (handoffStage s n out)))) ≠ [] := by
      rcases handoff_reply G (s+1) [] out run with ⟨rfl,_⟩ | ⟨a,x,rfl,_,_,_,_⟩
      · rw [UnitBox.wire_split] at pos
        exact (pos rfl).elim
      simp only [pointWord,UnitBox.wire_split] at pos
      simpa only [handoffStage,handoffInput,pointWord,pair,discardPrefix_pairBits,
        extractPrefix_pairBits] using pos
    unfold exactBuild
    dsimp only
    rw [if_neg ne]
    exact handoff_build G s hn out run pos
  push_neg at pos
  rcases handoff_reply G (s+1) [] out run with ⟨rfl,h⟩ | ⟨a,x,rfl,h,_,v,_⟩
  · have stop : barkInitial G (s+1) = .halt (barkVec (n := n) id) := by
      rw [handoff_start,h]
      rfl
    rw [handoff_stop G _ _ stop]
    have empty : extractPrefix [] = [] := rfl
    simp only [exactBuild,handoffStage,handoffInput,handoffStop,handoffFrame,pair,
      extractPrefix_pairBits,discardPrefix_pairBits,empty,if_true,ticks,pulse_leaf,up]
    rfl
  · simp only [pointWord,UnitBox.wire_split] at pos
    have hz : a.B = 0 := by
      have eq := congrArg value pos
      rw [value_bits] at eq
      exact eq
    have ne : pairBits (a.B.bits,true::UnitBox.wireRow (List.ofFn x)) ≠ [] := by
      intro bad
      have e := congrArg discardPrefix bad
      rw [discardPrefix_pairBits] at e
      contradiction
    rw [exact_halt G (s+1) (by omega) a h hz x v]
    simp only [exactBuild,handoffStage,handoffInput,handoffFrame,pointWord,pair,
      extractPrefix_pairBits,discardPrefix_pairBits,ne,if_false,List.tail_cons,ticks,up,exact_scan]
    rw [if_pos pos]
    rfl

theorem exact_stage (G : SignedGraph (Fin n)) (s : ℕ) (hn : 2 ≤ n) (out : Tape)
    (run : WireResult (graphKeys (List.finRange n) G.pos G.neg (s+1) n) [] out)
    (i : ℕ) (hi : i ≤ s) : (handoffStage i n out).length ≤ clockCap n (s+1) := by
  have cap := exact_cap G (s+1) hn out run i (by omega)
  change (UnitBox.wirePair (trialList i) (handoffInput n out)).length ≤ _
  rw [state_pair,trial_size]
  omega

theorem exact_prefix (G : SignedGraph (Fin n)) (s : ℕ) (hn : 2 ≤ n) (out : Tape)
    (run : WireResult (graphKeys (List.finRange n) G.pos G.neg (s+1) n) [] out)
    (i : ℕ) (hi : i ≤ s) :
    Nonempty (Turing.TM2OutputsInTime (handoffPrefix i).machine (handoffInput n out)
      (some (handoffStage i n out)) ((i+1)*handoffPrefixTime.eval (clockCap n (s+1)))) := by
  let m := clockCap n (s+1)
  have lift (bs v : Tape) (len : v.length ≤ m)
      (le : (handoffPush bs).time.eval m ≤ handoffPrefixTime.eval m) :
      Turing.TM2OutputsInTime (handoffPush bs).program.machine v (some (bs ++ v))
        (handoffPrefixTime.eval m) :=
    let h := (handoffPush bs).outputs v
    ⟨h.toEvalsTo,h.steps_le_m.trans ((polynomial_monotone _ len).trans le)⟩
  induction i with
  | zero =>
    rw [handoffPrefix,Nat.zero_add,one_mul]
    exact ⟨lift [false] _ (by
      have cap := exact_cap G (s+1) hn out run 0 (Nat.zero_le _)
      unfold m
      omega)
      (by rw [handoffPrefixTime,Polynomial.eval_add]; exact Nat.le_add_right _ _)⟩
  | succ i ih =>
    obtain ⟨first⟩ := ih (by omega)
    have next := lift [true,true,true,false] _ (exact_stage G s hn out run i (by omega))
      (by rw [handoffPrefixTime,Polynomial.eval_add]; exact Nat.le_add_left _ _)
    rw [handoffPrefix,handoff_stage,Nat.succ_mul (i+1),Nat.add_comm ((i+1)*_)]
    exact ⟨Composition.outputs (handoffPrefix i) (handoffPush [true,true,true,false]).program first next⟩

noncomputable def exactMachine (r : ℕ) :=
  Composition.program (handoffPrefix (r-1))
    (Composition.program exactBuildProgram.program (clockMachine r))

theorem exact_charge (n r : ℕ) :
    (clockCost clockTime n r + exactBuildProgram.time.eval (clockCap n r)) +
      r*handoffPrefixTime.eval (clockCap n r) ≤
      handoffCost exactBuildProgram.time (handoffPrefixTime + clockTime) n r := by
  rw [handoffCost,clockCost,clockCost,Polynomial.eval_add,Nat.mul_add]
  have h := Nat.mul_le_mul_right (handoffPrefixTime.eval (clockCap n r))
    (show r ≤ clockStages r + 2 by unfold clockStages; omega)
  omega

theorem exact_machine (G : SignedGraph (Fin n)) (r : ℕ) (hr : 0 < r) (hn : 2 ≤ n)
    (out : Tape) (run : WireResult (graphKeys (List.finRange n) G.pos G.neg r n) [] out) :
    Nonempty (Turing.TM2OutputsInTime (exactMachine r).machine (handoffInput n out)
      (some (twigIds (barkVec (indexedRun G r).1)))
      (handoffCost exactBuildProgram.time (handoffPrefixTime + clockTime) n r)) := by
  cases r with
  | zero => omega
  | succ s =>
    obtain ⟨first⟩ := exact_prefix G s hn out run s le_rfl
    have step := exactBuildProgram.outputs (handoffStage s n out)
    have eq : exactBuild (handoffStage s n out) = clockInput G (s+1) :=
      exact_build G s hn out run
    rw [eq] at step
    have cap := exact_stage G s hn out run s le_rfl
    have mid : Turing.TM2OutputsInTime exactBuildProgram.program.machine (handoffStage s n out)
        (some (clockInput G (s+1))) (exactBuildProgram.time.eval (clockCap n (s+1))) :=
      ⟨step.toEvalsTo,step.steps_le_m.trans (polynomial_monotone exactBuildProgram.time cap)⟩
    obtain ⟨last⟩ := clock_machine G (s+1) hn
    have part := Composition.outputs exactBuildProgram.program (clockMachine (s+1)) mid last
    have full := Composition.outputs (handoffPrefix s)
      (Composition.program exactBuildProgram.program (clockMachine (s+1))) first part
    rw [exactMachine,Nat.add_sub_cancel]
    exact ⟨⟨full.toEvalsTo,full.steps_le_m.trans (exact_charge n (s+1))⟩⟩

theorem exact_machine_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    let T := exactBuildProgram.time + (handoffPrefixTime + clockTime)
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ∀ out, WireResult (graphKeys (List.finRange n) G.pos G.neg r n) [] out →
      ∃ t ≤ ((clockStages r+3)*T.eval 678) * n^(800360*⌈1/δ⌉₊*(14*T.natDegree)),
      Nonempty (Turing.TM2OutputsInTime (exactMachine r).machine
        (handoffInput n out) (some (twigIds (barkVec (vectorLabels a.1)))) t)) := by
  intro δ r a T
  have hd : 0 < δ := lt_min he (by norm_num)
  have hr : 0 < r := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨len,eq,approx,_⟩ := clock_rate clockTime G ε he q
  refine ⟨len,eq,approx,fun hn out run =>
    ⟨_,handoff_rate exactBuildProgram.time (handoffPrefixTime + clockTime) n δ hd hn,?_⟩⟩
  rw [show vectorLabels a.1 = (indexedRun G r).1 from eq]
  exact exact_machine G r hr hn out run

#print axioms exactAddress
#print axioms exactAddressProgram
#print axioms exact_address
#print axioms exactEntry
#print axioms exactEntryProgram
#print axioms exact_entry
#print axioms exactEntries
#print axioms exactRows
#print axioms exactRowsProgram
#print axioms exact_rows
#print axioms exact_key
#print axioms exact_fetch
#print axioms exactRead
#print axioms exactReadProgram
#print axioms exactScan
#print axioms exactScanProgram
#print axioms exact_scan
#print axioms exactBuild
#print axioms exactBuildProgram
#print axioms exact_build
#print axioms exact_stage
#print axioms exact_prefix
#print axioms exactMachine
#print axioms exact_charge
#print axioms exact_machine
#print axioms exact_machine_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
