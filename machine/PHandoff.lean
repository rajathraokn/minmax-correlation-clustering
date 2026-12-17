import PClock
import CorrelationClustering.AstraDeviceHandoffRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 250000

def handoffBelow (x : Tape) :=
  decide (value (discardPrefix x)+1 ≤ value (extractPrefix x))

noncomputable def handoffBelowProgram : PolyComputes (fun x => [handoffBelow x]) := by
  have j := NatOps.add discardPrefix_computes (const_computes (1:ℕ).bits)
  simpa only [handoffBelow,value_bits] using NatOps.le j extractPrefix_computes

noncomputable def handoffTake (x : Tape) :=
  let ids := WordList.Indices.run (discardPrefix x)
  let sub := WordList.filterWith handoffBelow (pairBits (extractPrefix x,ids))
  WordList.mapWith (fun _ => []) (pairBits ([],sub))

noncomputable def handoffTakeProgram : PolyComputes handoffTake := by
  have ids := discardPrefix_computes.comp WordList.Indices.run_computes
  have sub := (extractPrefix_computes.pair ids).comp (WordList.filterWith_computes handoffBelowProgram)
  have f := ((const_computes []).pair sub).comp (WordList.mapWith_computes (const_computes []))
  unfold handoffTake
  dsimp only [Function.comp_def] at f ⊢
  exact f

theorem handoff_take (d m : ℕ) (h : d ≤ m) :
    handoffTake (pairBits (d.bits,trialList m)) = trialList d := by
  simp only [handoffTake,trialList,extractPrefix_pairBits,discardPrefix_pairBits,
    WordList.Indices.run_encode,List.length_replicate,WordList.filterWith_encode,
    WordList.mapWith_encode,List.map_const',List.filter_map,List.length_map,Function.comp_def,
    handoffBelow,value_bits,handoff_range,min_eq_left h]

noncomputable def handoffPower (x : Tape) :=
  let r := value (WordList.lengthBits (extractPrefix x))
  let v := discardPrefix x
  let k := stemBits (UnaryResources.lengthBits v)
  let e := (k.length-1)/(r+2)+1
  let ticks := handoffTake (pairBits (e.bits,WordList.repeatWords (pairBits (k,[]))))
  crownPower (pairBits ((2:ℕ).bits,ticks))

noncomputable def handoffPowerProgram : PolyComputes handoffPower := by
  have k := (discardPrefix_computes.comp UnaryResources.lengthBits_computes).comp stemBitsProgram
  have one := const_computes (1:ℕ).bits
  have num := NatOps.sub (k.comp UnaryResources.lengthBits_computes) one
  have d := NatOps.add (extractPrefix_computes.comp WordList.lengthBits_computes) (const_computes (2:ℕ).bits)
  have e := NatOps.add (NatOps.div num d) one
  have m := (k.pair (const_computes [])).comp WordList.repeatWords_computes
  have ticks := (e.pair m).comp handoffTakeProgram
  have p := ((const_computes (2:ℕ).bits).pair ticks).comp crownPowerProgram
  unfold handoffPower
  simp only [Function.comp_def,UnaryResources.lengthBits_eq,value_bits] at p ⊢
  exact p

theorem handoff_power (n r : ℕ) (hn : 0 < n) :
    handoffPower (pairBits (trialList r,clockBase n)) = (rootA n r).bits := by
  have len : (clockBase n).length = n := List.length_replicate
  have e : WordList.lengthBits (trialList r) = r.bits := by
    rw [trialList,WordList.lengthBits_encode,List.length_replicate]
  simp only [handoffPower,extractPrefix_pairBits,discardPrefix_pairBits,e,value_bits,UnaryResources.lengthBits_eq,len,stem_rounds,WordList.repeatWords_pair]
  change crownPower (pairBits ((2:ℕ).bits,handoffTake
    (pairBits ((handoffExponent n r).bits,trialList (rounds n))))) = _
  rw [handoff_take _ _ (handoff_scale n r hn).1,crown_pow,(handoff_scale n r hn).2.1]

noncomputable def handoffScale (x : Tape) :=
  let v := discardPrefix x
  let a := value (handoffPower x)
  handoffTake (pairBits ((a*a).bits,RepeatedAppend.copies v.length (trialList 4)))

noncomputable def handoffScaleProgram : PolyComputes handoffScale := by
  have a := handoffPowerProgram
  have cap := UnaryResources.copy_computes discardPrefix_computes (const_computes (trialList 4))
  have f := ((NatOps.mul a a).pair cap).comp handoffTakeProgram
  unfold handoffScale
  dsimp only [Function.comp_def,id_eq] at f ⊢
  exact f

theorem handoff_scale_tape (n r : ℕ) (hn : 0 < n) :
    handoffScale (pairBits (trialList r,clockBase n)) = stateTicks ((rootA n r)^2) := by
  have len : (clockBase n).length = n := List.length_replicate
  rw [handoffScale,handoff_power n r hn,value_bits,discardPrefix_pairBits,len,stem_copy,Nat.mul_comm n,
    ← pow_two,handoff_take _ _ (handoff_scale n r hn).2.2]
  exact (pulse_words _).symm

noncomputable def handoffBuild (x : Tape) :=
  let t := extractPrefix x
  let r := [true,false] ++ t
  let v := extractPrefix (discardPrefix x)
  let word := extractPrefix (discardPrefix (discardPrefix x))
  let flags := WordList.repeatWords (pairBits (v,[true]))
  let scale := handoffScale (pairBits (r,v))
  let args := pairBits (pairBits (extractPrefix word,t),
    pairBits (pairBits ((1:ℕ).bits,scale),pairBits (flags,(discardPrefix word).tail)))
  pairBits (v,pairBits (r,pairBits ([false,true] ++ args,[])))

noncomputable def handoffBuildProgram : PolyComputes handoffBuild := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have r := (const_computes [true,false]).append a
  have v := b.comp a
  have word := (b.comp b).comp a
  have flags := (v.pair (const_computes [true])).comp WordList.repeatWords_computes
  have scale := (r.pair v).comp handoffScaleProgram
  have p := (word.comp a).pair a
  have z := (const_computes (1:ℕ).bits).pair scale
  have data := flags.pair ((word.comp b).comp WordOperations.tail_computes)
  have args := p.pair (z.pair data)
  have head := (const_computes [false,true]).append args
  have f := v.pair (r.pair (head.pair (const_computes [])))
  unfold handoffBuild
  dsimp only [Function.comp_def] at f ⊢
  exact f

theorem handoff_build (G : SignedGraph (Fin n)) (s : ℕ) (hn : 2 ≤ n) (out : Tape)
    (run : WireResult (graphKeys (List.finRange n) G.pos G.neg (s+1) n) [] out)
    (pos : (UnitBox.wireSplit (UnitBox.wireSplit out).1).1 ≠ []) :
    handoffBuild (pairBits (trialList s,handoffInput n out)) = clockInput G (s+1) := by
  rcases handoff_reply G (s+1) [] out run with ⟨rfl,_⟩ | ⟨a,x,rfl,h,_,_,chart⟩
  · rw [UnitBox.wire_split] at pos
    exact (pos rfl).elim
  have hb : a.B ≠ 0 := by
    intro hz
    simp only [pointWord,UnitBox.wire_split,hz] at pos
    exact pos (by simp)
  have pair (u v : Tape) : UnitBox.wirePair u v = pairBits (u,v) := rfl
  have flags : WordList.repeatWords (pairBits (clockBase n,[true])) = stateFlags (clockBase n) := by
    simp only [WordList.repeatWords_pair,clockBase,List.length_replicate,stateFlags,pulse_words,
      List.map_replicate]
  have up : [true,false] ++ trialList s = trialList (s+1) := by
    rw [trialList,trialList,List.replicate_succ]
    rfl
  have ticks (k : ℕ) : stateTicks k = trialList k := pulse_words _
  rw [handoff_positive G s (by omega) a h hb,chart]
  simp only [handoffInput,pointWord,pair,handoffBuild,extractPrefix_pairBits,
    discardPrefix_pairBits,List.tail_cons,up,flags,handoff_scale_tape n _ (by omega),
    handoffCall,handoffFrame,ticks]
  rfl

def handoffStage (i n : ℕ) (out : Tape) := pairBits (trialList i,handoffInput n out)

theorem handoff_stage (i n : ℕ) (out : Tape) :
    handoffStage (i+1) n out = [true,true,true,false] ++ handoffStage i n out := by
  rw [handoffStage,trialList,List.replicate_succ]
  rfl

theorem handoff_stage_cap (G : SignedGraph (Fin n)) (s : ℕ) (hn : 2 ≤ n) (out : Tape)
    (run : WireResult (graphKeys (List.finRange n) G.pos G.neg (s+1) n) [] out)
    (pos : (UnitBox.wireSplit (UnitBox.wireSplit out).1).1 ≠ []) (i : ℕ) (hi : i ≤ s) :
    (handoffStage i n out).length ≤ clockCap n (s+1) := by
  rcases handoff_reply G (s+1) [] out run with ⟨rfl,_⟩ | ⟨a,x,rfl,h,_,_,chart⟩
  · rw [UnitBox.wire_split] at pos
    exact (pos rfl).elim
  have hb : a.B ≠ 0 := by
    intro hz
    simp only [pointWord,UnitBox.wire_split,hz] at pos
    exact pos (by simp)
  have cap := (clock_cap G (s+1) hn).1
  rw [handoff_positive G s (by omega) a h hb,chart] at cap
  change (UnitBox.wirePair (trialList i) (handoffInput n _)).length ≤ _
  simp only [handoffCall,handoffFrame,handoffInput,pointWord,state_pair,List.length_cons,
    List.length_nil,trial_size,state_ticks] at cap ⊢
  omega

noncomputable def handoffPush (bs : Tape) : PolyComputes (fun x => bs ++ x) :=
  (const_computes bs).append id_computes

noncomputable def handoffPrefix : ℕ → BitMachine.Program
  | 0 => (handoffPush [false]).program
  | i+1 => Composition.program (handoffPrefix i) (handoffPush [true,true,true,false]).program

noncomputable def handoffPrefixTime :=
  (handoffPush [false]).time + (handoffPush [true,true,true,false]).time

theorem handoff_prefix (G : SignedGraph (Fin n)) (s : ℕ) (hn : 2 ≤ n) (out : Tape)
    (run : WireResult (graphKeys (List.finRange n) G.pos G.neg (s+1) n) [] out)
    (pos : (UnitBox.wireSplit (UnitBox.wireSplit out).1).1 ≠ []) (i : ℕ) (hi : i ≤ s) :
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
    exact ⟨lift [false] _ (handoff_cap G s hn out run pos)
      (by rw [handoffPrefixTime,Polynomial.eval_add]; exact Nat.le_add_right _ _)⟩
  | succ i ih =>
    obtain ⟨first⟩ := ih (by omega)
    have next := lift [true,true,true,false] _ (handoff_stage_cap G s hn out run pos i (by omega))
      (by rw [handoffPrefixTime,Polynomial.eval_add]; exact Nat.le_add_left _ _)
    rw [handoffPrefix,handoff_stage,Nat.succ_mul (i+1),Nat.add_comm ((i+1)*_)]
    exact ⟨Composition.outputs (handoffPrefix i) (handoffPush [true,true,true,false]).program first next⟩

noncomputable def handoffMachine (r : ℕ) :=
  Composition.program (handoffPrefix (r-1))
    (Composition.program handoffBuildProgram.program (clockMachine r))

theorem handoff_charge (n r : ℕ) :
    (clockCost clockTime n r + handoffBuildProgram.time.eval (clockCap n r)) +
      r*handoffPrefixTime.eval (clockCap n r) ≤
      handoffCost handoffBuildProgram.time (handoffPrefixTime + clockTime) n r := by
  rw [handoffCost,clockCost,clockCost,Polynomial.eval_add,Nat.mul_add]
  have h := Nat.mul_le_mul_right (handoffPrefixTime.eval (clockCap n r))
    (show r ≤ clockStages r + 2 by unfold clockStages; omega)
  omega

theorem handoff_machine (G : SignedGraph (Fin n)) (r : ℕ) (hr : 0 < r) (hn : 2 ≤ n)
    (out : Tape) (run : WireResult (graphKeys (List.finRange n) G.pos G.neg r n) [] out)
    (pos : (UnitBox.wireSplit (UnitBox.wireSplit out).1).1 ≠ []) :
    Nonempty (Turing.TM2OutputsInTime (handoffMachine r).machine (handoffInput n out)
      (some (twigIds (barkVec (indexedRun G r).1)))
      (handoffCost handoffBuildProgram.time (handoffPrefixTime + clockTime) n r)) := by
  cases r with
  | zero => omega
  | succ s =>
    obtain ⟨first⟩ := handoff_prefix G s hn out run pos s le_rfl
    have step := handoffBuildProgram.outputs (handoffStage s n out)
    have eq : handoffBuild (handoffStage s n out) = clockInput G (s+1) :=
      handoff_build G s hn out run pos
    rw [eq] at step
    have cap := handoff_stage_cap G s hn out run pos s le_rfl
    have mid : Turing.TM2OutputsInTime handoffBuildProgram.program.machine (handoffStage s n out)
        (some (clockInput G (s+1))) (handoffBuildProgram.time.eval (clockCap n (s+1))) :=
      ⟨step.toEvalsTo,step.steps_le_m.trans (polynomial_monotone handoffBuildProgram.time cap)⟩
    obtain ⟨last⟩ := clock_machine G (s+1) hn
    have part := Composition.outputs handoffBuildProgram.program (clockMachine (s+1)) mid last
    have full := Composition.outputs (handoffPrefix s)
      (Composition.program handoffBuildProgram.program (clockMachine (s+1))) first part
    rw [handoffMachine,Nat.add_sub_cancel]
    exact ⟨⟨full.toEvalsTo,full.steps_le_m.trans (handoff_charge n (s+1))⟩⟩

theorem handoff_machine_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    let T := handoffBuildProgram.time + (handoffPrefixTime + clockTime)
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ∀ out, WireResult (graphKeys (List.finRange n) G.pos G.neg r n) [] out →
      (UnitBox.wireSplit (UnitBox.wireSplit out).1).1 ≠ [] →
      ∃ t ≤ ((clockStages r+3)*T.eval 678) * n^(800360*⌈1/δ⌉₊*(14*T.natDegree)),
      Nonempty (Turing.TM2OutputsInTime (handoffMachine r).machine
        (handoffInput n out) (some (twigIds (barkVec (vectorLabels a.1)))) t)) := by
  intro δ r a T
  have hd : 0 < δ := lt_min he (by norm_num)
  have hr : 0 < r := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨len,eq,approx,_⟩ := clock_rate clockTime G ε he q
  refine ⟨len,eq,approx,fun hn out run pos =>
    ⟨_,handoff_rate handoffBuildProgram.time (handoffPrefixTime + clockTime) n δ hd hn,?_⟩⟩
  rw [show vectorLabels a.1 = (indexedRun G r).1 from eq]
  exact handoff_machine G r hr hn out run pos

#print axioms handoffBelow
#print axioms handoffBelowProgram
#print axioms handoffTake
#print axioms handoffTakeProgram
#print axioms handoff_take
#print axioms handoffPower
#print axioms handoffPowerProgram
#print axioms handoff_power
#print axioms handoffScale
#print axioms handoffScaleProgram
#print axioms handoff_scale_tape
#print axioms handoffBuild
#print axioms handoffBuildProgram
#print axioms handoff_build
#print axioms handoffStage
#print axioms handoff_stage
#print axioms handoff_stage_cap
#print axioms handoffPush
#print axioms handoffPrefix
#print axioms handoffPrefixTime
#print axioms handoff_prefix
#print axioms handoffMachine
#print axioms handoff_charge
#print axioms handoff_machine
#print axioms handoff_machine_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
