import PState
import CorrelationClustering.AstraDeviceClockRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1500000

def clockInit (x : Tape) :=
  pairBits (extractPrefix x,pairBits (trialList 4,pairBits ([],discardPrefix x)))

noncomputable def clockInitProgram : PolyComputes clockInit :=
  extractPrefix_computes.pair ((const_computes (trialList 4)).pair
    ((const_computes []).pair discardPrefix_computes))

def clockExpand (offset : ℕ) (x : Tape) :=
  let v := extractPrefix x
  let d := discardPrefix x
  let count := (v ++ List.replicate offset true).length
  pairBits (v,pairBits (RepeatedAppend.copies count (extractPrefix d),discardPrefix d))

noncomputable def clockExpandProgram (offset : ℕ) : PolyComputes (clockExpand offset) := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have base := a.append (const_computes (List.replicate offset true))
  have p := a.pair ((UnaryResources.copy_computes base (b.comp a)).pair (b.comp b))
  simpa only [clockExpand,Function.comp_def] using p

noncomputable def clockFinishProgram : PolyComputes (pulseRun ∘ discardPrefix) :=
  discardPrefix_computes.comp pulseProgram

theorem clock_init (G : SignedGraph (Fin n)) (r : ℕ) :
    clockInit (clockInput G r) = clockStage G r 0 := by
  have pair (a b : Tape) : UnitBox.wirePair a b = pairBits (a,b) := rfl
  simp only [clockInit,clockInput,clockStage,pair,extractPrefix_pairBits,discardPrefix_pairBits,
    clockCount,pow_zero,mul_one,stateTicks,pulse_words,trialList]

theorem clock_expand (G : SignedGraph (Fin n)) (r i : ℕ) :
    clockExpand 524288 (clockStage G r i) = clockStage G r (i+1) := by
  have pair (a b : Tape) : UnitBox.wirePair a b = pairBits (a,b) := rfl
  have ticks (k : ℕ) : stateTicks k = trialList k := pulse_words _
  have len : (clockBase n).length = n := List.length_replicate
  simp only [clockStage,clockExpand,pair,extractPrefix_pairBits,discardPrefix_pairBits,
    List.length_append,List.length_replicate,len,ticks,stem_copy,clock_grow]

/-- Stage count is fixed once the approximation parameter is chosen. -/
noncomputable def clockChain : ℕ → BitMachine.Program
  | 0 => clockInitProgram.program
  | i+1 => Composition.program (clockChain i) (clockExpandProgram 524288).program

noncomputable def clockMachine (r : ℕ) :=
  Composition.program (clockChain (clockStages r)) clockFinishProgram.program

noncomputable def clockTime :=
  clockInitProgram.time + (clockExpandProgram 524288).time + clockFinishProgram.time

theorem clock_lift {f : Tape → Tape} (p : PolyComputes f) (x y : Tape)
    (out : f x = y) (m : ℕ) (len : x.length ≤ m)
    (le : p.time.eval m ≤ clockTime.eval m) :
    Nonempty (Turing.TM2OutputsInTime p.program.machine x (some y) (clockTime.eval m)) := by
  subst y
  have h := p.outputs x
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans ((polynomial_monotone p.time len).trans le)⟩⟩

theorem clock_chain (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) (i : ℕ)
    (hi : i ≤ clockStages r) :
    Nonempty (Turing.TM2OutputsInTime (clockChain i).machine (clockInput G r)
      (some (clockStage G r i)) ((i+1)*clockTime.eval (clockCap n r))) := by
  induction i with
  | zero =>
    rw [clockChain,Nat.zero_add,one_mul]
    exact clock_lift clockInitProgram _ _ (clock_init G r) _ (clock_cap G r hn).1 (by
      rw [clockTime,Polynomial.eval_add,Polynomial.eval_add]
      exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  | succ i ih =>
    obtain ⟨prior⟩ := ih (by omega)
    have len := (clock_cap G r hn).2 i (by omega)
    obtain ⟨step⟩ := clock_lift (clockExpandProgram 524288) _ _ (clock_expand G r i) _ len (by
      rw [clockTime,Polynomial.eval_add,Polynomial.eval_add]
      exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    rw [clockChain,Nat.succ_mul (i+1),Nat.add_comm ((i+1)*clockTime.eval (clockCap n r))]
    exact ⟨Composition.outputs (clockChain i) (clockExpandProgram 524288).program prior step⟩

theorem clock_machine (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) :
    Nonempty (Turing.TM2OutputsInTime (clockMachine r).machine (clockInput G r)
      (some (twigIds (barkVec (indexedRun G r).1))) (clockCost clockTime n r)) := by
  obtain ⟨prior⟩ := clock_chain G r hn (clockStages r) le_rfl
  have eq : (pulseRun ∘ discardPrefix) (clockStage G r (clockStages r)) =
      twigIds (barkVec (indexedRun G r).1) := by
    rw [Function.comp_apply,clock_match,show UnitBox.wirePair (clockBase n) (stateClock G r) =
      pairBits (clockBase n,stateClock G r) from rfl,discardPrefix_pairBits,pulse_run G r hn]
  obtain ⟨last⟩ := clock_lift clockFinishProgram _ _ eq _ ((clock_cap G r hn).2 _ le_rfl) (by
    rw [clockTime,Polynomial.eval_add]
    exact Nat.le_add_left _ _)
  rw [clockCost,Nat.succ_mul (clockStages r+1),Nat.add_comm]
  exact ⟨Composition.outputs (clockChain (clockStages r)) clockFinishProgram.program prior last⟩

theorem clock_machine_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ∃ t ≤ ((clockStages r + 2)*clockTime.eval 678) *
        n^(800360*⌈1/δ⌉₊*(14*clockTime.natDegree)),
      Nonempty (Turing.TM2OutputsInTime (clockMachine r).machine
        (clockInput G r) (some (twigIds (barkVec (vectorLabels a.1)))) t)) := by
  intro δ r a
  obtain ⟨len,eq,approx,cap⟩ := clock_rate clockTime G ε he q
  refine ⟨len,eq,approx,fun hn => ⟨_,cap hn,?_⟩⟩
  rw [show vectorLabels a.1 = (indexedRun G r).1 from eq]
  exact clock_machine G r hn

#print axioms clockInit
#print axioms clockInitProgram
#print axioms clockExpand
#print axioms clockExpandProgram
#print axioms clockFinishProgram
#print axioms clock_init
#print axioms clock_expand
#print axioms clockChain
#print axioms clockMachine
#print axioms clockTime
#print axioms clock_lift
#print axioms clock_chain
#print axioms clock_machine
#print axioms clock_machine_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
