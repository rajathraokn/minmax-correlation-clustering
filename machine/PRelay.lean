import PExact
import CorrelationClustering.AstraDeviceRelayRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 250000

theorem relay_extract : ∀ x : Tape, (UnitBox.wireSplit x).1 = extractPrefix x
  | [] => rfl
  | [true] => rfl
  | false::_ => rfl
  | true::b::xs => congrArg (List.cons b) (relay_extract xs)

noncomputable def relayProgram : PolyComputes relayTape := by
  have p := (reverse_computes.comp extractPrefix_computes).pair
    (extractPrefix_computes.pair (const_computes []))
  have eq : relayTape = fun x =>
      pairBits (extractPrefix x.reverse,pairBits (extractPrefix x,[])) := by
    funext x
    rw [relayTape,relay_extract,relay_extract]
    rfl
  rw [eq]
  exact p

noncomputable def relayMachine (r : ℕ) :=
  Composition.program relayProgram.program (exactMachine r)

noncomputable def relayTime := relayProgram.time + exactBuildProgram.time

theorem relay_machine (G : SignedGraph (Fin n)) (r : ℕ) (hr : 0 < r) (hn : 2 ≤ n)
    (out : Tape)
    (run : RootResult ((relayTrials G r).map SparseTrial.key) (relaySuffix n) out) :
    Nonempty (Turing.TM2OutputsInTime (relayMachine r).machine out
      (some (twigIds (barkVec (indexedRun G r).1)))
      (handoffCost relayTime (handoffPrefixTime + clockTime) n r)) := by
  obtain ⟨le,w,ok,eq⟩ := relay_cap G r hn out (((relay_graph G r).2 out).mp run)
  have step := relayProgram.outputs out
  rw [eq] at step
  have head : Turing.TM2OutputsInTime relayProgram.program.machine out (some (handoffInput n w))
      (relayProgram.time.eval (clockCap n r)) :=
    ⟨step.toEvalsTo,step.steps_le_m.trans (polynomial_monotone relayProgram.time le)⟩
  obtain ⟨last⟩ := exact_machine G r hr hn w ok
  rw [relayTime,← relay_cost]
  exact ⟨Composition.outputs relayProgram.program (exactMachine r) head last⟩

theorem relay_machine_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    let T := relayTime + (handoffPrefixTime + clockTime)
    FrontOK (frontGraph G.pos G.neg) (relayTrials G r) ∧
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ∀ out,
      RootResult ((relayTrials G r).map SparseTrial.key) (relaySuffix n) out →
      ∃ t ≤ ((clockStages r+3)*T.eval 678) * n^(800360*⌈1/δ⌉₊*(14*T.natDegree)),
      Nonempty (Turing.TM2OutputsInTime (relayMachine r).machine
        out (some (twigIds (barkVec (vectorLabels a.1)))) t)) := by
  intro δ r a T
  have hd : 0 < δ := lt_min he (by norm_num)
  have hr : 0 < r := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨len,eq,approx,_⟩ := clock_rate clockTime G ε he q
  refine ⟨(relay_graph G r).1,len,eq,approx,fun hn out run =>
    ⟨_,handoff_rate relayTime (handoffPrefixTime + clockTime) n δ hd hn,?_⟩⟩
  rw [show vectorLabels a.1 = (indexedRun G r).1 from eq]
  exact relay_machine G r hr hn out run

/-- The remaining machine obligation is stated on the same pin with an explicit output relation. -/
def RelayFront (lp : BitMachine.Program) (S : Polynomial ℕ) (G : SignedGraph (Fin n)) (r : ℕ)
    (input : Tape) :=
  ∃ out, RootResult ((relayTrials G r).map SparseTrial.key) (relaySuffix n) out ∧
    Nonempty (Turing.TM2OutputsInTime lp.machine input (some out) (S.eval (clockCap n r)))

theorem relay_compose (lp : BitMachine.Program) (S : Polynomial ℕ) (G : SignedGraph (Fin n))
    (r : ℕ) (hr : 0 < r) (hn : 2 ≤ n) (input : Tape) (front : RelayFront lp S G r input) :
    Nonempty (Turing.TM2OutputsInTime (Composition.program lp (relayMachine r)).machine input
      (some (twigIds (barkVec (indexedRun G r).1)))
      (handoffCost (S + relayTime) (handoffPrefixTime + clockTime) n r)) := by
  obtain ⟨out,h,⟨first⟩⟩ := front
  obtain ⟨last⟩ := relay_machine G r hr hn out h
  rw [← relay_cost]
  exact ⟨Composition.outputs lp (relayMachine r) first last⟩

theorem relay_pipeline (lp : ℕ → BitMachine.Program) (S : Polynomial ℕ)
    (input : ∀ {m : ℕ}, SignedGraph (Fin m) → Tape)
    (front : ∀ {m : ℕ} (H : SignedGraph (Fin m)) (r : ℕ), 2 ≤ m → 0 < r →
      RelayFront (lp r) S H r (input H))
    (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    let T := (S + relayTime) + (handoffPrefixTime + clockTime)
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ∃ t ≤ ((clockStages r+3)*T.eval 678) * n^(800360*⌈1/δ⌉₊*(14*T.natDegree)),
      Nonempty (Turing.TM2OutputsInTime (Composition.program (lp r) (relayMachine r)).machine
        (input G) (some (twigIds (barkVec (vectorLabels a.1)))) t)) := by
  intro δ r a T
  have hd : 0 < δ := lt_min he (by norm_num)
  have hr : 0 < r := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨len,eq,approx,_⟩ := clock_rate clockTime G ε he q
  refine ⟨len,eq,approx,fun hn =>
    ⟨_,handoff_rate (S + relayTime) (handoffPrefixTime + clockTime) n δ hd hn,?_⟩⟩
  rw [show vectorLabels a.1 = (indexedRun G r).1 from eq]
  exact relay_compose (lp r) S G r hr hn (input G) (front G r hn hr)

#print axioms relay_extract
#print axioms relayProgram
#print axioms relayMachine
#print axioms relayTime
#print axioms relay_machine
#print axioms relay_machine_rate
#print axioms RelayFront
#print axioms relay_compose
#print axioms relay_pipeline
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
