import PBloom
import CorrelationClustering.AstraDeviceCanopyRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst


attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 9000000

/-- Each selected node is supplied with its current query values. The fee
function is used only in the specification and is absent from the tape. -/
def CanopyRun (n r : ℕ) (a : NodeTask) (bill : ℕ) : Prop :=
  ∃ (x : Fin (boxCols (List.finRange n) r).length → ℚ),
    ∃ fee S B K Z ticks, a = nodeTask (slotQuery r x fee) S B r K Z ∧
      B ≤ n ∧ K ≤ n+Z ∧ CanopyPoint n r x ∧
      let input := bloomInput (packedMask S) K Z (UnitBox.wirePair (UnitBox.pointWord B x) [])
      input.length + ticks ≤ bill ∧
        Nonempty (Turing.TM2OutputsInTime (preparedMachine bloomProgram) input (some a.y) ticks)

noncomputable def canopyPoly := bloomProgram.time + Polynomial.X

theorem canopy_machine (G : SignedGraph (Fin n)) (r : ℕ) (hr : 0 < r)
    (a : NodeTask) (ha : a ∈ runTasks G r) :
    CanopyRun n r a (canopyPrice canopyPoly n r a) := by
  obtain ⟨len,q,i,hi,run⟩ := ((forest_run G r).2 a ha).1
  obtain ⟨x,fee,S,B,K,Z,e,hb,hk,ok⟩ := canopy_supply G r a ha
  let out := UnitBox.wirePair (UnitBox.pointWord B x) []
  let input := bloomInput (packedMask S) K Z out
  have eq : bloomRun input = nodeWord a := by
    rw [e]
    exact bloom_node r x fee hr S B K Z hb []
  have size : input.length ≤ canopyRoom n r a := by
    rw [e] at len ⊢
    unfold input
    rw [bloom_size]
    exact canopy_budget r x fee S B K Z hb ok len
  rw [← eq] at run
  let ticks := 93217639*a.D + bloomProgram.time.eval (canopyRoom n r a)
  refine ⟨x,fee,S,B,K,Z,ticks,e,hb,hk,ok,?_,after_word bloomProgram run hi size⟩
  change input.length + ticks ≤ _
  rw [canopyPrice,canopyPoly,Polynomial.eval_add,Polynomial.eval_X]
  unfold ticks
  omega

theorem canopy_machine_rate (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    ∃ costs : List ℕ, List.Forall₂ (CanopyRun n r) (runTasks G r) costs ∧
    (2 ≤ n → ((zTotal G r + costs.sum : ℕ) : ℝ) ≤
      (9 + (canopyConstant canopyPoly : ℝ)) *
        ((n : ℝ)^(1600720/δ))^(priceDegree canopyPoly)) := by
  intro δ r a
  obtain ⟨len,eq,bound,steps⟩ := canopy_rate canopyPoly G ε he q
  refine ⟨len,eq,bound,(runTasks G r).map (canopyPrice canopyPoly n r),?_,steps⟩
  have hr : 0 < r := Nat.ceil_pos.mpr (div_pos (by norm_num) (lt_min he zero_lt_one))
  have aux (ts : List NodeTask) (h : ∀ t ∈ ts, t ∈ runTasks G r) :
      List.Forall₂ (CanopyRun n r) ts (ts.map (canopyPrice canopyPoly n r)) := by
    induction ts with
    | nil => exact .nil
    | cons t ts ih =>
      exact .cons (canopy_machine G r hr t (h _ List.mem_cons_self))
        (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
  exact aux _ (fun _ h => h)


#print axioms CanopyRun
#print axioms canopyPoly
#print axioms canopy_machine
#print axioms canopy_machine_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
