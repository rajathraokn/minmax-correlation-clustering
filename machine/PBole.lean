import PKnot
import CorrelationClustering.AstraDeviceBoleRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576

def BoleEvent (r : ℕ) (x : BarkState n) (t : ℕ) : Prop :=
  match boleSlot x with
  | none => t = 0
  | some (f,ys,v) =>
    ∃ labels st, (knotStep x).1 = .done labels st ∧
      Nonempty (Turing.TM2OutputsInTime knotExitProgram.program.machine
        (knotInput (rindBegin r f) ys v) (some (twigIds labels)) t)

theorem bole_event (r : ℕ) (x : BarkState n) (ok : RindSafe r x)
    (saved : BoleStack r (boleStack x)) :
    BoleEvent r x (bolePrice knotExitProgram.time r x) := by
  unfold BoleEvent bolePrice
  cases hit : boleSlot x with
  | none => rfl
  | some row =>
    obtain ⟨f,ys,v⟩ := row
    obtain ⟨st,ctx,rfl,rfl,eq⟩ := bole_slot r x ok saved f ys v hit
    exact ⟨_,st,eq,knot_machine_return r st.length f ctx⟩

def boleAt (G : SignedGraph (Fin n)) (r i : ℕ) :=
  (knotTick^[i] (barkInitial G r,[])).1

theorem bole_events (G : SignedGraph (Fin n)) (hn : 0 < n) (r i : ℕ) :
    let x := boleAt G r i
    let P := crownStartProgram.time
    let Q := crownFinishProgram.time
    let T := knotExitProgram.time
    x = rindAt G r i ∧ knotStep x = barkStep x ∧
    RindEvent r x (rindPrice P Q r x) ∧ BoleEvent r x (bolePrice T r x) := by
  have eq : boleAt G r i = rindAt G r i := congrArg Prod.fst (knot_trace G r i hn)
  have ok := rind_safe G hn r i
  rw [eq]
  exact ⟨rfl,knot_step r _ ok,rind_event r _ ok,bole_event r _ ok (bole_saved G hn r i)⟩

/-- All three calls are priced on their actual transition, including a light-only
finish where scheduling and merging occur on the same tick. -/
noncomputable def boleTicks (G : SignedGraph (Fin n)) (r : ℕ) :=
  ((List.range (4*binaryWork G r)).map fun i =>
    let x := boleAt G r i
    rindPrice crownStartProgram.time crownFinishProgram.time r x +
    bolePrice knotExitProgram.time r x).sum

theorem bole_ticks (G : SignedGraph (Fin n)) (hn : 0 < n) (r : ℕ) :
    boleTicks G r =
      rindCost crownStartProgram.time crownFinishProgram.time G r + boleCost knotExitProgram.time G r := by
  unfold boleTicks rindCost boleCost
  generalize List.range (4*binaryWork G r) = xs
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih]
    dsimp only
    rw [(bole_events G hn r i).1]
    omega

theorem bole_machine_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    let P := crownStartProgram.time
    let Q := crownFinishProgram.time
    let T := knotExitProgram.time
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n →
      (∃ t ≤ 4*binaryWork G r, knotTick^[t] (barkInitial G r,[]) =
        (.halt (barkVec (indexedRun G r).1),(arborRun G r).2)) ∧
      (∀ i, let x := boleAt G r i
            knotStep x = barkStep x ∧ RindEvent r x (rindPrice P Q r x) ∧
              BoleEvent r x (bolePrice T r x)) ∧
      ((zTotal G r + boleTicks G r : ℕ) : ℝ) ≤
        (9 + (boleFactor P Q T : ℝ)) * ((n : ℝ)^(1600720/δ))^(boleDegree P Q T)) := by
  intro δ r a P Q T
  obtain ⟨len,eq,approx,cap⟩ := bole_rate P Q T G ε he q
  refine ⟨len,eq,approx,fun hn => ?_⟩
  have pos : 0 < n := by omega
  rw [bole_ticks G pos]
  exact ⟨knot_run G r pos,fun i => (bole_events G pos r i).2,cap hn⟩

#print axioms BoleEvent
#print axioms bole_event
#print axioms boleAt
#print axioms bole_events
#print axioms boleTicks
#print axioms bole_ticks
#print axioms bole_machine_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
