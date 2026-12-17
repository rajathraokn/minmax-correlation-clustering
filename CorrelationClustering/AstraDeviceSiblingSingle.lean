import CorrelationClustering.AstraDeviceSiblingProgram

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def siblingGrid (read : Query (Fin n)) (B r countIn Z : ℕ) (S : Finset (Fin n)) :=
  let k := (startWord n r).1.1
  let xs := List.finRange n
  let get := (meterMatrix xs read).1
  let p := (scaleWord k Z).1
  (sourceGrid xs get S (count countIn Z).1 p.1 p.2.1 k (thresholdWord B Z 0).1).1.1.1

def siblingArgs (read : Query (Fin n)) (B r countIn Z : ℕ) (S : Finset (Fin n)) : SiblingInput :=
  let grid := siblingGrid read B r countIn Z S
  let t := tableStart read Z grid.2 S grid.1.2 grid.1.1.val []
  (t.1,t.2.1,t.2.2.2)

def siblingValue (read : Query (Fin n)) (B r countIn Z : ℕ) (S : Finset (Fin n)) :=
  (S,retainExecute (List.nodup_finRange n) B (startWord n r).1.1 1 S countIn Z read)

def siblingAcc (z : Tape) (prev : RetainTable n) := blocksFeed (childBlocks prev) z

def siblingFee (read : Query (Fin n)) (B r countIn Z : ℕ) (z : Tape) (S : Finset (Fin n)) :=
  let k := (startWord n r).1.1
  let xs := List.finRange n
  let get := (meterMatrix xs read).1
  let p := (scaleWord k Z).1
  let K := layerBudget xs get S (count countIn Z).1 p.1 p.2.1 k (thresholdWord B Z 0).1
  560*nodeCost read Z p.1 K []+2248*z.length

theorem sibling_acc (hn : 0 < n) (z : Tape) (prev : RetainTable n) (len : prev.length ≤ n) :
    (siblingAcc z prev).length ≤ passBudget n + z.length := by
  have h := child_tail_size ∅ prev z len hn
  rw [childTail,protect_length] at h
  exact (Nat.le_add_left _ _).trans h

attribute [local instance] recordFinite

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 3200000 in
theorem sibling_single (hn : 0 < n) (read : Query (Fin n)) (B r countIn Z : ℕ) (z : Tape)
    (S : Finset (Fin n)) (prev : RetainTable n) (len : prev.length < n) :
    ∃ i ≤ siblingFee read B r countIn Z z S, ∃ q,
      Stops singleChild (.inl .start,(siblingArgs read B r countIn Z S).fill (siblingAcc z prev))
        (q,[],siblingAcc z (prev ++ [siblingValue read B r countIn Z S]),[],[]) i := by
  obtain ⟨i,hi,h,_⟩ := child_from_single hn read S B r countIn Z prev z len.le
  refine ⟨i,?_,_,h⟩
  have e : ∀ x : ℕ, x+2240*z.length+6*z.length+2*z.length = x+2248*z.length := by
    intro x
    omega
  exact (Nat.le_add_right _ _).trans (hi.trans (e _).le)

#print axioms sibling_acc
#print axioms sibling_single
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
