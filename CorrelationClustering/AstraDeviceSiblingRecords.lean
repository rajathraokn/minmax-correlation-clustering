import CorrelationClustering.AstraDeviceSiblingBatch
import CorrelationClustering.AstraDeviceSplice

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def siblingTab (read : Query (Fin n)) (B r countIn Z : ℕ) (ds : List (Finset (Fin n))) :
    RetainTable n := ds.map (siblingValue read B r countIn Z)

theorem sibling_defaults (read : Query (Fin n)) (B r countIn Z : ℕ)
    (ds : List (Finset (Fin n))) : identityDefaults (siblingTab read B r countIn Z ds) := by
  intro p hp
  obtain ⟨S,_,rfl⟩ := List.mem_map.mp hp
  exact recursive_defaults (List.nodup_finRange n) B (startWord n r).1.1 1 S countIn Z read

def siblingStart (read : Query (Fin n)) (B r countIn Z : ℕ) (ds : List (Finset (Fin n)))
    (ps : List (GridPass n)) (U : Finset (Fin n)) (t z v : Tape) :=
  zip4 protect (siblingFeed (siblingArgs read B r countIn Z) ds (childBuffer U z))
    (spliceTail ps t v)

def siblingBill (read : Query (Fin n)) (B r countIn Z : ℕ) (ds : List (Finset (Fin n)))
    (ps : List (GridPass n)) (U : Finset (Fin n)) (z : Tape) :=
  let y := childBuffer U z
  let cap := passBudget n + y.length
  let cost := siblingBudget (siblingFee read B r countIn Z y) cap ds
  5*cost+2+1+(3*cap+2)+1+recordTime ps U (siblingTab read B r countIn Z ds) z

attribute [local instance] recordFinite

set_option synthInstance.maxSize 1536 in
def siblingRecords := recordsAfter siblingMachine

set_option synthInstance.maxSize 1536 in
set_option maxHeartbeats 4200000 in
theorem sibling_records (hn : 0 < n) (read : Query (Fin n)) (B r countIn Z : ℕ)
    (ds : List (Finset (Fin n))) (len : ds.length ≤ n)
    (ps : List (GridPass n)) (U : Finset (Fin n)) (t z v : Tape) :
    let T := siblingBill read B r countIn Z ds ps U z
    let x := siblingStart read B r countIn Z ds ps U t z v
    let out := sourceRecords ps U (siblingTab read B r countIn Z ds)
    ∃ i ≤ T, Stops siblingRecords (.inl (.inl (.start (.inl (.inr false)))),x)
      (.inr (.inr (.inr .done)),out,t,z,v) i ∧
      ∀ j d, drive siblingRecords j (.inl (.inl (.start (.inl (.inr false)))),x) = some d →
        j ≤ i ∧ tapeSize d ≤ out.length+t.length+z.length+v.length+8*T := by
  intro T x out
  let tab := siblingTab read B r countIn Z ds
  let y := childBuffer U z
  obtain ⟨i,hi,h,_⟩ := sibling_batch hn read B r countIn Z y ds len
  have g := records_after hn ps U tab (sibling_defaults read B r countIn Z ds) t z v h
  have cap := sibling_acc hn y tab (by simpa [tab,siblingTab])
  let k := 5*i+2+1+(3*(siblingAcc y tab).length+2)+1+recordTime ps U tab z
  have b : k ≤ T := by
    unfold k T siblingBill
    exact Nat.add_le_add (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hi) 2) 1)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 3 cap) 2)) 1) (le_refl _)
  refine ⟨k,b,g,fun j d hd => ?_⟩
  have shrink := drive_shrink g.1
  obtain ⟨jl,space⟩ := stops_space g hd
  refine ⟨jl,?_⟩
  change tapeSize d ≤ _ + 4*k at space
  change _ ≤ out.length+t.length+z.length+v.length+4*k at shrink
  omega

#print axioms sibling_defaults
#print axioms sibling_records
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
