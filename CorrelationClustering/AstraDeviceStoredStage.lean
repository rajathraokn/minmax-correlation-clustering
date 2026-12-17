import CorrelationClustering.AstraDeviceExchange

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def backupRows := seqTable savePair unpackTable (fun _ => UnpackPC.start)
def stageRows := seqTable backupRows scaleTable (fun _ => ScalePC.pad 14)
def savedTapes (read : Query (Fin n)) (Z : ℕ) (z : Tape) :=
  protect (matrixInput read) (protect (scaleTape Z) z)
def stageTime (read : Query (Fin n)) (Z : ℕ) :=
  5*(scaleTape Z).length+3+1+(5*(matrixInput read).length+3)+1+inputTime read+1+scaleTime Z

theorem stored_stage (read : Query (Fin n)) (Z k : ℕ) (a z : Tape) :
    let get := (meterMatrix (List.finRange n) read).1
    Stops stageRows (.inl (.inl (.inl .start)),a,scaleTape Z,z,matrixInput read)
      (.inr .done,matrixData get a,unary (128*(scaleWord k Z).1.1) ++ [false],savedTapes read Z z,[])
      (stageTime read Z) := by
  intro get
  have g := seq_stops (q := unpackTable) (fun _ => UnpackPC.start)
    (save_pair a (scaleTape Z) z (matrixInput read))
    (stored_run read a (scaleTape Z) (savedTapes read Z z))
  exact seq_stops (p := backupRows) (q := scaleTable) (fun _ => ScalePC.pad 14) g
    (scale_run Z k (matrixData get a) (savedTapes read Z z))

#print axioms stored_stage
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem stored_allowance (read : Query (Fin n)) (m k Z : ℕ) :
    let xs := List.finRange n
    let get := (meterMatrix xs read).1
    stageTime read Z+1 ≤ (measuredRoom xs get m k Z).1^6 := by
  intro xs get
  let d := (readMatrix xs read).1
  let H := room xs d m k Z
  have all : ∀ i, i ∈ xs := fun _ => List.mem_finRange _
  have eq : (measuredRoom xs get m k Z).1 = H := (measuredRoom_spec all read m k Z).1
  rw [eq]
  have h : 16*(n+1) ≤ H := by
    simpa only [xs,List.length_finRange] using (room_bounds xs d m k Z).1
  have large : 524288*(k+1)*(Z+1) ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hz : 524288*(Z+1) ≤ H := by
    apply le_trans _ large
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
  have width : widest d (xs.product xs) ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have bill := stored_bill (savedRows read) H h (by
    intro p hp
    have mem : p.2.1 ∈ (savedRows read).map (fun q => q.2.1) := List.mem_map_of_mem hp
    rw [stored_values,List.mem_reverse] at mem
    obtain ⟨q,hq,e⟩ := List.mem_map.mp mem
    rw [← e]
    have w := (widest_le _ _ _).mp width q hq
    have same : (fun i j => (get i j).1) = d := congrArg Prod.fst (meterMatrix_spec xs read).1
    rw [← same] at w
    exact w)
  have l : (savedRows read).length = n*n := by
    simp only [savedRows,assembleRows_spec,List.length_reverse,List.length_map,
      show ((List.finRange n).product (List.finRange n)).length =
        (List.finRange n).length * (List.finRange n).length from List.length_product _ _,
      List.length_finRange]
  rw [l] at bill
  have b : rowsTime (savedRows read) ≤ 7*H^3 := by
    apply bill.trans
    rw [show 7*H^3 = H*H*(7*H) by ring]
    gcongr <;> omega
  have cap : 64*H^3 ≤ H^6 := by
    rw [show H^6 = H^3*H^3 by ring]
    exact Nat.mul_le_mul_right _ (by exact le_trans (by omega : 64 ≤ H) (Nat.le_self_pow (by decide) H))
  have w : H ≤ H^3 := Nat.le_self_pow (by decide) _
  have a := stored_size (savedRows read)
  obtain ⟨s,t⟩ := scale_time Z
  unfold stageTime matrixInput inputTime
  omega

#print axioms stored_allowance
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
