import CorrelationClustering.AstraDeviceSiblingRecords

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def siblingUnit (read : Query (Fin n)) (r Z h : ℕ) :=
  let k := (startWord n r).1.1
  560*nodeCost read Z (scaleWord k Z).1.1 (passBudget n*k) [] + 2248*h

theorem sibling_unit (read : Query (Fin n)) (B r countIn Z : ℕ) (z : Tape) (S : Finset (Fin n)) :
    siblingFee read B r countIn Z z S = siblingUnit read r Z z.length := by
  simp only [siblingFee,siblingUnit,layer_budget (xs := List.finRange n)
    (fun i => List.mem_finRange i) (List.nodup_finRange n)]

def siblingLimit (read : Query (Fin n)) (r Z : ℕ) (z : Tape) :=
  let k := (startWord n r).1.1
  let h := 2*n+2+z.length
  let cap := passBudget n+h
  let time := n*(5*siblingUnit read r Z h+6*cap+7)+1+1+(3*cap+1)
  5*time+2+1+(3*cap+2)+1+(9*(passBudget n*k)+passBudget n+2*z.length)

theorem sibling_limit (hn : 0 < n) (read : Query (Fin n)) (B r countIn Z : ℕ)
    (ds : List (Finset (Fin n))) (len : ds.length ≤ n)
    (ps : List (GridPass n)) (pl : ps.length = (startWord n r).1.1)
    (U : Finset (Fin n)) (z : Tape) :
    siblingBill read B r countIn Z ds ps U z ≤ siblingLimit read r Z z ∧
    (sourceRecords ps U (siblingTab read B r countIn Z ds)).length ≤
      passBudget n*(startWord n r).1.1 := by
  let tab := siblingTab read B r countIn Z ds
  have pos : 0 < ps.length := by rw [pl,(startWord_spec n r).1]; exact Nat.succ_pos _
  obtain ⟨hl,hr⟩ := source_bill ps U tab hn (by simpa [tab,siblingTab]) pos
  rw [pl] at hr
  have h := record_charge ps U tab hn (sibling_defaults read B r countIn Z ds) z
  have e : (childBuffer U z).length = 2*n+2+z.length := by
    simp only [childBuffer,List.length_cons,protect_length,packedMask,List.length_map,List.length_finRange]
    omega
  let cap := passBudget n+(2*n+2+z.length)
  let f := fun S => 5*siblingFee read B r countIn Z (childBuffer U z) S+6*cap+7
  let each := 5*siblingUnit read r Z (2*n+2+z.length)+6*cap+7
  have total : (ds.map f).sum ≤ n*each := by
    refine (Words.sum_le_length ds f each ?_).trans (Nat.mul_le_mul_right _ len)
    intro S _
    simp only [f,each,sibling_unit,e,le_refl]
  refine ⟨?_,hl.trans (by omega)⟩
  simp only [siblingBill,siblingLimit,siblingBudget,siblingTime,e]
  unfold f each cap at total
  unfold tab at hl hr h
  omega

#print axioms sibling_unit
#print axioms sibling_limit
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
