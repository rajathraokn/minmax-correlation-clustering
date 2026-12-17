import CorrelationClustering.AstraDeviceChildFromCompact

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def centreWord (c : Fin n) := wordBits (some c)

theorem centre_mask (P : Finset (Fin n)) :
    packedMask P = (List.finRange n).map (fun c => decide (c ∈ P)) := by
  apply List.map_congr_left
  intro c _
  rw [Bool.eq_iff_iff,maskBit_iff,decide_eq_true_iff]

#print axioms centre_mask
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem centre_width (cs : List (Fin n)) :
    ((cs.map centreWord).map List.length).sum = cs.length * labelWidth n := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
    rw [centreWord,wordBits,field_length]

#print axioms centre_width
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def centreRow (p : GridPass n) := rowInput id none p.1.val.rows []

theorem centre_source (p : GridPass n) :
    (centreRow p).length = n*(2*labelWidth n+1)+1+labelWidth n := by
  have len : p.1.val.rows.length = n := p.1.property.trans List.length_finRange
  simp only [centreRow,rowInput,List.length_append,wire_length,wireSize,len,
    wordBits,field_length,List.length_nil,Nat.add_zero]

#print axioms centre_source
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
