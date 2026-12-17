import CorrelationClustering.AstraDeviceAddressRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def blanks (w : ℕ) := List.replicate w false

theorem default_zero (w : ℕ) : Bits.field w 0 = blanks w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp [Bits.field,ih,blanks,List.replicate_succ]

#print axioms default_zero
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem default_rows (cs : List (Fin n)) :
    framed (wireRow some) (cs.map fun i => (i,i,0)) = idChunks cs ++ [false] := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,framed,ih,idChunks,idChunks,List.flatMap_cons,List.append_assoc]
    rfl

#print axioms default_rows
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem default_bits (hn : 0 < n) (w : ℕ) (hw : labelWidth n = w+1) :
    wordBits (n := n) none = blanks (w+1) ∧ passTail n = false::blanks (w+1) ∧
    idTail n = idChunks (List.finRange n) ++ (false::true::blanks w) := by
  have a : wordBits (n := n) none = blanks (w+1) := by
    unfold wordBits
    rw [hw]
    exact default_zero _
  have b : wordBits (some (⟨0,hn⟩ : Fin n)) = true::blanks w := by
    unfold wordBits
    simp [hw,Bits.field,labelCode,default_zero]
  refine ⟨a,?_,?_⟩
  · rw [passTail,rowInput,id_eq,a,List.append_nil]
    rfl
  · rw [idTail,dif_pos hn,rowInput,default_rows,b,List.append_nil,List.append_assoc]
    rfl

#print axioms default_bits
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
