import CorrelationClustering.AstraDeviceSeekReturn

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def idField (j : Fin n) := (wordBits (some j)).reverse
def keyLog (j : Fin n) (y v : Tape) := logged (idField j) (logged y v)
def keyIndex : BitRows n → Tape → Tape
  | [], t => t
  | (j,y)::ys, t => protect y (protect (idField j) (keyIndex ys t))

theorem seek_log (j : Fin n) (y v t : Tape) :
    (keyLog j y v).reverse ++ t = v.reverse ++ protect y (protect (idField j) t) := by
  simp [keyLog,logged,protect]

#print axioms seek_log
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def visitTime (n : ℕ) (x y : Tape) := cmpTime x y + (3*labelWidth n+1)

theorem seek_row (j : Fin n) (x y a t z v : Tape) :
    drive seekKeys (visitTime n x y) (.cmp true,protect x a,protect y (protect (idField j) t),false::z,v) =
      some (if y = x then (SeekKeyPC.restore,a,t,protect (wordBits (some j)) z,keyLog j y v)
        else (.cmp true,protect x a,t,false::z,keyLog j y v)) := by
  rw [visitTime,drive_join _ (seek_compare x y a (protect (idField j) t) z v)]
  have w : (idField j).length = labelWidth n := by simp only [idField,List.length_reverse,wordBits,field_length]
  rw [← w,seek_label]
  by_cases e : y = x <;> simp [e,keyLog,idField,tagged_protect]

#print axioms seek_row
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem seek_charge (j : Fin n) (x y v : Tape) :
    visitTime n x y + (keyLog j y v).length ≤
      6*(x.length+y.length+labelWidth n+2)+v.length := by
  simp only [visitTime,cmpTime,keyLog,logged,List.length_append,List.length_reverse,protect_length,
    List.length_nil,idField,wordBits,field_length]
  omega

#print axioms seek_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
