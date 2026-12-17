import CorrelationClustering.AstraDeviceCopy

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open Words
variable {n : ℕ}

theorem copy_stream (c : Fin n) (xs : List (Fin n)) (t v : Tape) :
    let x := wordBits (some c)
    drive copier (xs.length*(4*x.length+3))
      (.loop,[false],t,x.reverse,List.replicate xs.length true ++ v) =
      some (.loop,keys c xs,t,x.reverse,v) := by
  intro x
  induction xs generalizing v with
  | nil => simp [keys,drive]
  | cons i xs ih =>
    rw [List.length_cons,Nat.succ_mul xs.length,List.replicate_add,List.append_assoc]
    rw [drive_join _ (ih (List.replicate 1 true ++ v))]
    exact copy_one x (keys c xs) t v

#print axioms copy_stream
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem copy_clear (a t z v : Tape) :
    Stops copier (.clear,a,t,z,v) (.clear,a,t,[],v) z.length := by
  refine ⟨?_,rfl⟩
  induction z with
  | nil => rfl
  | cons b z ih => exact ih

#print axioms copy_clear
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open Words
variable {n : ℕ}

def singleKey (c : Fin n) (t mask : Tape) : Config CopyPC :=
  (.loop,[false],protect t [],(wordBits (some c)).reverse,
    List.replicate n true ++ (false :: candidates (List.finRange n) mask))

def copyCost (n : ℕ) := n*(4*labelWidth n+3)+(labelWidth n+1)

theorem copy_stops (c : Fin n) (t mask : Tape) :
    Stops copier (singleKey c t mask)
      (.clear, (pending c (List.finRange n) t [] mask).2) (copyCost n) := by
  let w := wordBits (some c)
  let v := candidates (List.finRange n) mask
  have len : w.length = labelWidth n := field_length _ _
  have h := copy_stream c (List.finRange n) (protect t []) (false::v)
  dsimp only at h
  rw [List.length_finRange,len] at h
  have z := copy_clear (keys c (List.finRange n)) (protect t []) w.reverse v
  rw [List.length_reverse,len] at z
  exact stops_after h (j := labelWidth n+1) ⟨z.1,z.2⟩

#print axioms copy_stops
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
