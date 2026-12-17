import CorrelationClustering.AstraDeviceZipKeys

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem zip_index (a t z v : Tape) :
    drive zipKeys (a.length+1) (.indexBack,a,t,z,v) =
      some (.queryBack,[],a.reverse ++ t,z,v) := by
  induction a generalizing t with
  | nil => rfl
  | cons b a ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::t)

#print axioms zip_index
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem zip_query (a t z v : Tape) :
    Stops zipKeys (.queryBack,a,t,z,v) (.done,z.reverse ++ a,t,[],v) (z.length+1) := by
  induction z generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons b z ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨(ih (b::a)).1,rfl⟩

#print axioms zip_query
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def zipCost (n : ℕ) (x : Tape) := 2*x.length+2*labelWidth n+3

theorem zip_one (j : Fin n) (x a t z v : Tape) :
    drive zipKeys (zipCost n x) (.next,a,true::protect x t,z,protect (idField j) v) =
      some (.next,keyLog j x a,t,logged x (true::z),v) := by
  have h := zip_key x a t (true::z) (protect (idField j) v)
  have g := zip_id (idField j) (logged x a) t (logged x (true::z)) v
  rw [show (idField j).length = labelWidth n by simp only [idField,List.length_reverse,wordBits,field_length]] at g
  rw [show zipCost n x = (2*x.length+1+(2*labelWidth n+1))+1 by unfold zipCost; omega]
  exact (drive_join _ h _).trans g

#print axioms zip_one
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
