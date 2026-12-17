import CorrelationClustering.AstraDeviceGridRate

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive StencilPC where
  | start | read (more : Bool) | take (more : Bool) | mark (more : Bool)
  | back (more : Bool) | put (more : Bool) | flag (more : Bool) | again
  | shift | move | tip | done
  deriving Fintype

/-- Replicate a single reversed pass mask using the counter's restored
unary word. Keep one final copy above the call stream for membership. -/
def stencil : Table StencilPC
  | .start, _ => some (.read false,.stay,.stay,.push false,.stay)
  | .read b, (_,some true,_,_) => some (.take b,.stay,.pop,.stay,.stay)
  | .take b, (_,some d,_,_) => some (.mark b,.push d,.pop,.push d,.stay)
  | .mark b, _ => some (.read b,.push true,.stay,.push true,.stay)
  | .read b, _ => some (.back b,.stay,.stay,.stay,.stay)
  | .back b, (_,_,some true,_) => some (.put b,.stay,.stay,.pop,.stay)
  | .put b, (_,_,some d,_) => some (.flag b,.stay,.push d,.pop,.stay)
  | .flag b, _ => some (.back b,.stay,.push true,.stay,.stay)
  | .back b, _ => some (.again,.push b,.stay,.pop,.stay)
  | .again, (_,_,_,some true) => some (.read true,.push false,.stay,.push false,.pop)
  | .again, _ => some (.shift,.push false,.stay,.stay,.pop)
  | .shift, (_,some true,_,_) => some (.move,.stay,.pop,.stay,.stay)
  | .move, (_,some d,_,_) => some (.tip,.push d,.pop,.stay,.stay)
  | .tip, _ => some (.shift,.push true,.stay,.stay,.stay)
  | .shift, _ => some (.done,.stay,.pop,.stay,.stay)
  | _, _ => none

theorem stencil_read (b : Bool) (x y a t z u : Tape) :
    drive stencil (3*x.length+1) (.read b,protect y a,protect x t,protect y z,u) =
      some (.back b,protect (x.reverse ++ y) a,protect [] t,protect (x.reverse ++ y) z,u) := by
  induction x generalizing y with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = (3*x.length+1)+1+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::y)

#print axioms stencil_read
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem stencil_back (b : Bool) (x y a t z u : Tape) :
    drive stencil (3*x.length+1) (.back b,a,protect y t,protect x z,u) =
      some (.again,b::a,protect (x.reverse ++ y) t,z,u) := by
  induction x generalizing y with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = (3*x.length+1)+1+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::y)

#print axioms stencil_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem stencil_shift (x y a t z u : Tape) :
    Stops stencil (.shift,protect y a,protect x t,z,u)
      (.done,protect (x.reverse ++ y) a,t,z,u) (3*x.length+1) := by
  induction x generalizing y with
  | nil => exact ⟨rfl,rfl⟩
  | cons d x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = (3*x.length+1)+1+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨(ih (d::y)).1,rfl⟩

#print axioms stencil_shift
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem stencil_one (b : Bool) (x a t z u : Tape) :
    drive stencil (6*x.length+2) (.read b,protect [] a,protect x.reverse t,protect [] z,u) =
      some (.again,b::protect x a,protect x.reverse t,z,u) := by
  have h := stencil_read b x.reverse [] a t z u
  have g := stencil_back b x [] (protect x a) t z u
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h g
  rw [show 6*x.length+2 = (3*x.length+1)+(3*x.length+1) by omega,drive_join _ h]
  exact g

#print axioms stencil_one
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
