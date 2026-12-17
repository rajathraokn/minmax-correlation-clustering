import CorrelationClustering.AstraDeviceChildFromRaw

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive ClassFieldPC where
  | erase | reverse | emit | tag | done
  deriving Fintype

/-- After a class scan, discard the returned source tape and delimit
the mask so a gather call can prepend it to the raw job list. -/
def classField : Table ClassFieldPC
  | .erase, (_,some _,_,_) => some (.erase,.stay,.pop,.stay,.stay)
  | .erase, (_,none,_,_) => some (.reverse,.stay,.stay,.stay,.stay)
  | .reverse, (some b,_,_,_) => some (.reverse,.pop,.push b,.stay,.stay)
  | .reverse, (none,_,_,_) => some (.emit,.push false,.stay,.stay,.stay)
  | .emit, (_,some b,_,_) => some (.tag,.push b,.pop,.stay,.stay)
  | .tag, _ => some (.emit,.push true,.stay,.stay,.stay)
  | .emit, (_,none,_,_) => some (.done,.stay,.stay,.stay,.stay)
  | .done, _ => none

theorem class_wipe (x t : Tape) :
    drive classField (t.length+1) (.erase,x,t,[],[]) = some (.reverse,x,[],[],[]) := by
  induction t with
  | nil => rfl
  | cons _ t ih => exact ih

#print axioms class_wipe
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem class_reverse (x t : Tape) :
    drive classField (x.length+1) (.reverse,x,t,[],[]) =
      some (.emit,[false],x.reverse ++ t,[],[]) := by
  induction x generalizing t with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::t)

#print axioms class_reverse
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem class_emit (x t : Tape) :
    Stops classField (.emit,t,x,[],[]) (.done,pushChunk x t,[],[],[]) (2*x.length+1) := by
  induction x generalizing t with
  | nil => exact ⟨rfl,rfl⟩
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+2 by omega,park_cons]
    exact ⟨(ih (true::b::t)).1,rfl⟩

#print axioms class_emit
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem class_field (x t : Tape) :
    Stops classField (.erase,x,t,[],[]) (.done,protect x [],[],[],[])
      (t.length+1+(3*x.length+2)) := by
  have r := class_reverse x []
  rw [List.append_nil] at r
  have g := class_emit x.reverse [false]
  rw [List.length_reverse,pushChunk,List.reverse_reverse,← tagged_protect] at g
  rw [show 3*x.length+2 = x.length+1+(2*x.length+1) by omega]
  exact stops_after (class_wipe x t) (stops_after r g)

#print axioms class_field
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
