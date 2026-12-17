import CorrelationClustering.AstraDeviceMatrixPass

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive ScalePC where
  | pad (k : Fin 15) | scan | read | next | move (b : Bool) | back (b : Bool) | again (b : Bool) | done
  deriving Fintype

/-- Shift the input by fourteen binary places for the two factors of 128.
The fourth stack then supplies the most significant digit first. -/
def scaleTable : Table ScalePC
  | .pad k, _ =>
    if k.val = 0 then some (.scan,.stay,.stay,.stay,.stay)
    else some (.pad ⟨k.val-1,by omega⟩,.stay,.stay,.stay,.push false)
  | .scan, (_,some true,_,_) => some (.read,.stay,.pop,.stay,.stay)
  | .read, (_,some b,_,_) => some (.scan,.stay,.pop,.stay,.push b)
  | .scan, _ => some (.next,.stay,.stay,.stay,.stay)
  | .next, (_,_,_,some b) => some (.move b,.stay,.stay,.push false,.pop)
  | .move b, (_,some true,_,_) => some (.move b,.stay,.pop,.push true,.stay)
  | .move b, _ => some (.back b,.stay,.stay,.stay,.stay)
  | .back b, (_,_,some true,_) => some (.again b,.stay,.push true,.pop,.stay)
  | .again b, _ => some (.back b,.stay,.push true,.stay,.stay)
  | .back b, _ => some (.next,.stay,if b then .push true else .stay,.pop,.stay)
  | .next, _ => some (.done,.stay,.stay,.stay,.stay)
  | _, _ => none

theorem scale_pad (a t z : Tape) :
    drive scaleTable 15 (.pad 14,a,t,z,[]) =
      some (.scan,a,t,z,List.replicate 14 false) := by
  rfl

#print axioms scale_pad
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem scale_scan (x a z v : Tape) :
    drive scaleTable (2*x.length+1) (.scan,a,protect x [],z,v) =
      some (.next,a,[false],z,x.reverse ++ v) := by
  induction x generalizing v with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+2 by omega,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::v)

#print axioms scale_scan
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem scale_move (b : Bool) (k : ℕ) (a z v : Tape) :
    drive scaleTable (k+1) (.move b,a,unary k ++ [false],z,v) =
      some (.back b,a,[false],unary k ++ z,v) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [show unary (k+1) ++ z = unary k ++ (true::z) by
      rw [unary,unary,List.replicate_add,List.append_assoc]; rfl]
    exact ih (true::z)

#print axioms scale_move
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem scale_back (b : Bool) (k : ℕ) (a t z v : Tape) :
    drive scaleTable (2*k+1) (.back b,a,t,unary k ++ (false::z),v) =
      some (.next,a,unary (2*k+b.toNat) ++ t,z,v) := by
  induction k generalizing t with
  | zero => cases b <;> rfl
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega,
      show 2*(k+1)+b.toNat = 2*k+b.toNat+2 by omega,
      show unary (2*k+b.toNat+2) ++ t = unary (2*k+b.toNat) ++ (true::true::t) by
        rw [unary,unary,List.replicate_add,List.append_assoc]; rfl]
    exact ih (true::true::t)

#print axioms scale_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem scale_step (b : Bool) (k : ℕ) (a z v : Tape) :
    drive scaleTable (3*k+3) (.next,a,unary k ++ [false],z,b::v) =
      some (.next,a,unary (2*k+b.toNat) ++ [false],z,v) := by
  rw [show 3*k+3 = (k+1+(2*k+1))+1 by omega,drive]
  change drive scaleTable (k+1+(2*k+1)) (.move b,a,unary k ++ [false],false::z,v) = _
  rw [drive_join _ (scale_move b k a (false::z) v)]
  exact scale_back b k a [false] z v

#print axioms scale_step
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
