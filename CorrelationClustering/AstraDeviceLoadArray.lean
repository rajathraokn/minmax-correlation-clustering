import CorrelationClustering.AstraDeviceChildFromWords

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive LoadArrayPC where
  | start | width | read | bit | done
  deriving Fintype, DecidableEq

def loadArray : Table LoadArrayPC
  | .start,_ => some (.width,.stay,.push false,.stay,.stay)
  | .width,(_,_,some false,_) => some (.width,.stay,.push true,.pop,.stay)
  | .width,(_,_,none,_) => some (.read,.stay,.stay,.stay,.stay)
  | .read,(_,_,_,some true) => some (.bit,.stay,.stay,.stay,.pop)
  | .bit,(_,_,_,some b) => some (.read,.stay,.stay,.push b,.pop)
  | .read,(_,_,_,some false) => some (.done,.stay,.stay,.stay,.pop)
  | _,_ => none

theorem load_width (k : ℕ) (a t v : Tape) :
    drive loadArray (k+1) (.width,a,t,List.replicate k false,v) =
      some (.read,a,unary k ++ t,[],v) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [halves_unary_snoc k t]
    exact ih (true::t)

theorem load_bits (a t x z v : Tape) :
    drive loadArray (2*x.length+1) (.read,a,t,z,protect x v) =
      some (.done,a,t,x.reverse ++ z,v) := by
  induction x generalizing z with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(x.length+1)+1 = 2*x.length+1+1+1 by omega]
    exact ih (b::z)

theorem load_array (k : ℕ) (a t x v : Tape) :
    Stops loadArray (.start,a,t,List.replicate k false,protect x v)
      (.done,a,unary k ++ false::t,x.reverse,v) (k+2*x.length+3) := by
  have h := load_width k a (false::t) (protect x v)
  have g := load_bits a (unary k ++ false::t) x [] v
  rw [List.append_nil] at g
  rw [show k+2*x.length+3 = ((k+1)+(2*x.length+1))+1 by omega]
  exact ⟨(drive_join loadArray h _).trans g,rfl⟩

#print axioms load_width
#print axioms load_bits
#print axioms load_array
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
