import CorrelationClustering.AstraDeviceSourceDriver

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive DeliverPC where
  | start | send | bit | mark | back | put | done
  deriving Fintype

/-- Return a raw string to the second stack with all four
of the caller's suffixes intact. -/
def deliver : Table DeliverPC
  | .start, _ => some (.send,.stay,.stay,.pop,.pop)
  | .send, (_,some true,_,_) => some (.bit,.stay,.pop,.stay,.stay)
  | .bit, (_,some b,_,_) => some (.mark,.push b,.pop,.stay,.stay)
  | .mark, _ => some (.send,.push true,.stay,.stay,.stay)
  | .send, _ => some (.back,.stay,.pop,.stay,.stay)
  | .back, (some true,_,_,_) => some (.put,.pop,.stay,.stay,.stay)
  | .put, (some b,_,_,_) => some (.back,.pop,.push b,.stay,.stay)
  | .back, _ => some (.done,.pop,.stay,.stay,.stay)
  | _, _ => none

theorem deliver_out (x y a t z v : Tape) :
    drive deliver (3*x.length+1) (.send,protect y a,protect x t,z,v) =
      some (.back,protect (x.reverse ++ y) a,t,z,v) := by
  induction x generalizing y with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = (3*x.length+1)+1+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::y)

#print axioms deliver_out
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem deliver_back (x a t z v : Tape) :
    Stops deliver (.back,protect x a,t,z,v)
      (.done,a,x.reverse ++ t,z,v) (2*x.length+1) := by
  induction x generalizing t with
  | nil => exact ⟨rfl,rfl⟩
  | cons d x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨(ih (d::t)).1,rfl⟩

#print axioms deliver_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q]

def callString (p : Table Q) := seqTable (guardTable p) deliver (fun _ => DeliverPC.start)

theorem deliver_call {p : Table Q} {q r : Q} {x y : Tape} {i : ℕ}
    (h : Stops p (q,x,[],[],[]) (r,[],y,[],[]) i) (a t z v : Tape) :
    Stops (callString p) (.inl (.start q),protect x a,false::t,false::z,false::v)
      (.inr .done,a,y ++ t,z,v) (5*i+5*y.length+6) := by
  have start : drive deliver 1 (.start,false::a,protect y t,false::z,false::v) =
      some (.send,protect [] a,protect y t,z,v) := rfl
  have g := deliver_out y [] a t z v
  have b := deliver_back y.reverse a t z v
  rw [List.append_nil] at g
  rw [List.reverse_reverse,List.length_reverse] at b
  rw [show 5*i+5*y.length+6 = 5*i+2+1+(1+((3*y.length+1)+(2*y.length+1))) by omega]
  exact seq_stops (q := deliver) (fun _ => DeliverPC.start) (boxed_stops (a,t,z,v) h)
    (stops_after start (stops_after g b))

#print axioms deliver_call
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
