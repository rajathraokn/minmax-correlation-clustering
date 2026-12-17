import CorrelationClustering.AstraDeviceCounter

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive CountPC where
  | start | store | tag | zeros | rewind | clear | move | done
  | next (up : Bool)
  | beginDown
  | read (up carry : Bool)
  | mark (up carry : Bool)
  | back (mode : Option Bool)
  | put (mode : Option Bool)
  deriving Fintype

/-- Count up in stack three, then count down, writing each old value
on stack four in reverse order. Stack two keeps the initial centre under
temporary frames. The unary input is returned above the output stream. -/
def counter : Table CountPC
  | .start, _ => some (.store,.stay,.push false,.stay,.push false)
  | .store, (_,_,some b,_) => some (.tag,.stay,.push b,.pop,.push true)
  | .tag, _ => some (.store,.stay,.push true,.stay,.stay)
  | .store, _ => some (.zeros,.stay,.stay,.stay,.stay)
  | .zeros, (_,_,_,some true) => some (.zeros,.stay,.stay,.push false,.pop)
  | .zeros, _ => some (.next true,.stay,.stay,.stay,.stay)
  | .next true, (some _,_,_,_) => some (.read true true,.pop,.push false,.stay,.push true)
  | .next true, _ => some (.rewind,.stay,.stay,.stay,.stay)
  | .rewind, (_,_,_,some true) => some (.rewind,.push true,.stay,.stay,.pop)
  | .rewind, _ => some (.next false,.stay,.push false,.stay,.pop)
  | .next false, (some _,_,_,_) => some (.beginDown,.pop,.push true,.stay,.push false)
  | .beginDown, _ => some (.read false true,.stay,.push false,.stay,.stay)
  | .read up c, (_,_,some b,_) =>
    some (.mark up (c && (b == up)),.stay,.push (b ^^ c),.pop,if up then .stay else .push b)
  | .mark up c, _ => some (.read up c,.stay,.push true,.stay,if up then .stay else .push true)
  | .read up _, _ => some (.back (some up),.stay,.stay,.stay,.stay)
  | .back m, (_,some true,_,_) => some (.put m,.stay,.pop,.stay,.stay)
  | .put m, (_,some b,_,_) => some (.back m,.stay,.pop,.push b,.stay)
  | .back m, _ => some (m.elim .done CountPC.next,.stay,.pop,.stay,.stay)
  | .next false, _ => some (.clear,.push false,.stay,.stay,.push false)
  | .clear, (_,_,some _,_) => some (.clear,.stay,.stay,.pop,.stay)
  | .clear, _ => some (.move,.stay,.stay,.stay,.stay)
  | .move, (_,some true,_,_) => some (.move,.stay,.pop,.stay,.push true)
  | .move, _ => some (.back none,.stay,.pop,.stay,.stay)
  | _, _ => none

def emitBits (up : Bool) (x v : Tape) := if up then v else protect x v

theorem tick_read (up c : Bool) (x y z a t v : Tape) :
    drive counter (2*x.length+1) (.read up c,a,protect y t,x,emitBits up z v) =
      some (.back (some up),a,protect ((ripple up c x).reverse ++ y) t,[],
        emitBits up (x.reverse ++ z) v) := by
  induction x generalizing y z c with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [ripple,List.reverse_cons,List.append_assoc,List.singleton_append]
    cases up <;> exact ih _ ((b ^^ c)::y) (b::z)

#print axioms tick_read
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem tick_back (m : Option Bool) (x a t z v : Tape) :
    drive counter (2*x.length+1) (.back m,a,protect x t,z,v) =
      some (m.elim .done CountPC.next,a,t,x.reverse ++ z,v) := by
  induction x generalizing z with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::z)

#print axioms tick_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
