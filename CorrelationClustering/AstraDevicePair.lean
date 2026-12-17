import CorrelationClustering.AstraDeviceSeq
import CorrelationClustering.AstraDeviceScan

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/-- False transfers two equal-width fields simultaneously. True moves
the second search key into the input position for the next lookup. -/
def preparePair : Table Bool
  | false,(some x,some y,_,_) => some (false,.pop,.pop,.push y,.push x)
  | false,(none,_,_,_) => some (true,.stay,.stay,.stay,.stay)
  | true,(_,_,some u,_) => some (true,.push u,.stay,.pop,.stay)
  | _,_ => none

theorem turn_pair (x y u v : Tape) :
    Stops preparePair (true,x,y,u,v) (true,u.reverse ++ x,y,[],v) u.length := by
  refine ⟨?_,rfl⟩
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    rw [List.length_cons,drive]
    change drive preparePair u.length (true,a::x,y,u,v) = _
    rw [ih]
    simp

#print axioms turn_pair
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem transfer_pair (x y t u v : Tape) (len : y.length = x.length) :
    drive preparePair (x.length+1) (false,x,y ++ t,u,v) =
      some (true,[],t,y.reverse ++ u,x.reverse ++ v) := by
  induction x generalizing y u v with
  | nil =>
    have : y = [] := by simpa using len
    subst y
    cases t <;> rfl
  | cons a x ih =>
    cases y with
    | nil => simp at len
    | cons b y =>
      rw [List.length_cons,drive]
      change drive preparePair (x.length+1) (false,x,y ++ t,b::u,a::v) = _
      rw [ih _ _ _ (by simpa using len)]
      simp

#print axioms transfer_pair
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem prepare_stops (x y t : Tape) (len : y.length = x.length) :
    Stops preparePair (false,x.reverse,y ++ t,[],[]) (true,y,t,[],x) (2*x.length+1) := by
  have h := transfer_pair x.reverse y t [] [] (by simpa using len)
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h
  have g := stops_after h (turn_pair [] t y.reverse x)
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,len] at g
  convert g using 1
  omega

#print axioms prepare_stops
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def sameWord : Table Bool
  | b,(some x,some y,_,_) => some (b && (x == y),.pop,.pop,.stay,.stay)
  | _,_ => none

theorem same_stops (b : Bool) (x y t : Tape) (len : y.length = x.length) :
    Stops sameWord (b,x,y ++ t,[],[]) (b && decide (x = y),[],t,[],[]) x.length := by
  refine ⟨?_,rfl⟩
  induction x generalizing y b with
  | nil =>
    have : y = [] := by simpa using len
    subst y
    cases b <;> rfl
  | cons a x ih =>
    cases y with
    | nil => simp at len
    | cons d y =>
      rw [List.length_cons,drive]
      change drive sameWord x.length (b && (a == d),x,y ++ t,[],[]) = _
      rw [ih _ _ (by simpa using len),compare_tail]

#print axioms same_stops
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
