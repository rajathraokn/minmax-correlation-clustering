import CorrelationClustering.AstraDeviceTouchDriver

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem touch_enter (u : Bool) (x tbl a z v : Tape) :
    drive touchDriver 3 (.inr .next,true::u::protect x a,protect tbl [],z,v) =
      some (liftCfg Sum.inl (boxed (a,[],u::z,v) (Phase.seek,x,tbl,[],[]))) := by
  rfl

#print axioms touch_enter
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem touch_exit (u h : Bool) (x y tbl a z v : Tape) (len : y.length = x.length) :
    let b := u && !h
    drive touchDriver (2*x.length+1+5)
      (liftCfg Sum.inl (finished (a,[],u::z,protect y v) (Phase.halt h,x,tbl,[],[]))) =
      some (.inr .next,a,protect tbl [],logged (b::(if b then x else y)) (true::z),v) := by
  intro b
  rw [seek_move]
  exact touch_pair b x y a (protect tbl []) (b::true::true::z) v len

#print axioms touch_exit
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def touchKey (U hit : Finset (Fin n)) (f : Fin n → Fin n)
    (p : Fin n → Option (Fin n)) (x : Fin n) :=
  let b := maskBit U x && !maskBit (hit.image f) (f x)
  b::(if b then touchWord f x else (wordBits (p x)).reverse)

def touchCost (n : ℕ) := 3+(5*(4*(n*(labelWidth n+1))+2)+2+(2*labelWidth n+1+5))

theorem touch_query (U hit : Finset (Fin n)) (f : Fin n → Fin n)
    (p : Fin n → Option (Fin n)) (x : Fin n) (a z v : Tape) :
    let t := protect (touchTable hit f) []
    ∃ i ≤ touchCost n, drive touchDriver i
      (.inr .next,true::maskBit U x::protect (touchWord f x) a,t,z,protect (wordBits (p x)).reverse v) =
        some (.inr .next,a,t,logged (touchKey U hit f p x) (true::z),v) := by
  intro t
  let y := (wordBits (p x)).reverse
  let r := maskBit U x
  let tbl := touchTable hit f
  have l : (touchWord f x).length = labelWidth n := by
    simp only [touchWord,List.length_reverse,wordBits,field_length]
  have len : y.length = (touchWord f x).length := by simp only [y,List.length_reverse,l,wordBits,field_length]
  have start := touch_enter r (touchWord f x) tbl a z (protect y v)
  obtain ⟨i,hi,h⟩ := touch_lookup hit f x
  have mid := lift_steps (guardTable lookup) touchDriver Sum.inl touch_lift
    (boxed_stops (a,[],r::z,protect y v) h).1
  have last := touch_exit r (maskBit (hit.image f) (f x)) (touchWord f x) y tbl a z v len
  dsimp only at last
  rw [l] at last
  refine ⟨3+(5*i+2+(2*labelWidth n+1+5)),by unfold touchCost; omega,?_⟩
  rw [drive_join _ start,drive_join _ mid]
  exact last

#print axioms touch_query
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
