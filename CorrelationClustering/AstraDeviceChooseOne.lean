import CorrelationClustering.AstraDeviceChooseKeys

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def labelTime (r : Bool) (x : Tape) := if r then 6*x.length+2 else 1

theorem choose_read (r h : Bool) (x a t z v : Tape) :
    drive (chooseKeys r) (labelTime r x)
      ((if r then ChoosePC.label h else .back false),a,false::t,false::z,if r then protect x v else v) =
      some (.code (r && h),a,(if r && h then protect x t else false::t),z,v) := by
  cases r with
  | false => rfl
  | true =>
    have l := choose_label h x a (false::t) (false::z) v
    rw [← tagged_protect] at l
    have g := choose_back true h x.reverse a (false::t) z v
    rw [List.length_reverse,List.reverse_reverse,← tagged_protect] at g
    rw [show labelTime true x = 3*x.length+1+(3*x.length+1) by simp [labelTime]; omega]
    exact (drive_join _ l _).trans g

#print axioms choose_read
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def chooseTime (r : Bool) (cs : List (Mark (Fin n))) :=
  (if r then 6*labelWidth n+2 else 1)+(3*(codeTape cs).length+3)+3

theorem choose_one (r u : Bool) (cs : List (Mark (Fin n))) (g : Fin n → Fin n)
    (i : Fin n) (a t z v : Tape) :
    drive (chooseKeys r) (chooseTime r cs)
      (.next,heavyRecord cs u a,t,z,if r then protect (wordBits (some (g i))) v else v) =
      some (.next,a,true::protect (splitBits r (blankBit cs) (codeTape cs) g i) t,true::z,v) := by
  let x := wordBits (some (g i))
  let h := r && blankBit cs
  have b := choose_read r (blankBit cs) x (protect (codeTape cs).reverse a) t z v
  rw [labelTime,show x.length = labelWidth n from field_length _ _] at b
  have c := choose_code r h (codeTape cs).reverse a (if h then protect x t else false::t) z v
  rw [List.length_reverse,List.reverse_reverse] at c
  have e : true::protect (splitBits r (blankBit cs) (codeTape cs) g i) t =
      true::true::h::(if h then (if h then protect x t else false::t)
        else tagged (codeTape cs) ++ (if h then protect x t else false::t)) := by
    change true::protect (if h then true::x else false::codeTape cs) t = _
    cases h <;> simp only [Bool.false_eq_true,if_false,if_true,tagged_protect] <;> rfl
  rw [e]
  exact (drive_join _ b _).trans c

#print axioms choose_one
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
