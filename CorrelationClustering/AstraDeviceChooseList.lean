import CorrelationClustering.AstraDeviceChooseOne

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def choices (r : Bool) (f : Fin n → List (Mark (Fin n))) (xs : List (Fin n)) :=
  (xs.map fun c => chooseTime r (f c)).sum

def returned (r : Bool) (g : Fin n → Fin n) (xs : List (Fin n)) (v : Tape) :=
  if r then writtenIds (xs.map g) v else v

theorem choose_list (r : Bool) (f : Fin n → List (Mark (Fin n))) (Q : Finset (Fin n))
    (g : Fin n → Fin n) (xs : List (Fin n)) (a t z v : Tape) :
    let rows := xs.map fun i => (i,splitBits r (blankBit (f i)) (codeTape (f i)) g i)
    drive (chooseKeys r) (choices r f xs)
      (.next,recordsBack f Q xs a,false::t,z,returned r g xs v) =
      some (.next,a,keyQueries rows t,unary xs.length ++ z,v) := by
  induction xs generalizing a v with
  | nil => cases r <;> rfl
  | cons i xs ih =>
    let rows := xs.map fun j => (j,splitBits r (blankBit (f j)) (codeTape (f j)) g j)
    let w := if r then protect (wordBits (some (g i))) v else v
    have e : returned r g (i::xs) v = returned r g xs w := by cases r <;> rfl
    have b := ih (heavyRecord (f i) (maskBit Q i) a) w
    have c := choose_one r (maskBit Q i) (f i) g i a (keyQueries rows t)
      (unary xs.length ++ z) v
    dsimp only at b ⊢
    rw [e,recordsBack,show choices r f (i::xs) = choices r f xs+chooseTime r (f i) by
      simp only [choices,List.map_cons,List.sum_cons,add_comm],drive_join _ b]
    exact c

#print axioms choose_list
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem choose_run (r : Bool) (f : Fin n → List (Mark (Fin n))) (Q : Finset (Fin n))
    (g : Fin n → Fin n) (ps : List (Pass (Fin n))) (len : ∀ i, (f i).length = (blank ps).length)
    (z : Tape) :
    let xs := List.finRange n
    Stops (chooseKeys r)
      (.next,recordsBack f Q xs [false],[false],false::heavyWidth n z,returned r g xs [])
      (.done,[],keyQueries (splitRows r f (blank ps) g) [],unary n ++ (false::heavyWidth n z),[])
      (choices r f xs+1) := by
  intro xs
  have b := choose_list r f Q g xs [false] [] (false::heavyWidth n z) []
  have eq (i) : blankBit (f i) = decide (f i = blank ps) := by
    rw [Bool.eq_iff_iff,heavy_blank _ ps (len i),decide_eq_true_eq]
  dsimp only at b
  simp only [eq,show xs.length = n from List.length_finRange] at b
  exact stops_after b ⟨rfl,rfl⟩

#print axioms choose_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
