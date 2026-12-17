import CorrelationClustering.AstraDeviceHeavyRow

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def heavyFlags (f : Fin n → List (Mark (Fin n))) (U : Finset (Fin n)) (cs : List (Fin n)) :=
  framed (fun c => [blankBit (f c),maskBit U c]) cs

def heavyItem (xs : List (Mark (Fin n))) :=
  1+heavyCost xs+(2*(codeTape xs).length+5)

theorem heavy_list (f : Fin n → List (Mark (Fin n))) (U : Finset (Fin n))
    (cs : List (Fin n)) (a t z v : Tape) :
    let s := unary (2*labelWidth n) ++ (false::z)
    let w := framed codeTape (cs.map f) ++ t
    drive heavyTable ((cs.map fun c => heavyItem (f c)).sum+1)
      (.next,a,w,s,cs.map (maskBit U) ++ v) =
      some (.undo,a,w,heavyFlags f U cs ++ s,
        (cs.map fun c => maskBit U c && blankBit (f c)) ++ v) := by
  intro s w
  unfold w
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih =>
    let y := framed codeTape (cs.map f) ++ t
    let x := heavyRecord (f c) (maskBit U c) a
    have h := heavy_one (f c) (maskBit U c) a y z (cs.map (maskBit U) ++ v)
    have g := ih x
    have r := heavy_undo (f c) (maskBit U c) a y (heavyFlags f U cs ++ s)
      ((cs.map fun d => maskBit U d && blankBit (f d)) ++ v)
    let k := (cs.map fun d => heavyItem (f d)).sum
    have eq : heavyItem (f c)+k+1 = 1+heavyCost (f c)+(k+1+(2*(codeTape (f c)).length+5)) := by
      unfold heavyItem; omega
    rw [List.map_cons,List.sum_cons,eq,List.map_cons,framed,List.cons_append,List.append_assoc,
      List.map_cons,List.cons_append,drive_join _ h,drive_join _ g]
    exact r

#print axioms heavy_list
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def heavyTime (f : Fin n → List (Mark (Fin n))) :=
  ((List.finRange n).map fun c => heavyItem (f c)).sum+3

def heavyWidth (n : ℕ) (z : Tape) := unary (2*labelWidth n) ++ (false::z)

theorem heavy_run (f : Fin n → List (Mark (Fin n))) (U : Finset (Fin n)) (a t z v : Tape) :
    Stops heavyTable (.start,a,gridTape f ++ t,heavyWidth n z,packedMask U ++ v)
      (.done,a,gridTape f ++ t,heavyFlags f U (List.finRange n) ++ heavyWidth n z,
        ((List.finRange n).map fun c => maskBit U c && blankBit (f c)) ++ v)
      (heavyTime f) := by
  have h := heavy_list f U (List.finRange n) (false::a) t z v
  have g : drive heavyTable 1 (.start,a,gridTape f ++ t,heavyWidth n z,packedMask U ++ v) =
      some (.next,false::a,gridTape f ++ t,heavyWidth n z,packedMask U ++ v) := rfl
  let k := ((List.finRange n).map fun c => heavyItem (f c)).sum
  rw [show heavyTime f = 1+(k+1+1) by unfold heavyTime k; omega]
  exact stops_after g (stops_after h ⟨rfl,rfl⟩)

#print axioms heavy_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem heavy_blank (xs : List (Mark (Fin n))) (ps : List (Pass (Fin n)))
    (len : xs.length = (blank ps).length) : blankBit xs = true ↔ xs = blank ps := by
  unfold blank at *
  induction xs generalizing ps with
  | nil => cases ps <;> simp_all [blankBit]
  | cons x xs ih =>
    cases ps with
    | nil => simp at len
    | cons p ps =>
      simp only [List.map_cons,List.length_cons,Nat.succ.injEq] at len
      have h := ih ps len
      unfold blankBit at *
      cases x <;> simp [h]

#print axioms heavy_blank
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def splitFlags (U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n))) :=
  framed (fun c => [decide (f c = b),maskBit U c]) (List.finRange n)

theorem heavy_scan (f : Fin n → List (Mark (Fin n))) (U : Finset (Fin n))
    (ps : List (Pass (Fin n))) (len : ∀ c, (f c).length = (blank ps).length)
    (a t z v : Tape) :
    Stops heavyTable (.start,a,gridTape f ++ t,heavyWidth n z,packedMask U ++ v)
      (.done,a,gridTape f ++ t,splitFlags U f (blank ps) ++ heavyWidth n z,
        packedMask (heavyScan (List.finRange n) U f (blank ps)).1 ++ v)
      (heavyTime f) := by
  have all : ∀ i, i ∈ List.finRange n := fun _ => List.mem_finRange _
  have eq (c) : blankBit (f c) = decide (f c = blank ps) := by
    rw [Bool.eq_iff_iff,heavy_blank _ ps (len c),decide_eq_true_eq]
  have mask : maskBit (heavyScan (List.finRange n) U f (blank ps)).1 =
      fun c => maskBit U c && blankBit (f c) := by
    funext c
    rw [Bool.eq_iff_iff,(heavyScan_spec all U f (blank ps)).1]
    simp only [maskBit_iff,Finset.mem_filter,Bool.and_eq_true,eq,decide_eq_true_eq]
  unfold packedMask
  rw [mask]
  simpa only [heavyFlags,splitFlags,packedMask,eq] using heavy_run f U a t z v

#print axioms heavy_scan
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
