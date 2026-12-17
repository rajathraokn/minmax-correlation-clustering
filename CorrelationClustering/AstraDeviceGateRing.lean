import CorrelationClustering.AstraDeviceSheetRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def localGate (n x j u : ℕ) (xs : List ℚ) (cs : List ℕ) :=
  match localChoice n x (((j : ℚ)+1)/u) xs cs with
  | none => false
  | some y => !(decide (xs[squareIndex n y x]?.getD 0 ≤ ((j : ℚ)-1)/u))

theorem gate_first (read : Query (Fin n)) (x : Fin n) (j u : ℕ) (cs : List (Fin n)) :
    let get := (meterMatrix (List.finRange n) read).1
    let d := fun y => (get y x).1
    localGate n x.val j u (stretchRows (denseRows read)) (cs.map Fin.val) =
      ringHit (cs.map fun y => (decide (d y ≤ ((j : ℚ)+1)/u),
        decide (d y ≤ ((j : ℚ)+1)/u) && !(decide (d y ≤ ((j : ℚ)-1)/u)))) := by
  intro get d
  unfold localGate localChoice
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,List.find?_cons,choice_distance,List.map_cons,ringHit]
    dsimp only [d,get]
    cases e : decide (((meterMatrix (List.finRange n) read).1 c x).1 ≤ ((j : ℚ)+1)/u)
    · simpa only [Bool.false_eq_true,if_false] using ih
    · simp [choice_distance,e]

theorem gate_ring (read : Query (Fin n)) (S : Finset (Fin n)) (x : Fin n) (j u : ℕ)
    (cs : List (Fin n)) (hc : cs.toFinset = S) :
    let get := (meterMatrix (List.finRange n) read).1
    let w := indexedWindow (List.finRange n) get S j u
    localGate n x.val j u (stretchRows (denseRows read)) (cs.map Fin.val) =
      ringHit (ringTests (w.1.1 x) (w.1.2 x) cs) := by
  intro get w
  rw [gate_first,ringTests]
  apply congrArg ringHit
  apply List.map_congr_left
  intro y hy
  have mem : y ∈ S := by rw [← hc]; simpa using hy
  obtain ⟨bad,outer⟩ := win_window get S j u x
  dsimp only [w]
  rw [bad,outer]
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simp [maskBit_iff,mem,get]
  · apply Bool.eq_iff_iff.mpr
    simp [maskBit_iff,mem,get]

#print axioms gate_first
#print axioms gate_ring
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
