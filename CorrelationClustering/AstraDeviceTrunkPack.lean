import CorrelationClustering.AstraDeviceTrunkCorrect

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem trunk_scan (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ) (xs : List (Fin n)) :
    trunkScan (fun x y => (probeAt get 2 (256*u) y x).1) xs =
      (indexedPack (List.finRange n) get u xs).1.1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [trunkScan,ih,indexedPack]
    simp only [hit_any]

def trunkPack (n u : ℕ) (xs : List ℚ) (vs : List ℕ) :=
  let r := fun x y => decide (xs[squareIndex n x y]?.getD 0 ≤ (2 : ℚ)/(256*u : ℕ))
  vs.reverse.foldl (trunkStep r) []

theorem trunk_pack (read : Query (Fin n)) (H : Finset (Fin n)) (u : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let Q := (indexedPack vs get u (enumerate vs H)).1.1
    let a := trunkPack n u (stretchRows (denseRows read)) (distancePoints H)
    a.toFinset = Q.image Fin.val ∧ a.length ≤ H.card := by
  intro vs get Q a
  let p := fun x y => (probeAt get 2 (256*u) y x).1
  let r := fun x y => decide ((stretchRows (denseRows read))[squareIndex n x y]?.getD 0 ≤
    (2 : ℚ)/(256*u : ℕ))
  have h (x y : Fin n) : r x.val y.val = p x y := by
    simp [r,p,choice_distance,get,vs,probeAt,test_eq]
  obtain ⟨eq,b⟩ := trunk_correct p r h (enumerate vs H)
  have e : trunkScan p (enumerate vs H) = Q := trunk_scan get u _
  rw [e] at eq
  have l := pivot_length H
  rw [distancePoints,List.length_map] at l
  exact ⟨eq,b.trans l.le⟩

#print axioms trunk_scan
#print axioms trunk_pack
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
