import CorrelationClustering.AstraDeviceBuildBook

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def gridCenters (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :=
  let xs := List.finRange n
  let pts := enumerate xs S
  let T := pts.toFinset
  let a := meterScan (indexedScore xs get T T u k m) (ticks m)
  let j := a.1.1.1.getD 0
  let w := indexedWindow xs get T j u
  (Ratio.order xs w.1.1 w.1.2 pts.length pts T).1.1

theorem grid_centers (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :
    let cs := gridCenters get S m u k
    cs.length = S.card ∧ centerBook cs = (gridPick get S m u k).1 := by
  intro cs
  exact ⟨(order_set _ _ S).2,rfl⟩

def bookCap (n c : ℕ) := 12*(n+2)+1+bookTime n c+1+windowTime n c

theorem book_rate (hn : 0 < n) (S : Finset (Fin n)) : bookCap n S.card+1 ≤ passBudget n := by
  have c : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  let W := (n+1)*(2*(n+1)+2)
  apply le_trans (b := 12*(n+2)+1+(2*(n+1)+3+n*(4*(n+1)+3)+1)+1+
    (n*(4*W+3)+(W+2)+1+1+(5*n+4*(n*n)+4))+1)
  · dsimp only [W,bookCap,bookTime,windowTime]
    gcongr
  unfold W passBudget
  nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^4)]

def idsInput (cs : List (Fin n)) (hits : List Tape) (rs : List (List QueryCell)) (t z v : Tape) :=
  bookInput cs (pickFeed hits (probeTape rs [])) t z v

def bookPrep := seqTable bookMachine probePrep (fun _ => .inl .start)

theorem book_grid (get : Fin n → Fin n → ℚ × ℕ)
    (S : Finset (Fin n)) (m u L k M : ℕ) (t z v : Tape) :
    let grid := (sourceGrid (List.finRange n) get S m u L k M).1.1.1
    let cs := gridCenters get S m u k
    let d := gridPick get S m u k
    let rs := gridProbes get S m u k
    ∃ i ≤ bookCap n S.card, Stops bookPrep (.inl (.inl .start),idsInput cs d.2 rs t z v)
      (.inr (.inr (.inr .done)),suffixInput S grid.1.2 (rawTable grid.1.1.val) t z v) i := by
  intro grid cs d rs
  obtain ⟨i,hi,h⟩ := book_machine cs (pickFeed d.2 (probeTape rs [])) t z v
  have len : cs.length = S.card := (grid_centers get S m u k).1
  rw [len] at hi
  have g := probe_prep_grid get S m u L k M t z v
  have run := seq_stops (q := probePrep) (fun _ => .inl .start) h g
  exact ⟨_,by unfold bookCap; omega,run⟩

#print axioms grid_centers
#print axioms book_rate
#print axioms book_grid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
