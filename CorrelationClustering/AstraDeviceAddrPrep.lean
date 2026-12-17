import CorrelationClustering.AstraDeviceGridAddr

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def addrCap (n c : ℕ) := bookCap n c + 2*labelWidth n*(n*c)

theorem addr_rate (hn : 0 < n) (S : Finset (Fin n)) : addrCap n S.card+1 ≤ passBudget n := by
  have c : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  let W := (n+1)*(2*(n+1)+2)
  apply le_trans (b := 12*(n+2)+1+(2*(n+1)+3+n*(4*(n+1)+3)+1)+1+
    (n*(4*W+3)+(W+2)+1+1+(5*n+4*(n*n)+4))+2*(n+1)*(n*n)+1)
  · dsimp only [W,addrCap,bookCap,bookTime,windowTime]
    gcongr
  unfold W passBudget
  nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^4)]

def addrInput (cs : List (Fin n)) (hits : List Tape) (rs : List (List (AddrCell n)))
    (t z v : Tape) :=
  bookInput cs (pickFeed hits (leftRows rs [])) (rightRows rs t) z v

def addrPrep := seqTable bookMachine (seqTable pickLabels addrMasks (fun _ => .inl .start))
  (fun _ => .inl .start)

theorem addr_grid (get : Fin n → Fin n → ℚ × ℕ)
    (S : Finset (Fin n)) (m u L k M : ℕ) (t z v : Tape) :
    let grid := (sourceGrid (List.finRange n) get S m u L k M).1.1.1
    let cs := gridCenters get S m u k
    let d := gridPick get S m u k
    let rs := gridAddr get S m u k
    ∃ i ≤ addrCap n S.card, Stops addrPrep (.inl (.inl .start),addrInput cs d.2 rs t z v)
      (.inr (.inr (.inr .done)),suffixInput S grid.1.2 (rawTable grid.1.1.val) t z v) i := by
  intro grid cs d rs
  obtain ⟨i,hi,h⟩ := book_machine cs (pickFeed d.2 (leftRows rs [])) (rightRows rs t) z v
  have len : cs.length = S.card := (grid_centers get S m u k).1
  rw [len] at hi
  obtain ⟨le,num,_⟩ := grid_book get S m u k
  have g := pick_labels d.1 d.2 le (leftRows rs []) (rightRows rs t) z v
  have eq : pickOut d.1 d.2 = rawTable grid.1.1.val := grid_pick get S m u L k M
  rw [eq] at g
  have r := addr_mask_grid get S m u L k M t z (protect (rawTable grid.1.1.val) v)
  have endRun := seq_stops (q := addrMasks) (fun _ => .inl .start) g r
  have run := seq_stops (q := seqTable pickLabels addrMasks (fun _ => .inl .start))
    (fun _ => .inl .start) h endRun
  refine ⟨_,?_,run⟩
  unfold d
  dsimp only [pickCost]
  rw [num,window_book]
  dsimp only [addrCap,bookCap,addrUnit,windowTime]
  rw [Nat.add_mul (2*labelWidth n) 4]
  omega

#print axioms addr_rate
#print axioms addr_grid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
