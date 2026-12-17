import CorrelationClustering.AstraDeviceSerialSeed

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def serialCap (n c : ℕ) := echoCap n c + (6*labelWidth n+6)*n +
  (4*labelWidth n+1)*(n*c) + 12*labelWidth n+12

theorem serial_rate (hn : 0 < n) (S : Finset (Fin n)) : serialCap n S.card+1 ≤ passBudget n := by
  have c : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  let W := (n+1)*(2*(n+1)+2)
  apply le_trans (b := 12*(n+2)+1+(2*(n+1)+3+n*(4*(n+1)+3)+1)+1+
    (n*(4*W+3)+(W+2)+1+1+(5*n+4*(n*n)+4))+2*(n+1)*(n*n)+(n*(2*(n*(4*(n+1)+2))+4)+n+3)+1+
    (6*(n+1)+6)*n+(4*(n+1)+1)*(n*n)+12*(n+1)+12+1)
  · dsimp only [W,serialCap,echoCap,echoTime,echoPass,addrCap,bookCap,bookTime,windowTime]
    gcongr
  unfold W passBudget
  nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^4)]

def serialPick := seqTable pickLabels serialMasks (fun _ => .inl .start)
def serialLabels := seqTable serialBook serialPick (fun _ => .inl .start)
def serialPrep := seqTable echoTable serialLabels (fun _ => .inl (.inl .start))

theorem serial_prepare (get : Fin n → Fin n → ℚ × ℕ)
    (S : Finset (Fin n)) (m u L k M : ℕ) (t z v : Tape) :
    let grid := (sourceGrid (List.finRange n) get S m u L k M).1.1.1
    let cs := gridCenters get S m u k
    let a := pickFeed (gridPick get S m u k).2 (serialRows (gridAddr get S m u k) [])
    ∃ i ≤ serialCap n S.card, Stops serialPrep (.inl .start,echoInput cs a t z v)
      (.inr (.inr (.inr (.inr .done))),suffixInput S grid.1.2 (rawTable grid.1.1.val) t z v) i := by
  intro grid cs a
  let d := gridPick get S m u k
  let rs := gridAddr get S m u k
  have e := echo_run cs a t z v
  rw [← echo_grid get S m u k] at e
  obtain ⟨i,hi,h⟩ := serial_book cs a (rightRows rs t) z v
  have len : cs.length = S.card := (grid_centers get S m u k).1
  obtain ⟨le,num,_⟩ := grid_book get S m u k
  have g := pick_labels d.1 d.2 le (serialRows rs []) (rightRows rs t) (serialSeed n z) v
  have eq : pickOut d.1 d.2 = rawTable grid.1.1.val := grid_pick get S m u L k M
  rw [eq] at g
  have r := serial_mask_grid get S m u L k M t z (protect (rawTable grid.1.1.val) v)
  have f := seq_stops (q := serialMasks) (fun _ => .inl .start) g r
  have b := seq_stops (q := serialPick) (fun _ => .inl .start) h f
  have run := seq_stops (q := serialLabels) (fun _ => .inl (.inl .start)) e b
  refine ⟨_,?_,run⟩
  rw [len] at hi ⊢
  unfold d
  dsimp only [pickCost]
  rw [num,window_book]
  dsimp only [serialCap,echoCap,addrCap,bookCap,serialUnit,rowSerialCost,windowTime]
  linarith only [hi]

#print axioms serial_rate
#print axioms serial_prepare
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
