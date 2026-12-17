import CorrelationClustering.AstraDeviceGridPick
import CorrelationClustering.AstraDeviceEmitMasks

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def pickedInput (d : PickData) (rs : List RingRow) (t z v : Tape) : Four Tape :=
  (pickFeed d.2 (ringBits rs []),pickBook d.1 ++ false::t,z,v)

def pickPrep := seqTable pickLabels emitMasks (fun _ => .inl .start)

def pickPrepCost (d : PickData) (rs : List RingRow) :=
  pickCost d.1 d.2 + 1 + (6*rs.length+3*ringCount rs+4)

theorem pick_prep (d : PickData) (rs : List RingRow) (t z v : Tape)
    (len : ∀ bs ∈ d.2, bs.length = d.1.length) :
    Stops pickPrep (.inl .start,pickedInput d rs t z v)
      (.inr (.inr .done),protect (rs.map Prod.fst) [],protect (rs.map ringFlag) t,
        z,protect (pickOut d.1 d.2) v) (pickPrepCost d rs) := by
  have g := pick_labels d.1 d.2 len (ringBits rs []) t z v
  have h := emit_masks rs t z (protect (pickOut d.1 d.2) v)
  exact seq_stops (q := emitMasks) (fun _ => .inl .start) g h

theorem pick_prep_rate (hn : 0 < n) (get : Fin n → Fin n → ℚ × ℕ)
    (S : Finset (Fin n)) (m u k : ℕ) :
    pickPrepCost (gridPick get S m u k) (gridTests get S m u k) + 1 ≤ passBudget n := by
  obtain ⟨_,len,cap⟩ := grid_book get S m u k
  have cnt := grid_count get S m u k
  have row := (grid_size get S m u k).1
  dsimp only [pickPrepCost,pickCost]
  rw [row,len]
  let M := (n+n+1)*(2*(n+1)+2)
  have size := Nat.mul_le_mul_left n (Nat.add_le_add_right (Nat.mul_le_mul_left 4 cap) 3)
  apply le_trans (b := n*(4*M+3)+(M+2)+1+1+(6*n+3*(n*(n+n))+4)+1) (by unfold M; omega)
  unfold M passBudget
  nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^4)]

theorem pick_prep_grid (hn : 0 < n) (get : Fin n → Fin n → ℚ × ℕ)
    (S : Finset (Fin n)) (m u L k M : ℕ) (t z v : Tape) :
    let grid := (sourceGrid (List.finRange n) get S m u L k M).1.1.1
    let d := gridPick get S m u k
    let rs := gridTests get S m u k
    ∃ i, i+1 ≤ passBudget n ∧ Stops pickPrep (.inl .start,pickedInput d rs t z v)
      (.inr (.inr .done),suffixInput S grid.1.2 (rawTable grid.1.1.val) t z v) i := by
  have h := pick_prep (gridPick get S m u k) (gridTests get S m u k) t z v
    (grid_book get S m u k).1
  obtain ⟨s,w⟩ := grid_masks get S m u L k M
  have g := grid_pick get S m u L k M
  dsimp only at g
  rw [s,w,g] at h
  exact ⟨_,pick_prep_rate hn get S m u k,h⟩

#print axioms pick_prep
#print axioms pick_prep_rate
#print axioms pick_prep_grid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
