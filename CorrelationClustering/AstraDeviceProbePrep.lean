import CorrelationClustering.AstraDeviceGridProbes

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def probedInput (d : PickData) (rs : List (List QueryCell)) (t z v : Tape) : Four Tape :=
  (pickFeed d.2 (probeTape rs []),pickBook d.1 ++ false::t,z,v)

def probePrep := seqTable pickLabels windowMasks (fun _ => .inl .start)

def windowTime (n c : ℕ) :=
  let m := (c+1)*(2*labelWidth n+2)
  n*(4*m+3)+(m+2)+1+1+(5*n+4*(n*c)+4)

theorem window_rate (hn : 0 < n) (S : Finset (Fin n)) :
    windowTime n S.card+1 ≤ passBudget n := by
  have c : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  apply le_trans (b := n*(4*((n+1)*(2*(n+1)+2))+3)+((n+1)*(2*(n+1)+2)+2)+1+1+
    (5*n+4*(n*n)+4)+1)
  · dsimp only [windowTime]
    gcongr
  unfold passBudget
  nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^4)]

theorem window_book (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :
    (pickBook (gridPick get S m u k).1).length = (S.card+1)*(2*labelWidth n+2) := by
  dsimp only [gridPick]
  rw [center_steps]
  apply congrArg (fun c => (c+1)*(2*labelWidth n+2))
  exact (order_set _ _ S).2

theorem probe_prep_grid (get : Fin n → Fin n → ℚ × ℕ)
    (S : Finset (Fin n)) (m u L k M : ℕ) (t z v : Tape) :
    let grid := (sourceGrid (List.finRange n) get S m u L k M).1.1.1
    let d := gridPick get S m u k
    let rs := gridProbes get S m u k
    Stops probePrep (.inl .start,probedInput d rs t z v)
      (.inr (.inr .done),suffixInput S grid.1.2 (rawTable grid.1.1.val) t z v) (windowTime n S.card) := by
  intro grid d rs
  obtain ⟨le,len,_⟩ := grid_book get S m u k
  have h := pick_labels d.1 d.2 le (probeTape rs []) t z v
  have f := window_masks rs t z (protect (pickOut d.1 d.2) v)
  dsimp only at f
  have run := seq_stops (q := windowMasks) (fun _ => .inl .start) h f
  obtain ⟨s,w⟩ := grid_masks get S m u L k M
  obtain ⟨size,count⟩ := grid_probe_size get S m u k
  have g := grid_pick get S m u L k M
  dsimp only at g
  unfold d rs at run
  rw [grid_probes,s,w,g,pickCost] at run
  rw [len,window_book,size,count] at run
  exact run

#print axioms window_rate
#print axioms window_book
#print axioms probe_prep_grid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
