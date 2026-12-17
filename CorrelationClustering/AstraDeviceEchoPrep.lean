import CorrelationClustering.AstraDeviceEchoRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def echoCap (n c : ℕ) := addrCap n c + echoTime n c + 1

theorem echo_rate (hn : 0 < n) (S : Finset (Fin n)) : echoCap n S.card+1 ≤ passBudget n := by
  have c : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  let W := (n+1)*(2*(n+1)+2)
  apply le_trans (b := 12*(n+2)+1+(2*(n+1)+3+n*(4*(n+1)+3)+1)+1+
    (n*(4*W+3)+(W+2)+1+1+(5*n+4*(n*n)+4))+2*(n+1)*(n*n)+(n*(2*(n*(4*(n+1)+2))+4)+n+3)+1+1)
  · dsimp only [W,echoCap,echoTime,echoPass,addrCap,bookCap,bookTime,windowTime]
    gcongr
  unfold W passBudget
  nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^4)]

def echoPrep := seqTable echoTable addrPrep (fun _ => .inl (.inl .start))

theorem echo_prepare (get : Fin n → Fin n → ℚ × ℕ)
    (S : Finset (Fin n)) (m u L k M : ℕ) (t z v : Tape) :
    let grid := (sourceGrid (List.finRange n) get S m u L k M).1.1.1
    let cs := gridCenters get S m u k
    let a := pickFeed (gridPick get S m u k).2 (leftRows (gridAddr get S m u k) [])
    ∃ i ≤ echoCap n S.card, Stops echoPrep (.inl .start,echoInput cs a t z v)
      (.inr (.inr (.inr (.inr .done))),suffixInput S grid.1.2 (rawTable grid.1.1.val) t z v) i := by
  intro grid cs a
  obtain ⟨i,hi,h⟩ := addr_grid get S m u L k M t z v
  have g := echo_run cs a t z v
  rw [← echo_grid get S m u k] at g
  have run := seq_stops (q := addrPrep) (fun _ => .inl (.inl .start)) g h
  refine ⟨_,?_,run⟩
  have len : cs.length = S.card := (grid_centers get S m u k).1
  rw [len,echoCap]
  omega

#print axioms echo_rate
#print axioms echo_prepare
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
