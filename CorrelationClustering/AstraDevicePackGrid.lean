import CorrelationClustering.AstraDevicePackBranch

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem pack_bill (get : Fin n → Fin n → ℚ × ℕ) (u k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    (triangleTape get u (List.finRange n)).length + 1 + branchTime n ≤
      (5*n+16)*(passBudget n * k) := by
  have len := triangle_length get u (List.finRange n)
  rw [List.length_finRange] at len
  have cap : n^2+1+branchTime n ≤ (5*n+16)*(passBudget n*k) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    unfold passBudget branchTime greedyTime
    simp only [Nat.succ_eq_add_one]
    ring_nf
    omega
  omega

#print axioms pack_bill
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

def packGrid := seqTable heavyGrid packBranch (fun _ => Sum.inl (Sum.inl FeedPC.start))

/-- The extra tape holds exactly one threshold bit per ordered position
in the strict upper triangle. Computing those bits is a separate task. -/
def PackBound (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ) (x : Tape)
    (U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n))) (k : ℕ) :=
  let cs := List.finRange n
  let H := (heavyScan cs U f b).1
  let Q := (indexedPack cs get u (enumerate cs H)).1.1
  ∃ i ≤ 6177617*k, ∀ z v : Tape,
    Stops packGrid (.inl (.inl (.inl .start)),x,[],z,triangleTape get u cs ++ v)
      (.inr (.inr (.done (decide (1 < Q.card)))),(packedMask Q).reverse,gridTape f,
        protect (packedMask H) (splitFlags U f b ++ heavyWidth n z),v) i ∧
    ∀ j d, drive packGrid j (.inl (.inl (.inl .start)),x,[],z,triangleTape get u cs ++ v) = some d →
      j ≤ i ∧ tapeSize d ≤ z.length+v.length+24710470*k

theorem pack_grid (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ) (x : Tape)
    (U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n))) (k : ℕ)
    (len : x.length ≤ k) (h : HeavyBound x U f b k)
    (time : (triangleTape get u (List.finRange n)).length + 1 + branchTime n ≤ k) :
    PackBound get u x U f b k := by
  obtain ⟨i,hi,run⟩ := h
  let cs := List.finRange n
  let H := (heavyScan cs U f b).1
  let m := triangleTape get u cs
  have cap : i+1+branchTime n ≤ 6177617*k := by omega
  refine ⟨_,cap,?_⟩
  intro z v
  have a := (run z (m ++ v)).1
  have g := pack_branch get u H U f b (gridTape f) (heavyWidth n z) v
  have r := seq_stops (q := packBranch) (fun _ => Sum.inl (Sum.inl FeedPC.start)) a g
  refine ⟨r,fun j d e => ?_⟩
  obtain ⟨le,size⟩ := stops_space r e
  change tapeSize d ≤ x.length+0+z.length+(m ++ v).length+4*(i+1+branchTime n) at size
  rw [List.length_append] at size
  change m.length+1+branchTime n ≤ k at time
  exact ⟨le,by omega⟩

#print axioms pack_grid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
