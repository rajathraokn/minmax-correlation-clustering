import CorrelationClustering.AstraDeviceScaleCharge

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem threshold_grid (read : Query (Fin n)) (S : Finset (Fin n)) (B k countIn Z : ℕ)
    (t z v : Tape) (hk : countIn ≤ n+Z) :
    let xs := List.finRange n
    let get := (meterMatrix xs read).1
    let m := (count countIn Z).1
    let u := (scaleWord k Z).1.1
    let cs := gridCenters get S m u k
    let qs := gridQueries get S m u k
    let a := pickFeed (gridPick get S m u k).2 (flagStream (gridFlags get S m u k) [])
    let E := (Mix.execute xs B k 2 S countIn Z read).2
    ∃ i, i+1 ≤ E ∧ Stops radiiTable (.inl .next,thresholdInput cs qs u t z v)
      (.inr .done,echoInput cs a t z v) i := by
  intro xs get m u cs qs a E
  have g := threshold_input cs qs u t z v
  unfold qs at g
  rw [grid_queries,(grid_centers get S m u k).1] at g
  refine ⟨_,?_,g⟩
  have h := radix_charge read B k countIn Z 1 S
  have eq := indexedExecute_eq (fun i => List.mem_finRange i) (List.nodup_finRange n)
    B k 2 S countIn Z read (by simpa using hk)
  rw [eq] at h
  exact (radius_charge read S m k Z).trans h

theorem depth_covers (n k E s : ℕ) : E ≤ depthBound n k E s := by
  have h : E ≤ (524288*(k+1))^6*E := Nat.le_mul_of_pos_left _ (by positivity)
  dsimp only [depthBound]
  omega

#print axioms threshold_grid
#print axioms depth_covers
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
