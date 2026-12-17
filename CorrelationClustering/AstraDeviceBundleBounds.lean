import CorrelationClustering.AstraDeviceBundleLink

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem bundle_matrix (r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (S : Finset (Fin n)) (k K Z : ℕ) :
    controllerWord k K Z (packedMask S) (stretchRows (denseRows (slotQuery r x fee))) =
      controllerWord k K Z (packedMask S) (List.ofFn x) := by
  let read := slotQuery r x fee
  let f := fun c => (read c).2
  have e : meterMatrix (List.finRange n) (slotQuery 0 (densePoint read) f) =
      meterMatrix (List.finRange n) (slotQuery r x fee) := dense_meter read
  rw [← dense_rows read]
  simp only [controllerWord,headerResult,query_result 0 (densePoint read) f,query_result r x fee,
    win_flags 0 (densePoint read) f,win_flags r x fee,
    flag_result 0 (densePoint read) f,flag_result r x fee,e]

theorem bundle_reserve (read : Query (Fin n)) (S : Finset (Fin n)) (k B K Z : ℕ)
    (hk : K ≤ n+Z) :
    denseCap k K Z (packedMask S).length (denseRows read) ≤
      (Mix.execute (List.finRange n) B k 2 S K Z read).2 := by
  have h := radix_charge read B k K Z 1 S
  rw [indexedExecute_eq (fun i => List.mem_finRange i) (List.nodup_finRange n)
    B k 2 S K Z read (by simpa using hk)] at h
  have len : (packedMask S).length = n := by simp [packedMask]
  rw [len]
  exact (dense_cap read k K Z hk).trans h

theorem bundle_bounds (t v : Tape) (D i N : ℕ)
    (h : t.length+v.length ≤ 43867121*D) (hi : i ≤ 5483390*D) (hn : N ≤ D)
    (pos : 1 ≤ D) :
    bundleCap t v N ≤ 87734246*D ∧ 2*t.length+2*v.length+i+6+1 ≤ 93217639*D := by unfold bundleCap; omega

#print axioms bundle_matrix
#print axioms bundle_reserve
#print axioms bundle_bounds
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
