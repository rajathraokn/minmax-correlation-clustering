import CorrelationClustering.AstraDeviceStrictBatch

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem strict_time (xs : List ℚ) (d k : ℕ) (h : d ≤ k) :
    strictTime d xs ≤ 4*ratioCost k xs.reverse := by
  have bound : lowerWork xs + ratioWork d xs ≤ 4*ratioWork k xs := by
    induction xs with
    | nil => simp [lowerWork,ratioWork]
    | cons x xs ih =>
      have e := Nat.mul_le_mul_right (8*digits x+3) h
      simp only [lowerWork,ratioWork,List.map_cons,List.sum_cons,subtractCost] at ih ⊢
      omega
  have eq : ratioWork k xs.reverse = ratioWork k xs := by simp [ratioWork]
  unfold strictTime ratioCost
  rw [eq]
  omega

#print axioms strict_time
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def hitBits (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ) :=
  let xs := List.finRange n
  (xs.product xs).map fun p => (test (get p.1 p.2).1 1 (4*u)).1.2

/-- All ordered pairs, including the diagonal. The first index is
the row being tested against a potential column in the uncovered set. -/
theorem strict_matrix (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ) (a t z v : Tape) :
    ∃ i ≤ 4*matrixCost get u,
      Stops strictTable (.inl .start,matrixData get a,unary (4*u) ++ (false::t),z,v)
        (.inr .done,hitBits get u ++ a,t,z,v) i := by
  let xs := List.finRange n
  have h := strict_run (matrixValues get xs) (4*u) a t z v
  refine ⟨_,strict_time (matrixValues get xs) (4*u) (128*u) (by omega),?_⟩
  have e : ((matrixValues get xs).map fun x => strictAnswer x (4*u)) = hitBits get u := by
    simp only [matrixValues,hitBits,List.map_map,Function.comp_def,strict_probe,xs]
  rw [e] at h
  exact h

#print axioms strict_matrix
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def storedStrict := seqTable unpackTable strictTable (fun _ => .inl .start)

theorem strict_stored (read : Query (Fin n)) (u : ℕ) (a t z : Tape) :
    let get := (meterMatrix (List.finRange n) read).1
    ∃ i ≤ inputTime read+1+4*matrixCost get u,
      Stops storedStrict (.inl .start,a,unary (4*u) ++ (false::t),z,matrixInput read)
        (.inr (.inr .done),hitBits get u ++ a,t,z,[]) i := by
  intro get
  have start := stored_run read a (unary (4*u) ++ (false::t)) z
  obtain ⟨i,hi,h⟩ := strict_matrix get u a t z []
  exact ⟨_,Nat.add_le_add_left hi _,seq_stops (q := strictTable) (fun _ => .inl .start) start h⟩

#print axioms strict_stored
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
