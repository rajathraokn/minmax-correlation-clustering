import CorrelationClustering.AstraDeviceBatch

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {n : ℕ}

theorem batch_run (c : Fin n) (xs : List (Fin n)) (t acc mask : Tape) (test : Fin n → Bool)
    (K : ℕ) (h : ∀ x ∈ xs, runFor pairTest K (pairStart x c t) = some (pairEnd (test x) t)) :
    ∃ k ≤ xs.length * (5*K+5), Stops batchTable (pending c xs t acc mask)
      (pending c [] t ((xs.map test).reverse ++ acc) mask) k := by
  induction xs generalizing acc with
  | nil => exact ⟨0,by simp,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨i,bi,p⟩ := (runFor_iff _ _ _ _).mp (h x (by simp))
    obtain ⟨j,bj,q⟩ := ih (test x :: acc) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨5*i+5+j,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul xs.length (5*K+5)]
      omega
    · simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      exact stops_after (batch_step xs acc mask p) q

#print axioms batch_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open Words
variable {n : ℕ}

/-- A single finite machine reads the prepared query streams. It
preserves the table and returns one class bit per candidate in reverse
order. Stack three may already contain the caller's previous results. -/
theorem class_run {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (get : Fin n → Fin n → ℚ × ℕ) (cs : List (Fin n)) (j L : ℕ)
    (U : Finset (Fin n)) (c : Fin n) (s acc mask : Tape) :
    let src := (sourceLabels xs get cs j L).1.val
    let t := rowInput id none src.rows s
    let hits := (classScan xs U (wireLabel src id) c).1
    let vs := enumerate xs U
    let out := (vs.map fun x => decide (x ∈ hits)).reverse ++ acc
    runFor batchTable (U.card * (60*(n+2)^2+5)) (pending c vs t acc mask) =
      some (pending c [] t out mask) := by
  intro src t hits vs out
  rw [runFor_iff]
  have h (x : Fin n) (hx : x ∈ vs) : x ∈ U := by
    simpa using (List.mem_filter.mp hx).2
  obtain ⟨k,b,p⟩ := batch_run c vs t acc mask (fun x => decide (x ∈ hits)) (12*(n+2)^2)
    (fun x hx => class_execution all nd get cs j L U x c (h x hx) s)
  refine ⟨k,?_,p⟩
  rw [show vs.length = U.card from enumerate_length all nd U] at b
  convert b using 1
  ring

#print axioms class_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
