import CorrelationClustering.AstraDenseStream

namespace CorrelationClustering.Astra.Exec
open LP Face
variable {V : Type*} [DecidableEq V] {xs : List V} {rs : List (Row V)} {r : ℕ}

def graphStream (xs : List V) (r : ℕ) (rs : List (Row V)) (w : ℕ) :=
  Bits.storeRows (Bits.rowKey xs.length) (Bits.keyTest xs r) (indices rs) (keys xs r)
    (fun i j => Bits.entryWord w j.1 i.1.terms)

def streamCap (xs : List V) (r : ℕ) (rs : List (Row V)) :=
  Bits.denseStreamCap (indices rs).length (keys xs r).length xs.length r

theorem graphStream_eq (xs : List V) (r : ℕ) (rs : List (Row V)) (w : ℕ) :
    (graphStream xs r rs w).1 = indexedRows xs r rs w :=
  Bits.storeRows_eq _ _ _ _ _

theorem graphStream_cost (sm : Small xs.length r rs) :
    (graphStream xs r rs (heightCode xs.length).run.1).2 ≤ streamCap xs r rs := by
  have ht : (heightCode xs.length).run.1 = height xs.length := Bits.Code.run_val _
  have one (i : Ids rs) (j : Vars xs r) :=
    Bits.entryWord_spec xs.length r j.1 i.1.terms
      (sm i.1 (List.mem_toFinset.mp i.2)).1 (sm i.1 (List.mem_toFinset.mp i.2)).2.2
  rw [ht]
  apply Bits.storeRows_cost
  · intro i j
    rw [(one i j).1]
    have z := dense_bound xs rs sm i j
    rw [← Int.natCast_natAbs] at z
    exact Int.ofNat_le.mp z
  · intro i j
    exact (one i j).2.trans (Nat.mul_le_mul_right _ (sm i.1 (List.mem_toFinset.mp i.2)).1)

open Rate in
theorem streamCap_le {H : ℕ} (dim : Dimensions xs r rs H) (hr : r ≤ H) :
    streamCap xs r rs ≤ H^25 := by
  have big := dim.big
  have two : 2 ≤ H := by omega
  have one : 1 ≤ H^0 := by simp
  have three := small (show 3 ≤ H by omega)
  have five := small (show 5 ≤ H by omega)
  have h := small dim.coeff
  have k := plus two (times five (small hr)) (small (show 6 ≤ H by omega))
  have term := plus two k (plus two (plus two h h) one)
  have cell := times (plus two (small dim.nodes) three) term
  have width := plus two (plus two (times (small two) h) (times (small two) cell)) three
  have slots := times (small dim.count) (small dim.size)
  have payload := times three (times slots width)
  have heads := times five (plus two slots (small dim.count))
  exact (plus two payload heads).trans (Nat.pow_le_pow_right (by omega) (by decide))

#print axioms graphStream_eq
#print axioms graphStream_cost
#print axioms streamCap_le
end CorrelationClustering.Astra.Exec
