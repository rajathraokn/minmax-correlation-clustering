import CorrelationClustering.AstraCount

namespace CorrelationClustering.Astra.Exec
open LP
namespace Rate
variable {M x y a b : ℕ}

theorem plus (hM : 2 ≤ M) (hx : x ≤ M^a) (hy : y ≤ M^b) :
    x+y ≤ M^(max a b+1) := by
  rw [pow_succ]
  apply le_trans _ (Nat.mul_le_mul_left _ hM)
  rw [mul_two]
  exact Nat.add_le_add (hx.trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    (hy.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

theorem times (hx : x ≤ M^a) (hy : y ≤ M^b) : x*y ≤ M^(a+b) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

theorem raise (hx : x ≤ M^a) (r : ℕ) : x^r ≤ M^(a*r) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx r

theorem small (hx : x ≤ M) : x ≤ M^1 := by rwa [pow_one]
end Rate

open Rate in
theorem partition_power {M n m a : ℕ} (h : 2 ≤ M) (base : n ≤ M^1) (hm : m ≤ M^a) :
    partitionCap n m ≤ M^(a+6) := by
  have two := times (small h) base
  have out := plus h (plus h (times hm (times base two)) (times base (plus h two base)))
    (times base (times base base))
  exact out.trans (Nat.pow_le_pow_right (by omega) (by omega))

open Rate in
theorem scan_power (n r : ℕ) :
    (n+1)*(genCap n r + checkCap n r) + zeroCap n ≤ (n+524288)^(4*r+16) := by
  let M := n+524288
  have two : 2 ≤ M := by unfold M; omega
  have base : n ≤ M^1 := small (by unfold M; omega)
  have one : 1 ≤ M^0 := by simp
  have c (a : ℕ) (h : a ≤ 524288) : a ≤ M^1 := small (by unfold M; omega)
  have shift (a : ℕ) (h : a ≤ 524288) : n+a ≤ M^1 := small (by unfold M; omega)
  have rows := plus two (times base (shift 2 (by decide)))
    (times (raise (plus two (raise base 2) one) r)
      (times (raise base 4) (shift 8 (by decide))))
  have size : r+1 ≤ M^r := (Nat.lt_two_pow_self (n := r)).trans_le
    (Nat.pow_le_pow_left two r)
  have words := raise (plus two (raise base 2) one) r
  have triples := times (c 3 (by decide)) (raise base 2)
  have block := times (raise base 4) (shift 1 (by decide))
  have gen := plus two (plus two triples (times size words))
    (times words (plus two (plus two size block) block))
  have scan := times (shift 1 (by decide)) (plus two gen (times rows (shift 4 (by decide))))
  have zero := plus two triples (times (raise base 2) base)
  have out := plus two scan zero
  exact out.trans (Nat.pow_le_pow_right (by omega)
    (by rw [show max (1*2 : ℕ) 0 + 1 = 3 by decide]; omega))

open Rate in
theorem slots_power (n r : ℕ) : slotCap n r ≤ (n+524288)^(4*r+20) := by
  let M := n+524288
  have two : 2 ≤ M := by unfold M; omega
  have base : n ≤ M^1 := small (by unfold M; omega)
  have one : 1 ≤ M^0 := by simp
  have c (a : ℕ) (h : a ≤ 524288) : a ≤ M^1 := small (by unfold M; omega)
  have shift (a : ℕ) (h : a ≤ 524288) : n+a ≤ M^1 := small (by unfold M; omega)
  have grid := times (times (c 16 (by decide)) (raise (c 524288 (by decide)) r))
    (raise base (2*r+2))
  have node := plus two (plus two (plus two one (times base base)) grid)
    (times base (times (c 2 (by decide)) base))
  have denom := plus two (times (c 6 (by decide)) base) (c 2 (by decide))
  rw [show max (1+1 : ℕ) 1 + 1 = 3 by decide] at denom
  have reads := times (raise base 2) (raise denom r)
  have prep := plus two (partition_power two base grid)
    (times base (partition_power two base (times (c 2 (by decide)) base)))
  have square := raise base 2
  have tree := plus two (times (c 4 (by decide)) (raise square 2))
    (times square (plus two (c 2 (by decide)) (times (c 3 (by decide)) base)))
  have marks := plus two (times base (plus two (plus two base base) base)) (times base base)
  have jobs := plus two square (times base marks)
  have data := plus two (plus two (plus two (plus two jobs square) tree) square)
    (plus two square square)
  have out := plus two (scan_power n r)
    (times (raise (shift 2 (by decide)) r) (plus two node (plus two reads (plus two prep data))))
  exact out.trans (Nat.pow_le_pow_right (by omega) (by omega))

/-- The measured output is the partition used for the guarantee. The second
bound includes sorting, recursive calls, moment queries, partition assembly,
history generation, neighbor scans and sparse LP entries.
It does not include solving the LP or the bit cost of each operation. -/
theorem cached_fin {n r : ℕ} (G : SignedGraph (Fin n)) (solver : Solver (Fin n))
    (complete : CompleteOn solver (List.finRange n) G.pos G.neg r)
    (ε : ℝ) (he : 0 < ε) (depth : 4/ε ≤ r) (q : Fin n → Fin n) :
    let out := cached solver (List.finRange n) G.pos G.neg r
    (G.maxCost out.1 : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q ∧
    out.2 ≤ (n+524288)^(4*r+20) := by
  obtain ⟨eq,le⟩ := cached_spec (by simp) (List.nodup_finRange n) solver G.pos G.neg r
  refine ⟨?_,by simpa using le.trans (slots_power _ _)⟩
  rw [eq]
  simpa using run_spec G (by simp) (List.nodup_finRange n) solver complete ε he depth q

#print axioms slots_power
#print axioms cached_fin
end CorrelationClustering.Astra.Exec
