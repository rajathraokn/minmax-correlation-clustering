import CorrelationClustering.AstraBounded

namespace CorrelationClustering.Astra.Exec
open LP

def numberCap (n r : ℕ) :=
  max ((n+3)*(n+1)+bitBound n r) (max (n+n*n) (mixBits n r))

open Rate in
theorem bits_power (n r : ℕ) : bitBound n r ≤ (n+524288)^(6*r+12) := by
  let M := n+524288
  have two : 2 ≤ M := by unfold M; omega
  have base : n ≤ M^1 := small (by unfold M; omega)
  have one : 1 ≤ M^0 := by simp
  have shift (a : ℕ) (h : a ≤ 524288) : n+a ≤ M^1 := small (by unfold M; omega)
  have hs := raise (plus two (raise base 2) one) r
  have p := times hs (raise base 4)
  have rows := plus two (times base (shift 2 (by decide)))
    (times hs (times (raise base 4) (shift 8 (by decide))))
  have m := times (small two) (times (shift 3 (by decide)) (shift 1 (by decide)))
  have out := times p (plus two (plus two p rows) m)
  exact out.trans (Nat.pow_le_pow_right (by omega)
    (by rw [show max (1*2 : ℕ) 0 + 1 = 3 by decide]; omega))

open Rate in
theorem numbers_power (n r : ℕ) : numberCap n r ≤ (n+524288)^(7*r+18) := by
  let M := n+524288
  have two : 2 ≤ M := by unfold M; omega
  have base : n ≤ M^1 := small (by unfold M; omega)
  have one : 1 ≤ M^0 := by simp
  have next : n+1 ≤ M^1 := small (by unfold M; omega)
  have check := plus two (times (small (show n+3 ≤ M by unfold M; omega)) next) (bits_power n r)
  have rings := plus two base (times base base)
  have tab := times (raise next r) (plus two (bits_power n r) one)
  have mix := plus two next (plus two tab (times base (plus two tab one)))
  exact max_le (check.trans (Nat.pow_le_pow_right (by omega) (by omega))) (max_le
    (rings.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    (mix.trans (Nat.pow_le_pow_right (by omega) (by omega))))

variable {V : Type*} [DecidableEq V] {vs : List V}

/-- This covers rejected proposals too. The recursive statement applies
only after acceptance, even when the proposing algorithm is incomplete. -/
def WidthGuarantee (xs : List V) (G : SignedGraph V) (r : ℕ) (solver : Solver V) :=
  ∀ B ≤ xs.length,
    let rs := rows xs G.pos G.neg B r
    let u := solver rs
    (∀ row ∈ rs, ∀ ts : List (ℤ × Col V), ts.Sublist row.terms →
      Width (numberCap xs.length r) (ts.map (fun t => (t.1 : ℚ)*u t.2)).sum) ∧
    (check u rs = true → ∀ i s w, i+s = r → TableAt xs.length r u i s w →
      SafeState xs.length r s w)

theorem all_widths (all : ∀ x, x ∈ vs) (nd : vs.Nodup)
    (G : SignedGraph V) (r : ℕ) (oracle : Oracle V) :
    WidthGuarantee vs G r (limited vs.length r oracle) := by
  intro B hb rs u
  constructor
  · intro row hr ts sub
    exact (proposed_row_width all nd G.pos G.neg oracle B r hb row hr ts sub).mono
      (le_max_left _ _)
  · intro pass i s w depth path
    exact reachable_width all nd G oracle B r pass i s w depth path

/-- The measured operation count and the rational size bound refer to the
same computed result. The LP proposal oracle remains a parameter. -/
theorem limited_fin {n r : ℕ} (G : SignedGraph (Fin n)) (oracle : Oracle (Fin n))
    (finds : Finds oracle (List.finRange n) G.pos G.neg r)
    (ε : ℝ) (he : 0 < ε) (depth : 4/ε ≤ r) (q : Fin n → Fin n) :
    let solver := limited n r oracle
    let out := cached solver (List.finRange n) G.pos G.neg r
    (G.maxCost out.1 : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q ∧
    out.2 ≤ (n+524288)^(4*r+20) ∧
    WidthGuarantee (List.finRange n) G r solver ∧
    numberCap n r ≤ (n+524288)^(7*r+18) := by
  have all : ∀ x : Fin n, x ∈ List.finRange n := by simp
  have nd := List.nodup_finRange n
  have ok := limited_complete all nd G.pos G.neg r oracle finds
  have width := all_widths all nd G r oracle
  rw [List.length_finRange] at ok width
  obtain ⟨cost,work⟩ := cached_fin G _ ok ε he depth q
  exact ⟨cost,work,width,numbers_power n r⟩

#print axioms numbers_power
#print axioms all_widths
#print axioms limited_fin
end CorrelationClustering.Astra.Exec
