import Polylog.Rows
import Polylog.Shared

namespace Polylog.Quota
open Finset

/-- A zero capacity represents a positive scale below one. -/
def density (K : ℕ) := max 1 ((K+7)/8)
def threshold (K : ℕ) := (density K+1)/2

theorem parameters (K : ℕ) :
    0 < threshold K ∧ K ≤ 16*threshold K ∧ threshold K ≤ max 1 K := by
  unfold threshold density
  omega

theorem dense {K m : ℕ} (pos : 0 < m) (test : K ≤ 8*m) : density K ≤ m := by
  unfold density
  omega

variable {V : Type} [DecidableEq V]
def exceptions (arrivals old expensive joint : Finset V) :=
  arrivals ∪ old ∪ expensive ∪ joint

theorem capacity {K H s : ℕ} {A O T J : Finset V} (step : H*K ≤ s)
    (a : 100*A.card ≤ threshold K) (o : 100*O.card ≤ threshold K)
    (t : 100*T.card ≤ threshold K) (j : 100*J.card ≤ threshold K) :
    let E := exceptions A O T J
    2*E.card ≤ K ∧ 2*H*E.card ≤ s := by
  have bound : 2*(exceptions A O T J).card ≤ K := by
    unfold exceptions
    have := (parameters K).2.2
    have h₁ := card_union_le A O
    have h₂ := card_union_le (A ∪ O) T
    have h₃ := card_union_le (A ∪ O ∪ T) J
    omega
  exact ⟨bound,by rw [mul_comm 2 H,mul_assoc]; exact (Nat.mul_le_mul_left H bound).trans step⟩

omit [DecidableEq V] in
theorem shared {K : ℕ} {Y : Finset V} {E : ℚ} {d t : Shared.Matrix V}
    (pos : 0 < E) (trial : Shared.Trial Y E (threshold K) d t) :
    100*(Shared.marks Y E (threshold K) d t).card ≤ threshold K := by
  have pb : (0:ℚ) < threshold K := by exact_mod_cast (parameters K).1
  exact_mod_cast Shared.few pos pb trial

end Polylog.Quota



